/- Replay the bytes of a failing functional test in the independent
   semantics. The search, solver, formatter and generated diagnostics are
   outside this argument. No prior state can be supplied by a test. -/
import LibraryReview

set_option autoImplicit false
namespace ClockwingCase
open ClockwingFront ClockwingFront.Functions ClockwingContract ClockwingIR
open ClockwingLower.Logic
open ClockwingReview.Library (lookup)

abbrev Inputs := List (List Int)

/-- The literal fragment emitted by the replay writer. Do not silently use
    the constant folder to allow arithmetic in place of a test argument. -/
def concrete : Nat → Term → Bool
  | 0, _ => false
  | _+1, .val _ | _+1, .missing _ | _+1, .read _ => true
  | n+1, .invoke k [x] => k == key "some" && concrete n x
  | n+1, .inject _ _ x | n+1, .many x _ => concrete n x
  | n+1, .vec xs => xs.all (concrete n)
  | n+1, .record _ fields => fields.all fun p => concrete n p.2
  | _, _ => false

def arguments (m : Table) (f : ClockwingFront.Functions.Function)
    (xs : List Term) : Option (List Int) := do
  guard (f.args.length == xs.length)
  let fields ← (f.args.zip xs).mapM fun ((_,ty),x) => do
    guard (concrete 8 x)
    let d ← literal m 8 x
    guard (conforms ty d)
    (← atoms d).mapM number
  return fields.flatten

/-- Exactly one group. Every command must require success of the same
    named instance. A malformed tail invalidates the entire group. -/
def commands (doc : Module) (f : ClockwingFront.Functions.Function) :
    Nat → Seq → Option Inputs
  | _, [] => some []
  | k+1, word :: xs => do
    guard (same (kw "accept") word)
    let (.invoke id params, rest) ← Interfaces.external doc xs | none
    guard (id == f.id)
    let row ← arguments doc.table f params
    return row :: (← commands doc f k (← semicolon rest))
  | _, _ => none

def decode (source suite : List Nat) (id : Nat) : Option (Inputs × List Int) := do
  let (doc, _) ← document source
  let (f, _) ← resolve id doc.functions
  let [word, label, .body xs] ← Scan.read suite | none
  guard (same (kw "test") word)
  let _ ← name label
  let rows ← commands doc f 4096 xs
  let last :: rest := rows.reverse | none
  return (rest.reverse,last)

private def obligation (r : Values) (x : Int) (op : Instr) :
    Decidable (promises r x op) := by
  cases op with
  | binary b i j => cases b <;> simp only [promises,ClockwingIR.fits] <;> infer_instance
  | _ => simp only [promises,ClockwingIR.fits] <;> infer_instance

/-- First violated promise, including individual copies of an inlined
    operation. A false precondition is handled separately by domain. -/
def first (a old : Values) (n : Nat) (rs : List Int) : List Instr → Option Nat
  | [] => none
  | op :: os =>
    let r := readReg n rs
    let x := value a old r op
    letI := obligation r x op
    if promises r x op then first a old (n+1) (x :: rs) os else some n

theorem all_promises (a old : Values) (n : Nat) (rs : List Int) (ops : List Instr) :
    first a old n rs ops = none ↔ goals a old n rs ops := by
  induction ops generalizing n rs with
  | nil => simp [first, goals]
  | cons op os ih =>
    simp only [first,goals]
    split <;> simp_all only [false_iff, true_and, false_and, reduceCtorEq, not_false_eq_true]

/-- Every promise before this slot holds. At the slot it is false. -/
inductive Breaks (a old : Values) (slot : Nat) :
    Nat → List Int → List Instr → Prop where
  | here {rs op os}
      (bad : ¬ promises (readReg slot rs) (value a old (readReg slot rs) op) op) :
      Breaks a old slot slot rs (op :: os)
  | later {n rs op os}
      (ok : promises (readReg n rs) (value a old (readReg n rs) op) op)
      (rest : Breaks a old slot (n+1) (value a old (readReg n rs) op :: rs) os) :
      Breaks a old slot n rs (op :: os)

theorem failed {a old : Values} {slot n : Nat} {rs : List Int} {ops : List Instr}
    (h : first a old n rs ops = some slot) : Breaks a old slot n rs ops := by
  induction ops generalizing n rs with
  | nil => simp [first] at h
  | cons op os ih =>
    simp only [first] at h
    split at h
    · exact .later (by assumption) (ih h)
    · cases h
      exact .here (by assumption)

theorem Breaks.invalid {a old : Values} {slot n : Nat} {rs : List Int} {ops : List Instr}
    (h : Breaks a old slot n rs ops) : ¬ goals a old n rs ops := by
  induction h with
  | here bad => exact fun g => bad g.1
  | later _ _ ih => exact fun g => ih g.2

def inputs (i : Image) (xs : Inputs) : List Values := xs.map (lookup i.inputs)

def execute (i : Image) (old : Values) : Inputs → Option Values
  | [] => some old
  | xs :: rest =>
    let a := lookup i.inputs xs
    if xs.length = i.inputs.length ∧ domain a old 0 [] i.code ∧ first a old 0 [] i.code = none
    then execute i (commit old (updates i.code a old)) rest
    else none

theorem completed {i : Image} {old last : Values} {xs : Inputs}
    (h : execute i old xs = some last) :
    ∃ ys, Completed i.code old (inputs i xs) ys last := by
  induction xs generalizing old with
  | nil =>
    simp only [execute, Option.some.injEq] at h
    subst last
    exact ⟨[], .done old⟩
  | cons a xs ih =>
    simp only [execute] at h
    split at h
    · rename_i valid
      obtain ⟨ys,tail⟩ := ih h
      exact ⟨_, .call valid.2.1 ((all_promises ..).mp valid.2.2) tail⟩
    · contradiction

def check (i : Image) (earlier : Inputs) (row : List Int) : Option Nat :=
  let seed := ClockwingReview.Library.initial i
  if validLayout i.inputs i.outputs i.states i.code = true ∧ seeded seed i.code ∧
      row.length = i.inputs.length then
    match execute i seed earlier with
    | none => none
    | some old =>
      let a := lookup i.inputs row
      if domain a old 0 [] i.code then first a old 0 [] i.code else none
  else none

def inspect (source suite : List Nat) (id : Nat) : Option Nat :=
  match units source, decode source suite id with
  | some images, some (earlier,row) =>
    match images.find? (fun i => i.header.name == id) with
    | some i => check i earlier row
    | none => none
  | _,_ => none

/-- The selected function comes from the program bytes. All arguments
    come from the test bytes. The last call is admissible and has a first
    violation at the stated slot after an initialized, successful history. -/
def Reproduces (source suite : List Nat) (id slot : Nat) : Prop :=
  ∃ (images : List Image) (i : Image) (earlier : Inputs) (row : List Int)
      (old : Values) (ys : List Assignments),
    units source = some images ∧ i ∈ images ∧ i.header.name = id ∧
    decode source suite id = some (earlier,row) ∧
    validLayout i.inputs i.outputs i.states i.code = true ∧
    seeded (ClockwingReview.Library.initial i) i.code ∧
    Completed i.code (ClockwingReview.Library.initial i) (inputs i earlier) ys old ∧
    domain (lookup i.inputs row) old 0 [] i.code ∧
    Breaks (lookup i.inputs row) old slot 0 [] i.code

theorem sound {source suite : List Nat} {id slot : Nat}
    (h : inspect source suite id = some slot) : Reproduces source suite id slot := by
  unfold inspect at h
  split at h
  · rename_i images earlier row read decoded
    split at h
    · rename_i i found
      have mem := List.mem_of_find?_eq_some found
      have matchesName := List.find?_some found
      have named : i.header.name = id := eq_of_beq matchesName
      simp only [check] at h
      split at h
      · rename_i valid
        split at h
        · contradiction
        · rename_i old replay
          split at h
          · rename_i legal
            obtain ⟨ys,run⟩ := completed replay
            exact ⟨images,i,earlier,row,old,ys,read,mem,named,decoded,valid.1,valid.2.1,
              run,legal,failed h⟩
          · contradiction
      · contradiction
    · contradiction
  · contradiction

theorem refutes {source suite : List Nat} {id slot : Nat}
    (h : Reproduces source suite id slot) : ¬ Checked source := by
  obtain ⟨images,i,_,_,_,_,read,mem,_,_,_,_,_,legal,bad⟩ := h
  exact fun ok => bad.invalid (included source ok images read i mem _ _ legal)

#print axioms sound
#print axioms refutes
end ClockwingCase
