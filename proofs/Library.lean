/- A program may consist entirely of functions. Check each definition over
   its full declared argument domain, even if no entry reaches it. No time
   claim follows from the sentinel used for non-deployed functions. -/
import Contract
set_option autoImplicit false
namespace ClockwingFront.Functions
open ClockwingIR ClockwingContract ClockwingLower.Logic

def readUnitsWith {α : Type} (make : Module → Header → Data → Option α)
    (source : List Nat) : Option (List α) := do
  let (doc,entry) ← document source
  if let some (h,_) := entry then guard ((resolve h.name doc.functions).isSome)
  doc.functions.reverse.mapM fun f => do
    if let some (h,v) := entry then
      if f.id == h.name then return ← make doc h v
    make doc ⟨f.id,0,0,0,none,.call⟩ (← defaultData 8 f.out)

def expandedUnits := readUnitsWith expandBoth
def units := readUnitsWith elaborate

def Sound (i : Image) : Prop :=
  Separate i ∧ validLayout i.inputs i.outputs i.states i.code = true ∧
  (∀ arg old, Safe i.code arg old) ∧
  (∃ arg old, seeded old i.code ∧ domain arg old 0 [] i.code)

def Checked (source : List Nat) : Prop :=
  ∃ images, units source = some images ∧ images ≠ [] ∧ ∀ i ∈ images, Sound i

theorem included (source : List Nat) (ok : Checked source) (images : List Image)
    (parsed : units source = some images) (i : Image) (mem : i ∈ images) :
    ∀ x s, domain x s 0 [] i.code → goals x s 0 [] i.code := by
  obtain ⟨xs,read,_,all⟩ := ok
  rw [parsed] at read
  cases read
  intro x s pre
  exact promise_of_safe x s _ ((all i mem).2.2.1 x s) pre

/-- Observable writes in instruction order. Each location occurs with
    its mathematical value. Inputs and outputs use byte offsets. State
    uses cell numbers. Preserving the entire list catches extra writes. -/
abbrev Assignments := List (Nat × Int)

def collect (state : Bool) (vals : Values) (pc : Nat) :
    List Instr → Assignments
  | [] => []
  | .write addr _ _ _ _ _ :: rest =>
    let tail := collect state vals (pc+1) rest
    if state then tail else (addr, vals pc) :: tail
  | .next addr _ _ _ :: rest =>
    let tail := collect state vals (pc+1) rest
    if state then (addr, vals pc) :: tail else tail
  | _ :: rest => collect state vals (pc+1) rest

def returned (code : List Instr) (a old : Values) : Assignments :=
  collect false (ClockwingContract.actual a old 0 [] code) 0 code

def updates (code : List Instr) (a old : Values) : Assignments :=
  collect true (ClockwingContract.actual a old 0 [] code) 0 code

/-- An external specification for a named definition in the original
    module. The domain equality matters. A precondition cannot silently
    exclude a difficult input. The postcondition sees every return and
    staged state assignment of a successful mathematical invocation. -/
def Refines (source : List Nat) (name : String) (admit : Values → Values → Prop)
    (post : Values → Values → Assignments → Assignments → Prop) : Prop :=
  Checked source ∧
  ∃ (images : List Image) (f : Image),
    units source = some images ∧ f ∈ images ∧ f.header.name = key name ∧
    ∀ a old, (domain a old 0 [] f.code ↔ admit a old) ∧
      (admit a old → goals a old 0 [] f.code ∧
        post a old (returned f.code a old) (updates f.code a old))

theorem refines {source : List Nat} {name : String}
    {admit : Values → Values → Prop}
    {post : Values → Values → Assignments → Assignments → Prop}
    (ok : Checked source) {images : List Image}
    (parsed : units source = some images) (f : Image) (mem : f ∈ images)
    (named : f.header.name = key name)
    (legal : ∀ a old, domain a old 0 [] f.code ↔ admit a old)
    (behavior : ∀ a old, admit a old →
      post a old (returned f.code a old) (updates f.code a old)) :
    Refines source name admit post := by
  refine ⟨ok, images, f, parsed, mem, named, fun a old => ⟨legal a old, ?_⟩⟩
  intro allowed
  exact ⟨included source ok images parsed f mem a old ((legal a old).mpr allowed),
    behavior a old allowed⟩

/-- Commit staged assignments after a successful mathematical call.
    A reset or a missed deadline is outside this relation. -/
def commit (old : Values) (writes : Assignments) : Values :=
  writes.foldl (fun s pair i => if i = pair.1 then pair.2 else s i) old

/-- Finite histories of a single owner. Every step has an admissible
    input, fulfills the language obligations and uses the actual previous
    state. The caller supplies the initial state, e.g. a seeded instance. -/
inductive Completed (code : List Instr) :
    Values → List Values → List Assignments → Values → Prop where
  | done (old : Values) : Completed code old [] [] old
  | call {a old last : Values} {xs : List Values} {ys : List Assignments}
      (admitted : domain a old 0 [] code)
      (correct : goals a old 0 [] code)
      (tail : Completed code (commit old (updates code a old)) xs ys last) :
      Completed code old (a :: xs) (returned code a old :: ys) last

theorem Completed.deterministic {code : List Instr} {old last last' : Values}
    {xs : List Values} {ys ys' : List Assignments}
    (first : Completed code old xs ys last)
    (second : Completed code old xs ys' last') : ys = ys' ∧ last = last' := by
  induction first generalizing ys' last' with
  | done =>
    cases second
    exact ⟨rfl,rfl⟩
  | call _ _ _ ih =>
    cases second with
    | call _ _ rest =>
      obtain ⟨e,h⟩ := ih rest
      exact ⟨by rw [e],h⟩

theorem histories {code : List Instr} (input inv : Values → Prop)
    (step : ∀ a old, input a → inv old →
      domain a old 0 [] code ∧ goals a old 0 [] code ∧
        inv (commit old (updates code a old)))
    (xs : List Values) (accepted : ∀ a ∈ xs, input a)
    (old : Values) (initial : inv old) :
    ∃ ys last, Completed code old xs ys last ∧ inv last := by
  induction xs generalizing old with
  | nil => exact ⟨[],old,.done old,initial⟩
  | cons a xs ih =>
    obtain ⟨pre,ok,after⟩ := step a old (accepted a (by simp)) initial
    obtain ⟨ys,last,rest,valid⟩ := ih
      (fun x mem => accepted x (List.mem_cons_of_mem _ mem)) _ after
    exact ⟨_,last,.call pre ok rest,valid⟩

#print axioms Completed.deterministic
#print axioms histories
#print axioms refines
#print axioms included
end ClockwingFront.Functions
