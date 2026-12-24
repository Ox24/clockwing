/- The contract checker compares projected registers. This file connects
   that operation to structural equality on products and tagged options.
   Only the finite layout check depends on the particular source. -/
import Contract
set_option autoImplicit false
namespace ClockwingContract
open ClockwingFront ClockwingIR ClockwingLower.Logic

/-- Arrays and records use a product in declaration order. The Nat at
    each scalar or tag is a writer slot, not its storage address. -/
inductive View where
  | empty
  | scalar (i : Nat)
  | pair (left right : View)
  | optional (tag : Nat) (body : View)
deriving DecidableEq

namespace View

/-- Independent of masking. A payload matters exactly when it is present. -/
def Same (a b : Values) : View → Prop
  | .empty => True
  | .scalar i => a i = b i
  | .pair x y => Same a b x ∧ Same a b y
  | .optional k x => a k = b k ∧ (a k = 1 → Same a b x)

def paths : View → List Nat → Payloads
  | .empty, _ => []
  | .scalar i, outer => [(i,outer)]
  | .pair x y, outer => x.paths outer ++ y.paths outer
  | .optional k x, outer => (k,outer) :: x.paths (outer ++ [k])

def At (a b : Values) (p : Nat × List Nat) : Prop :=
  masked a (a p.1) p.2 = masked b (b p.1) p.2

private theorem ancestor (k : Nat) (v : View) (outer : List Nat) (h : k ∈ outer)
    (p : Nat × List Nat) (m : p ∈ v.paths outer) : k ∈ p.2 := by
  induction v generalizing outer with
  | empty => simp [paths] at m
  | scalar i =>
    simp [paths] at m
    subst p
    exact h
  | pair x y ix iy =>
    rw [paths,List.mem_append] at m
    exact m.elim (ix outer h) (iy outer h)
  | optional tag x ix =>
    rw [paths,List.mem_cons] at m
    rcases m with rfl|m
    · exact h
    · exact ix _ (List.mem_append_left _ h) m

private theorem tag_eq (a b : Values) (i : Nat) (outer : List Nat)
    (ha : ∀ k ∈ outer, a k = 1) (hb : ∀ k ∈ outer, b k = 1) :
    At a b (i,outer) ↔ a i = b i := by
  simp only [At,present a _ outer ha,present b _ outer hb]

private theorem extend (a : Values) (outer : List Nat) (i : Nat)
    (live : ∀ k ∈ outer, a k = 1) (on : a i = 1) :
    ∀ k ∈ outer ++ [i], a k = 1 := by
  rw [List.forall_mem_append]
  exact ⟨live,by simpa using on⟩

theorem structural (a b : Values) (v : View) (outer : List Nat)
    (ha : ∀ k ∈ outer, a k = 1) (hb : ∀ k ∈ outer, b k = 1) :
    (∀ p ∈ v.paths outer, At a b p) ↔ Same a b v := by
  induction v generalizing outer with
  | empty => simp [paths,Same]
  | scalar i => simpa [paths,Same] using tag_eq a b i outer ha hb
  | pair x y ix iy =>
    simpa only [paths,Same,List.forall_mem_append] using and_congr (ix outer ha hb) (iy outer ha hb)
  | optional i x ih =>
    rw [paths,List.forall_mem_cons,tag_eq a b i outer ha hb,Same]
    constructor
    · rintro ⟨eq,ok⟩
      refine ⟨eq,fun on => (ih _ ?_ ?_).mp ok⟩
      · exact extend a outer i ha on
      · have on' : b i = 1 := eq.symm.trans on
        exact extend b outer i hb on'
    · rintro ⟨eq,ok⟩
      refine ⟨eq,?_⟩
      by_cases on : a i = 1
      · apply (ih _ ?_ ?_).mpr (ok on)
        · exact extend a outer i ha on
        · have on' : b i = 1 := eq.symm.trans on
          exact extend b outer i hb on'
      · intro p m
        have mem := ancestor i x (outer ++ [i]) (by simp) p m
        have off : b i ≠ 1 := by rw [← eq]; exact on
        unfold At
        rw [absent a _ _ i mem on,absent b _ _ i mem off]

def lookup : Payloads → Nat → List Nat
  | [],_ => []
  | (n,gs) :: xs,i => if i == n then gs else lookup xs i

theorem read_field (tags : Payloads) (a : Values) (i : Nat) :
    project tags a i = masked a (a i) (lookup tags i) := by
  induction tags with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨n,gs⟩ := p
    simp only [project,lookup]
    split <;> first | rfl | exact ih

def slots (incl : Bool) (pc : Nat) : List Instr → List Nat
  | [] => []
  | op :: os =>
    let tail := slots incl (pc+1) os
    if observed incl op then pc :: tail else tail

theorem all_slots (incl : Bool) (a b : Values) (pc : Nat) (ops : List Instr) :
    agree incl a b pc ops ↔ ∀ i ∈ slots incl pc ops, a i = b i := by
  induction ops generalizing pc with
  | nil => simp [slots,agree]
  | cons op os ih =>
    cases h : observed incl op <;> simp [slots,agree,h,ih]

/-- Every requested writer occurs in order. Check the full list of
    ancestors for each one. An untrusted tree cannot hide a sibling. -/
def covers (v : View) (incl : Bool) (tags : Payloads) (code : List Instr) : Bool :=
  let fields := v.paths []
  fields.map Prod.fst == slots incl 0 code &&
    fields.all (fun p => lookup tags p.1 == p.2)

theorem faithful (v : View) (incl : Bool) (tags : Payloads) (code : List Instr)
    (ok : v.covers incl tags code = true) (a b : Values) :
    agree incl (project tags a) (project tags b) 0 code ↔ Same a b v := by
  simp only [covers,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at ok
  rw [all_slots,← ok.1,← structural a b v [] (by simp) (by simp)]
  constructor
  · intro h p mem
    have e := h p.1 (List.mem_map.mpr ⟨p,mem,rfl⟩)
    rw [read_field,read_field,ok.2 p mem] at e
    exact e
  · intro h i mem
    obtain ⟨p,m,rfl⟩ := List.mem_map.mp mem
    rw [read_field,read_field,ok.2 p m]
    exact h p m

/-- A proposal only. The coverage test above is checked by reduction. -/
def group (tags : Payloads) : Nat → List Nat → View
  | 0,_ | _,[] => .empty
  | n+1,i :: rest =>
    let child := fun j => (lookup tags j).contains i
    let body := rest.takeWhile child
    let here := if body.isEmpty then View.scalar i else .optional i (group tags n body)
    .pair here (group tags n (rest.dropWhile child))

def proposal (incl : Bool) (tags : Payloads) (code : List Instr) : View :=
  let ids := slots incl 0 code
  group tags ids.length ids

/-- A reviewer can check that the exact source's projection is equivalent
    to equality on a product of tagged values for all writer assignments. -/
def Represents (src : List Nat) (incl packed : Bool) (v : View) : Prop :=
  ∃ i : Image, ClockwingFront.read src = some i ∧
    let tags := if packed then [] else i.payloads
    v.covers incl tags i.code = true ∧
      ∀ a b, agree incl (project tags a) (project tags b) 0 i.code ↔ Same a b v

theorem represents (src : List Nat) (incl packed : Bool) (i : Image) (v : View)
    (read : ClockwingFront.read src = some i)
    (matchView : v.covers incl (if packed then [] else i.payloads) i.code = true) :
    Represents src incl packed v :=
  ⟨i,read,matchView,faithful v incl _ _ matchView⟩

/-- State determinacy without referring to a numeric projection. -/
def Determines (src : List Nat) (v : View) : Prop :=
  ∃ i : Image, Valid src i ∧
    ∀ x s, domain x s 0 [] i.code →
      ∃ result, permits x s result 0 [] i.code ∧
        ∀ alt, permits x s alt 0 [] i.code → Same result alt v

theorem corresponds {src : List Nat} {incl packed : Bool} {v : View}
    (shape : Represents src incl packed v) :
    Decided src incl packed ↔ Determines src v := by
  obtain ⟨i,read,_,relation⟩ := shape
  constructor
  · rintro ⟨j,valid,det⟩
    have eq : j = i := Option.some.inj (valid.1.symm.trans read)
    subst j
    refine ⟨i,valid,?_⟩
    intro x s env
    obtain ⟨r,permitted,all⟩ := det x s env
    exact ⟨r,permitted,fun a legal => (relation r a).mp (all a legal)⟩
  · rintro ⟨j,valid,det⟩
    have eq : j = i := Option.some.inj (valid.1.symm.trans read)
    subst j
    refine ⟨i,valid,?_⟩
    intro x s env
    obtain ⟨r,permitted,all⟩ := det x s env
    exact ⟨r,permitted,fun a legal => (relation r a).mpr (all a legal)⟩

#print axioms corresponds
#print axioms structural
#print axioms faithful
#print axioms represents
end View
end ClockwingContract
