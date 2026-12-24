/- The contract checker compares projected registers. This file connects
   that operation to structural equality on products, optionals and alternatives with data.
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
  | arm (tag : Nat) (wanted : Int) (body : View)
deriving DecidableEq

namespace View

def optional (tag : Nat) (body : View) := pair (.scalar tag) (.arm tag 1 body)

/-- Independent of masking. A payload matters exactly when it is present. -/
def Same (a b : Values) : View → Prop
  | .empty => True
  | .scalar i => a i = b i
  | .pair x y => Same a b x ∧ Same a b y
  | .arm k want x => a k = b k ∧ (a k = want → Same a b x)

def paths : View → List TagTest → Payloads
  | .empty, _ => []
  | .scalar i, outer => [(i,outer)]
  | .pair x y, outer => x.paths outer ++ y.paths outer
  | .arm k want x, outer => (k,outer) :: x.paths (outer ++ [(k,want)])

def At (a b : Values) (p : Nat × List TagTest) : Prop :=
  masked a (a p.1) p.2 = masked b (b p.1) p.2

private theorem ancestor (k : TagTest) (v : View) (outer : List TagTest) (h : k ∈ outer)
    (p : Nat × List TagTest) (m : p ∈ v.paths outer) : k ∈ p.2 := by
  induction v generalizing outer with
  | empty => simp [paths] at m
  | scalar i =>
    simp [paths] at m
    subst p
    exact h
  | pair x y ix iy =>
    rw [paths,List.mem_append] at m
    exact m.elim (ix outer h) (iy outer h)
  | arm tag want x ix =>
    rw [paths,List.mem_cons] at m
    rcases m with rfl|m
    · exact h
    · exact ix _ (List.mem_append_left _ h) m

private theorem tag_eq (a b : Values) (i : Nat) (outer : List TagTest)
    (ha : ∀ k ∈ outer, a k.1 = k.2) (hb : ∀ k ∈ outer, b k.1 = k.2) :
    At a b (i,outer) ↔ a i = b i := by
  simp only [At,present a _ outer ha,present b _ outer hb]

private theorem extend (a : Values) (outer : List TagTest) (i : TagTest)
    (live : ∀ k ∈ outer, a k.1 = k.2) (on : a i.1 = i.2) :
    ∀ k ∈ outer ++ [i], a k.1 = k.2 := by
  rw [List.forall_mem_append]
  exact ⟨live,by simpa using on⟩

theorem structural (a b : Values) (v : View) (outer : List TagTest)
    (ha : ∀ k ∈ outer, a k.1 = k.2) (hb : ∀ k ∈ outer, b k.1 = k.2) :
    (∀ p ∈ v.paths outer, At a b p) ↔ Same a b v := by
  induction v generalizing outer with
  | empty => simp [paths,Same]
  | scalar i => simpa [paths,Same] using tag_eq a b i outer ha hb
  | pair x y ix iy =>
    simpa only [paths,Same,List.forall_mem_append] using and_congr (ix outer ha hb) (iy outer ha hb)
  | arm i want x ih =>
    rw [paths,List.forall_mem_cons,tag_eq a b i outer ha hb,Same]
    constructor
    · rintro ⟨eq,ok⟩
      refine ⟨eq,fun on => (ih _ ?_ ?_).mp ok⟩
      · exact extend a outer (i,want) ha on
      · have on' : b i = want := eq.symm.trans on
        exact extend b outer (i,want) hb on'
    · rintro ⟨eq,ok⟩
      refine ⟨eq,?_⟩
      by_cases on : a i = want
      · apply (ih _ ?_ ?_).mpr (ok on)
        · exact extend a outer (i,want) ha on
        · have on' : b i = want := eq.symm.trans on
          exact extend b outer (i,want) hb on'
      · intro p m
        have mem := ancestor (i,want) x (outer ++ [(i,want)]) (by simp) p m
        have off : b i ≠ want := by rw [← eq]; exact on
        unfold At
        rw [absent a _ _ (i,want) mem on,absent b _ _ (i,want) mem off]

def lookup : Payloads → Nat → List TagTest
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

/-- Exactly one scalar node per observed writer. Several branches can
    inspect the same tag without introducing new storage for the tag. -/
def bindings : View → List Nat
  | .empty => []
  | .scalar i => [i]
  | .pair x y => x.bindings ++ y.bindings
  | .arm _ _ x => x.bindings

private theorem listed (v : View) (outer : List TagTest) (i : Nat)
    (h : i ∈ v.bindings) : ∃ gs, (i,gs) ∈ v.paths outer := by
  induction v generalizing outer with
  | empty => simp [bindings] at h
  | scalar k =>
    have e : i = k := by simpa [bindings] using h
    exact ⟨outer,by simp [e,paths]⟩
  | pair x y ix iy =>
    rw [bindings,List.mem_append] at h
    cases h with
    | inl a =>
      obtain ⟨gs,m⟩ := ix outer a
      exact ⟨gs,List.mem_append_left _ m⟩
    | inr b =>
      obtain ⟨gs,m⟩ := iy outer b
      exact ⟨gs,List.mem_append_right _ m⟩
  | arm tag wanted x ix =>
    obtain ⟨gs,m⟩ := ix (outer ++ [(tag,wanted)]) h
    exact ⟨gs,List.mem_cons_of_mem _ m⟩

/-- Require every writer in order. Each tested tag must be a writer
    in the same scope with the exact path of its enclosing cases.
    A repeated test of the same tag cannot hide a sibling. -/
def covers (v : View) (incl : Bool) (tags : Payloads) (code : List Instr) : Bool :=
  let ids := v.bindings
  ids == slots incl 0 code &&
    (v.paths []).all (fun p => ids.contains p.1 && lookup tags p.1 == p.2)

theorem faithful (v : View) (incl : Bool) (tags : Payloads) (code : List Instr)
    (ok : v.covers incl tags code = true) (a b : Values) :
    agree incl (project tags a) (project tags b) 0 code ↔ Same a b v := by
  simp only [covers,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.contains_iff_mem] at ok
  rw [all_slots,← ok.1,← structural a b v [] (by simp) (by simp)]
  constructor
  · intro h p mem
    have e := h p.1 (ok.2 p mem).1
    rw [read_field,read_field,(ok.2 p mem).2] at e
    exact e
  · intro h i mem
    obtain ⟨gs,m⟩ := listed v [] i mem
    have eq : lookup tags i = gs := (ok.2 (i,gs) m).2
    rw [read_field,read_field,eq]
    exact h (i,gs) m

/-- The proposal is untrusted. It recovers one branch path per scalar.
    Coverage checks the complete list against the source before use. -/
def proposal (incl : Bool) (tags : Payloads) (code : List Instr) : View :=
  (slots incl 0 code).foldr (fun i rest =>
    let field := (lookup tags i).foldr (fun g v => View.arm g.1 g.2 v) (.scalar i)
    .pair field rest) .empty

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
