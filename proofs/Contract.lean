/- Contract determinacy for one successful reaction.

   Keep inputs, previously stored values and pure computations fixed.
   Treat every output write and next-state assignment as a free choice.
   In particular the register read by result(x) now contains the proposed
   value. The original, unrelaxed program must still prove its contract. -/
import Clockwing.Semantics
import Isolation
set_option autoImplicit false
namespace ClockwingContract
open ClockwingFront ClockwingIR ClockwingLower.Logic

def writer : Instr → Bool
  | .write .. | .next .. => true
  | _ => false

def observed (includeState : Bool) : Instr → Bool
  | .write .. => true
  | .next .. => includeState
  | _ => false

/-- Candidates are indexed by instruction number, so addresses from the
    input image, output image and state cannot be confused. All constraints
    use the same integer semantics as the ordinary verifier. -/
def permits (image old cand : Values) (pc : Nat) (rs : List Int) : List Instr → Prop
  | [] => True
  | op :: os =>
    let r := readReg pc rs
    let x := if writer op then cand pc else value image old r op
    asks image old r op ∧ promises r x op ∧ permits image old cand (pc+1) (x::rs) os

/-- Agreement only concerns slots that actually assign an observed result. -/
def agree (includeState : Bool) (a b : Values) (pc : Nat) : List Instr → Prop
  | [] => True
  | op :: os =>
    (if observed includeState op then a pc = b pc else True) ∧
    agree includeState a b (pc+1) os

/-- The implemented value of every register, before introducing any choices. -/
def actual (image old : Values) (pc : Nat) (rs : List Int) : List Instr → Values
  | [] => fun _ => 0
  | op :: os =>
    let v := value image old (readReg pc rs) op
    fun i => if i = pc then v else actual image old (pc+1) (v::rs) os i

theorem follows (image old cand : Values) (pc : Nat) (rs : List Int) (code : List Instr)
    (env : domain image old pc rs code) (ok : goals image old pc rs code)
    (same : ∀ i ≥ pc, cand i = actual image old pc rs code i) :
    permits image old cand pc rs code := by
  induction code generalizing pc rs with
  | nil => exact True.intro
  | cons op os ih =>
    let v := value image old (readReg pc rs) op
    have head : cand pc = v := by
      simpa only [actual,if_pos rfl] using same pc (Nat.le_refl pc)
    have tail : ∀ i ≥ pc+1, cand i = actual image old (pc+1) (v::rs) os i := by
      intro i hi
      have ne : i ≠ pc := by omega
      simpa only [actual,if_neg ne] using same i (by omega)
    rw [domain] at env
    rw [goals] at ok
    simp only [permits,head,v,ite_self]
    exact ⟨env.1,ok.1,ih _ _ env.2 ok.2 tail⟩

/-- Conformance gives totality over every admissible old state and input.
    In particular a contradictory set of guarantees cannot pass merely
    because it allows at most one result. -/
theorem exists_result (code : List Instr)
    (safe : ∀ image old, Safe code image old) (image old : Values)
    (env : domain image old 0 [] code) :
    permits image old (actual image old 0 [] code) 0 [] code :=
  follows image old _ 0 [] code env (promise_of_safe _ _ _ (safe image old) env) (fun _ _ => rfl)

def Unique (includeState : Bool) (code : List Instr) : Prop :=
  ∀ image old a b : Values, domain image old 0 [] code →
    permits image old a 0 [] code → permits image old b 0 [] code →
    agree includeState a b 0 code

/-- To prove uniqueness we may drop intermediate arithmetic restrictions.
    This admits *more* candidates. The converse implication would be
    unsound. A concrete alternative always checks the full relation. -/
def explicitRequirement (r : Values) (x : Int) (op : Instr) : Prop :=
  match op with
  | .check .. | .ensure .. | .write .. | .next .. => promises r x op
  | _ => True

def constraints (image old cand : Values) (pc : Nat) (rs : List Int) : List Instr → Prop
  | [] => True
  | op :: os =>
    let r := readReg pc rs
    let x := if writer op then cand pc else value image old r op
    explicitRequirement r x op ∧ constraints image old cand (pc+1) (x::rs) os

theorem relax (image old cand : Values) (pc : Nat) (rs : List Int) (code : List Instr)
    (h : permits image old cand pc rs code) : constraints image old cand pc rs code := by
  induction code generalizing pc rs with
  | nil => exact True.intro
  | cons op os ih =>
    rw [permits] at h
    rw [constraints]
    refine ⟨?_,ih _ _ h.2.2⟩
    cases op <;> first | exact h.2.1 | exact True.intro

theorem sufficient (incl : Bool) (code : List Instr)
    (test : ∀ image old a b : Values, domain image old 0 [] code →
      constraints image old a 0 [] code → constraints image old b 0 [] code →
      agree incl a b 0 code) : Unique incl code :=
  fun i s a b h x y => test i s a b h (relax _ _ _ _ _ _ x) (relax _ _ _ _ _ _ y)

#print axioms sufficient

theorem identified (incl : Bool) (code : List Instr) (safe : ∀ image old, Safe code image old)
    (det : Unique incl code) (image old : Values)
    (env : domain image old 0 [] code) :
    ∃ result, permits image old result 0 [] code ∧
      ∀ alt, permits image old alt 0 [] code → agree incl result alt 0 code :=
  let ok := exists_result code safe image old env
  ⟨_,ok,fun alt legal => det image old _ alt env ok legal⟩

def Different (incl : Bool) (code : List Instr) (image old a b : Values) : Prop :=
  domain image old 0 [] code ∧ permits image old a 0 [] code ∧ permits image old b 0 [] code ∧
  ¬ agree incl a b 0 code

theorem open_choice (incl : Bool) (code : List Instr) (image old a b : Values)
    (w : Different incl code image old a b) : ¬ Unique incl code :=
  fun det => w.2.2.2 (det image old a b w.1 w.2.1 w.2.2.1)

/-- The extra initialization witness matters even for a universal result.
    It is an admitted source invocation, with no target or bus assumptions. -/
def seeded (old : Values) : List Instr → Prop
  | [] => True
  | .old k _ _ seed :: os => old k = seed ∧ seeded old os
  | _ :: os => seeded old os

def Valid (src : List Nat) (i : Image) : Prop :=
  ClockwingFront.read src = some i ∧ Separate i ∧
  validLayout i.inputs i.outputs i.states i.code = true ∧
  (∀ image old, Safe i.code image old) ∧
  (∃ image old, seeded old i.code ∧ domain image old 0 [] i.code)

def Decided (src : List Nat) (incl : Bool) : Prop :=
  ∃ i : Image, Valid src i ∧
    ∀ image old, domain image old 0 [] i.code →
      ∃ result, permits image old result 0 [] i.code ∧
        ∀ alt, permits image old alt 0 [] i.code → agree incl result alt 0 i.code

/-- Check the displayed program column against the unmodified equations. -/
def computed (image old cand : Values) (pc : Nat) (rs : List Int) : List Instr → Prop
  | [] => True
  | op :: os =>
    let v := value image old (readReg pc rs) op
    (if writer op then cand pc = v else True) ∧
    computed image old cand (pc+1) (v::rs) os

def Open (src : List Nat) (incl : Bool) (image old a b : Values) : Prop :=
  ∃ i : Image, Valid src i ∧ computed image old a 0 [] i.code ∧ Different incl i.code image old a b

theorem decided (src : List Nat) (incl : Bool) (i : Image)
    (ok : Valid src i) (det : Unique incl i.code) : Decided src incl :=
  ⟨i,ok,identified incl i.code ok.2.2.2.1 det⟩

theorem no_agreement (src : List Nat) (incl : Bool) (image old a b : Values)
    (w : Open src incl image old a b) : ¬ Decided src incl := by
  rintro ⟨j,valid,unique⟩
  obtain ⟨i,good,_,env,pa,pb,diff⟩ := w
  have eq := good.1.symm.trans valid.1
  cases Option.some.inj eq
  obtain ⟨k,_,agreeWith⟩ := unique image old env
  apply diff
  have left := agreeWith a pa
  have right := agreeWith b pb
  clear agreeWith
  suffices bridge : ∀ n code, agree incl k a n code → agree incl k b n code →
      agree incl a b n code from bridge _ _ left right
  intro n code
  induction code generalizing n with
  | nil => intro _ _; exact True.intro
  | cons op os ih =>
    simp only [agree]
    rintro ⟨ha,resta⟩ ⟨hb,restb⟩
    refine ⟨?_,ih _ resta restb⟩
    by_cases vis : observed incl op = true
    · simp only [vis,if_true] at ha hb ⊢
      exact ha.symm.trans hb
    · simp only [if_neg vis]

/- Small recursive decision procedures for literal witnesses. Reducing
   them in the kernel avoids creating one type-class goal for the whole
   expanded conjunction. They are never used to quantify over programs. -/
private def both {p q : Prop} (d : Decidable p) (e : Decidable q) :
    Decidable (p ∧ q) := @instDecidableAnd p q d e

private def decAsks (image old r : Values) (op : Instr) :
    Decidable (asks image old r op) := by
  cases op <;> unfold asks <;> infer_instance

private def decPromises (r : Values) (x : Int) (op : Instr) :
    Decidable (promises r x op) := by
  cases op with
  | binary b i j => cases b <;> simp only [promises,fits] <;> infer_instance
  | _ => simp only [promises,fits] <;> infer_instance

instance decDomain (image old : Values) (pc : Nat) (rs : List Int) :
    (ops : List Instr) → Decidable (domain image old pc rs ops)
  | [] => instDecidableTrue
  | op :: os =>
    let r := readReg pc rs
    both (decAsks image old r op)
      (decDomain image old (pc+1) (value image old r op::rs) os)

instance decPermits (image old cand : Values) (pc : Nat) (rs : List Int) :
    (ops : List Instr) → Decidable (permits image old cand pc rs ops)
  | [] => instDecidableTrue
  | op :: os =>
    let r := readReg pc rs
    let x := if writer op then cand pc else value image old r op
    both (decAsks image old r op) (both (decPromises r x op)
      (decPermits image old cand (pc+1) (x::rs) os))

private def decSlot (flag : Bool) (x y : Int) :
    Decidable (if flag then x = y else True) := inferInstance

instance decComputed (image old cand : Values) (pc : Nat) (rs : List Int) :
    (ops : List Instr) → Decidable (computed image old cand pc rs ops)
  | [] => instDecidableTrue
  | op :: os =>
    let x := value image old (readReg pc rs) op
    both (decSlot (writer op) (cand pc) x)
      (decComputed image old cand (pc+1) (x::rs) os)

instance decAgree (incl : Bool) (a b : Values) (pc : Nat) :
    (ops : List Instr) → Decidable (agree incl a b pc ops)
  | [] => instDecidableTrue
  | op :: os =>
    both (decSlot (observed incl op) (a pc) (b pc)) (decAgree incl a b (pc+1) os)

instance decSeeded (old : Values) : (ops : List Instr) → Decidable (seeded old ops)
  | [] => instDecidableTrue
  | op :: os => by
    have d := decSeeded old os
    cases op <;> simp only [seeded] <;> first | exact d | exact both inferInstance d

instance (incl : Bool) (code : List Instr) (image old a b : Values) :
    Decidable (Different incl code image old a b) := by
  unfold Different
  infer_instance

#print axioms exists_result
#print axioms identified
#print axioms decided
#print axioms no_agreement
end ClockwingContract
