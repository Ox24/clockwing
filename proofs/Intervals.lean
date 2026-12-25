/- An independently checked arithmetic bound for every live register.
   The compiler supplies no interval trace. Lean reconstructs it from the
   instruction list. User assertions are a separate obligation. -/
import Clockwing.Semantics
import Lean.Meta.Tactic.Cases
import Lean.Meta.Tactic.Generalize
import Lean.Elab.Tactic.Basic
set_option autoImplicit false
namespace ClockwingBounds
open ClockwingIR ClockwingLower.Logic

structure Box where
  lo : Int
  hi : Int

def Has (b : Box) (x : Int) := b.lo ≤ x ∧ x ≤ b.hi
def Both (x a b : Int) := min a b ≤ x ∧ x ≤ max a b
def point (x : Int) : Box := ⟨x,x⟩
def span (a b : Box) : Box := ⟨min a.lo b.lo,max a.hi b.hi⟩
def endpoints (a b : Int) : Box := ⟨min a b,max a b⟩

def corners (f : Int → Int → Int) (a b : Box) : Box :=
  span (endpoints (f a.lo b.lo) (f a.lo b.hi))
       (endpoints (f a.hi b.lo) (f a.hi b.hi))

theorem enclose (f : Int → Int → Int) (a b : Box) (x y : Int)
    (col : Both (f x y) (f a.lo y) (f a.hi y))
    (rows : ∀ z, Both (f z y) (f z b.lo) (f z b.hi)) :
    Has (corners f a b) (f x y) := by
  have l := rows a.lo
  have h := rows a.hi
  simp only [Both, Has, corners, span, endpoints] at l h col ⊢
  omega

theorem product_edge {a : Box} {x : Int} (ok : Has a x) (y : Int) :
    Both (x*y) (a.lo*y) (a.hi*y) := by
  unfold Both
  by_cases pos : 0 ≤ y
  · have l := Int.mul_le_mul_of_nonneg_right ok.1 pos
    have h := Int.mul_le_mul_of_nonneg_right ok.2 pos
    omega
  · have l := Int.mul_le_mul_of_nonpos_right ok.1 (by omega : y ≤ 0)
    have h := Int.mul_le_mul_of_nonpos_right ok.2 (by omega : y ≤ 0)
    omega

theorem product {a b : Box} {x y : Int} (ax : Has a x) (byy : Has b y) :
    Has (corners (· * ·) a b) (x*y) := by
  refine enclose (· * ·) a b x y (product_edge ax y) ?_
  intro z
  simpa only [Int.mul_comm y z, Int.mul_comm b.lo z, Int.mul_comm b.hi z]
    using product_edge byy z

theorem quotient_eq (x y : Int) : truncDiv x y = x.tdiv y := by
  unfold truncDiv
  by_cases neg : x < 0
  · have n : 0 ≤ -x := by omega
    by_cases sign : y < 0
    · rw [if_pos neg,if_pos sign,← Int.tdiv_eq_ediv_of_nonneg n,Int.neg_tdiv_neg]
    · rw [if_pos neg,if_neg sign,← Int.tdiv_eq_ediv_of_nonneg n,Int.neg_tdiv]; simp
  · have n : 0 ≤ x := by omega
    by_cases sign : y < 0
    · rw [if_neg neg,if_pos sign,← Int.tdiv_eq_ediv_of_nonneg n,Int.tdiv_neg]; simp
    · rw [if_neg neg,if_neg sign,Int.tdiv_eq_ediv_of_nonneg n]

theorem smaller_quotient {n a b : Int} (pos : 0 ≤ n) (ha : 0 < a) (ord : a ≤ b) :
    n.tdiv b ≤ n.tdiv a := by
  have hb : 0 < b := by omega
  rw [Int.tdiv_eq_ediv_of_nonneg pos,Int.tdiv_eq_ediv_of_nonneg pos]
  apply Int.le_ediv_of_mul_le ha
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left ord (Int.ediv_nonneg pos (by omega : 0 ≤ b)))
    (Int.ediv_mul_le n (by omega : b ≠ 0))

theorem denominator_pos (n : Int) {l y h : Int} (hl : 0 < l) (lo : l ≤ y) (hi : y ≤ h) :
    Both (n.tdiv y) (n.tdiv l) (n.tdiv h) := by
  unfold Both
  have pos : 0 < y := by omega
  by_cases hp : 0 ≤ n
  · have a := smaller_quotient hp hl lo
    have b := smaller_quotient hp pos hi
    omega
  · have a := smaller_quotient (by omega : 0 ≤ -n) hl lo
    have b := smaller_quotient (by omega : 0 ≤ -n) pos hi
    simp only [Int.neg_tdiv] at a b
    omega

theorem quotient {a b : Box} {x y : Int} (ax : Has a x) (byy : Has b y)
    (nz : b.hi < 0 ∨ 0 < b.lo) : Has (corners truncDiv a b) (truncDiv x y) := by
  apply enclose truncDiv a b x y
  · simp only [quotient_eq,Both]
    by_cases pos : 0 < y
    · have l := Int.tdiv_le_tdiv pos ax.1
      have h := Int.tdiv_le_tdiv pos ax.2
      omega
    · have ne : 0 < -y := by unfold Has at byy; omega
      have l := Int.tdiv_le_tdiv ne ax.1
      have h := Int.tdiv_le_tdiv ne ax.2
      simp only [Int.tdiv_neg] at l h
      omega
  · intro z
    simp only [quotient_eq]
    rcases nz with neg|pos
    · unfold Has at byy
      have flip := denominator_pos z (by omega : 0 < -b.hi)
        (by omega : -b.hi ≤ -y) (by omega : -y ≤ -b.lo)
      simp only [Int.tdiv_neg,Both] at flip ⊢
      omega
    · exact denominator_pos z pos byy.1 byy.2

def arithmetic (op : Binary) (a b : Box) : Box :=
  match op with
  | .add => ⟨a.lo+b.lo,a.hi+b.hi⟩
  | .sub => ⟨a.lo-b.hi,a.hi-b.lo⟩
  | .mul => corners (· * ·) a b
  | .div => corners truncDiv a b
  | .min | .and => ⟨min a.lo b.lo,min a.hi b.hi⟩
  | .max | .or => ⟨max a.lo b.lo,max a.hi b.hi⟩
  | _ => ⟨0,1⟩

def allowed (op : Binary) (d : Box) : Prop :=
  match op with
  | .div => d.hi < 0 ∨ 0 < d.lo
  | _ => True

theorem arithmetic_ok (op : Binary) {a b : Box} {x y : Int}
    (ax : Has a x) (byy : Has b y) (ok : allowed op b) :
    Has (arithmetic op a b) (calculate op x y) := by
  cases op
  case mul => exact product ax byy
  case div => exact quotient ax byy ok
  all_goals simp only [arithmetic,calculate,Has] at ax byy ⊢
  all_goals first | omega | split <;> omega

abbrev Ranges := Nat → Box

/-- Only equal register numbers witness an aliased operand. Equal
    interval endpoints say nothing about equality of the runtime values. -/
def tighter (op : Binary) (i j : Nat) (r : Ranges) : Box :=
  let a := r i
  let b := r j
  let usual := arithmetic op a b
  match op with
  | .mul => if i = j then ⟨max 0 usual.lo,usual.hi⟩ else usual
  | .sub => if i = j then point 0 else usual
  | .eq => if i = j then point 1 else if a.hi < b.lo ∨ b.hi < a.lo then point 0 else usual
  | .ne => if i = j then point 0 else if a.hi < b.lo ∨ b.hi < a.lo then point 1 else usual
  | .le => if a.hi ≤ b.lo then point 1 else if b.hi < a.lo then point 0 else usual
  | .lt => if a.hi < b.lo then point 1 else if b.hi ≤ a.lo then point 0 else usual
  | .ge => if b.hi ≤ a.lo then point 1 else if a.hi < b.lo then point 0 else usual
  | .gt => if b.hi < a.lo then point 1 else if a.hi ≤ b.lo then point 0 else usual
  | _ => usual

theorem tighter_ok (op : Binary) (i j : Nat) (r : Ranges) (v : Values)
    (cov : ∀ k, Has (r k) (v k)) (ok : allowed op (r j)) :
    Has (tighter op i j r) (calculate op (v i) (v j)) := by
  have usual := arithmetic_ok op (cov i) (cov j) ok
  have x := cov i
  have y := cov j
  cases op
  case mul =>
    by_cases same : i = j
    · subst j
      have square : 0 ≤ v i * v i := by
        by_cases pos : 0 ≤ v i
        · exact Int.mul_nonneg pos pos
        exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      simp only [Has,tighter,if_pos rfl,calculate] at usual ⊢
      change max 0 (arithmetic .mul (r i) (r i)).lo ≤ v i * v i ∧
        v i * v i ≤ (arithmetic .mul (r i) (r i)).hi
      omega
    · simpa only [tighter, if_neg same] using usual
  case sub =>
    by_cases same : i = j
    · subst j; simp [tighter,point,calculate,Has]
    · simpa only [tighter, if_neg same] using usual
  case eq | ne =>
    by_cases same : i = j
    · subst j; simp [tighter,point,calculate,Has]
    · simp only [Has,tighter,if_neg same,point,calculate,arithmetic] at x y ⊢
      repeat' split
      all_goals first | decide | omega
  case lt | le | gt | ge =>
    simp only [Has,tighter,point,calculate,arithmetic] at x y ⊢
    repeat' split
    all_goals first | decide | omega
  all_goals exact usual

def boxOf (r : Ranges) : Instr → Box
  | .input _ a b _ | .old _ a b _ => ⟨a,b⟩
  | .clock j => ⟨0,j⟩
  | .literal v => point v
  | .binary op i j => tighter op i j r
  | .inv i => ⟨1-(r i).hi,1-(r i).lo⟩
  | .select _ i j => span (r i) (r j)
  | .next _ i _ _ | .write _ i _ _ _ _ => r i
  | _ => point 0

def inside (b : Box) (a c : Int) : Bool := decide (a ≤ b.lo ∧ b.hi ≤ c)

def ok (r : Ranges) (op : Instr) : Bool :=
  let v := boxOf r op
  let fits32 := inside v (-2147483648) 2147483647
  match op with
  | .binary .div _ j => decide ((r j).hi < 0 ∨ 0 < (r j).lo) && fits32
  | .inv _ | .select _ _ _ | .binary _ _ _ => fits32
  | .next _ _ a b | .write _ _ a b _ _ => inside v a b
  | _ => true

def explicit (r : Values) : Instr → Prop
  | .check i | .ensure i => r i = 1
  | _ => True

theorem included {v : Int} {b : Box} {a c : Int} (h : Has b v)
    (sub : inside b a c = true) : a ≤ v ∧ v ≤ c := by
  simp only [inside,decide_eq_true_eq] at sub
  exact ⟨Int.le_trans sub.1 h.1, Int.le_trans h.2 sub.2⟩

theorem step (image state vals : Values) (r : Ranges) (op : Instr)
    (cov : ∀ i, Has (r i) (vals i)) (good : ok r op = true)
    (pre : asks image state vals op) (valid : explicit vals op) :
    Has (boxOf r op) (value image state vals op) ∧
    promises vals (value image state vals op) op := by
  cases op with
  | binary k i j =>
    have allow : allowed k (r j) := by
      cases k <;> simp [allowed,ok] at good ⊢
      exact good.1
    have result : Has (boxOf r (.binary k i j)) (calculate k (vals i) (vals j)) :=
      tighter_ok k i j r vals cov allow
    refine ⟨result,?_⟩
    cases k
    case div =>
      have q := cov j
      simp only [ok,Bool.and_eq_true] at good
      exact ⟨by unfold allowed at allow; unfold Has at q; omega, included result good.2⟩
    all_goals exact included result good
  | inv i =>
    have q := cov i
    have v : Has (boxOf r (.inv i)) (1-vals i) := by
      simp only [Has,boxOf] at q ⊢
      omega
    exact ⟨v,included v good⟩
  | select k i j =>
    have l := cov i
    have h := cov j
    have v : Has (span (r i) (r j)) (if vals k = 1 then vals i else vals j) := by
      simp only [Has,span] at l h ⊢
      split <;> omega
    exact ⟨v,included v good⟩
  | next _ i _ _ | write _ i _ _ _ _ => exact ⟨cov i, included (cov i) good⟩
  | input | old | clock => exact ⟨pre,True.intro⟩
  | literal | require | ensure | check => exact ⟨⟨Int.le_refl _,Int.le_refl _⟩,valid⟩

def Valid (n : Nat) (bs : List Box) : List Instr → Bool
  | [] => true
  | op :: os =>
    let r := fun j => bs.getD (n-1-j) (point 0)
    ok r op && Valid (n+1) (boxOf r op :: bs) os

def Checks (image state : Values) (n : Nat) (rs : List Int) : List Instr → Prop
  | [] => True
  | op :: os =>
    let r := readReg n rs
    explicit r op ∧ Checks image state (n+1) (value image state r op :: rs) os

def implicitOnly : Instr → Bool
  | .check _ | .ensure _ => false
  | _ => true

theorem plain (image state : Values) (n : Nat) (rs : List Int) (code : List Instr)
    (h : code.all implicitOnly = true) : Checks image state n rs code := by
  induction code generalizing n rs with
  | nil => exact True.intro
  | cons op os ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    exact ⟨by cases op <;> simp [implicitOnly, explicit] at h ⊢, ih _ _ h.2⟩

def Covers (bs : List Box) (rs : List Int) :=
  ∀ i, Has (bs.getD i (point 0)) (rs.getD i 0)

theorem extend {rs : List Int} {bs : List Box} {b : Box} {v : Int}
    (h : Covers bs rs) (p : Has b v) : Covers (b::bs) (v::rs) := by
  intro i
  cases i with
  | zero => exact p
  | succ i => exact h i

theorem sound (image state : Values) (code : List Instr) (n : Nat) (bs : List Box)
    (rs : List Int) (cov : Covers bs rs) (bounds : Valid n bs code = true)
    (pre : domain image state n rs code) (checked : Checks image state n rs code) :
    goals image state n rs code := by
  induction code generalizing n bs rs with
  | nil => exact True.intro
  | cons op os ih =>
    rw [Valid, Bool.and_eq_true] at bounds
    rw [domain] at pre
    rw [Checks] at checked
    have res := step image state (readReg n rs) (fun j => bs.getD (n-1-j) (point 0))
      op (fun i => cov (n-1-i)) bounds.1 pre.1 checked.1
    exact ⟨res.2,ih _ _ _ (extend cov res.1) bounds.2 pre.2 checked.2⟩

theorem safe (code : List Instr) (image state : Values)
    (bounds : Valid 0 [] code = true)
    (check : domain image state 0 [] code → Checks image state 0 [] code) :
    Safe code image state := by
  apply (contract _ _ _ _ _ _ _).mpr
  intro h
  exact ⟨True.intro,sound _ _ _ _ _ _ (fun _ => ⟨Int.le_refl _, Int.le_refl _⟩)
    bounds h.2 (check h.2)⟩

/-- Can the boxes also prove every explicit check? This test has no
    bearing on the generated code. All checks still run in the guest. -/
def forced (r : Ranges) : Instr → Bool
  | .check i | .ensure i => inside (r i) 1 1
  | _ => true

def Always (n : Nat) (bs : List Box) : List Instr → Bool
  | [] => true
  | op :: os =>
    let r := fun j => bs.getD (n-1-j) (point 0)
    forced r op && Always (n+1) (boxOf r op :: bs) os

theorem forced_ok (r : Ranges) (v : Values) (op : Instr)
    (cov : ∀ i, Has (r i) (v i)) (h : forced r op = true) : explicit v op := by
  cases op with
  | check i | ensure i =>
    have insideOne := included (cov i) h
    change v i = 1
    omega
  | _ => exact True.intro

theorem by_bounds (image state : Values) (code : List Instr)
    (n : Nat) (bs : List Box) (rs : List Int) (cov : Covers bs rs)
    (bounds : Valid n bs code = true) (cert : Always n bs code = true)
    (pre : domain image state n rs code) : Checks image state n rs code := by
  induction code generalizing n bs rs with
  | nil => exact True.intro
  | cons op os ih =>
    rw [Valid, Bool.and_eq_true] at bounds
    rw [Always, Bool.and_eq_true] at cert
    rw [domain] at pre
    let r := fun j => bs.getD (n-1-j) (point 0)
    have h := forced_ok r (readReg n rs) op (fun i => cov (n-1-i)) cert.1
    have result := step image state (readReg n rs) r op (fun i => cov (n-1-i)) bounds.1 pre.1 h
    exact ⟨h,ih _ _ _ (extend cov result.1) bounds.2 cert.2 pre.2⟩

theorem automatic (code : List Instr) (image state : Values)
    (bounds : Valid 0 [] code = true) (cert : Always 0 [] code = true) :
    Safe code image state :=
  safe code image state bounds (by_bounds image state code 0 [] []
    (fun _ => ⟨Int.le_refl _, Int.le_refl _⟩) bounds cert)

#print axioms tighter_ok
#print axioms automatic

/-- Keep only the proof obligations for which a box alone is inconclusive.
    This list is a logical formula. It never replaces runtime checks. -/
def Residual (image state : Values) (n : Nat) (bs : List Box) (rs : List Int) :
    List Instr → Prop
  | [] => True
  | op :: os =>
    let r := fun j => bs.getD (n-1-j) (point 0)
    let v := readReg n rs
    (forced r op = false → explicit v op) ∧
      Residual image state (n+1) (boxOf r op :: bs) (value image state v op :: rs) os

theorem residual (image state : Values) (code : List Instr)
    (n : Nat) (bs : List Box) (rs : List Int) (cov : Covers bs rs)
    (bounds : Valid n bs code = true)
    (pre : domain image state n rs code) (cert : Residual image state n bs rs code) :
    Checks image state n rs code := by
  induction code generalizing n bs rs with
  | nil => exact True.intro
  | cons op os ih =>
    rw [Valid, Bool.and_eq_true] at bounds
    rw [Residual] at cert
    rw [domain] at pre
    let r := fun j => bs.getD (n-1-j) (point 0)
    have h : explicit (readReg n rs) op := by
      cases eq : forced r op with
      | false => exact cert.1 eq
      | true => exact forced_ok r (readReg n rs) op (fun i => cov (n-1-i)) eq
    have result := step image state (readReg n rs) r op (fun i => cov (n-1-i)) bounds.1 pre.1 h
    exact ⟨h,ih _ _ _ (extend cov result.1) bounds.2 pre.2 cert.2⟩

theorem remaining (code : List Instr) (image state : Values)
    (bounds : Valid 0 [] code = true)
    (proof : domain image state 0 [] code → Residual image state 0 [] [] code) :
    Safe code image state :=
  safe code image state bounds (fun legal => residual image state code 0 [] []
    (fun _ => ⟨Int.le_refl _, Int.le_refl _⟩) bounds legal (proof legal))

#print axioms remaining
#print axioms safe
end ClockwingBounds

namespace ClockwingPredicates

-- Move equality with a constant through a join before considering a
-- branch split. These equivalences hold for *all* integers.
theorem if_eq (p : Prop) [Decidable p] (x y z : Int) :
    (if p then x else y) = z ↔ (p ∧ x = z) ∨ (¬ p ∧ y = z) := by
  by_cases h : p <;> simp [h]

theorem max_eq (a b k : Int) :
    max a b = k ↔ (a ≤ k ∧ b ≤ k) ∧ (a = k ∨ b = k) := by omega

theorem min_eq (a b k : Int) :
    min a b = k ↔ (k ≤ a ∧ k ≤ b) ∧ (a = k ∨ b = k) := by omega

theorem sub_eq (a b k : Int) : a - b = k ↔ b = a - k := by omega

theorem upper (p : Prop) [Decidable p] : (if p then (1:Int) else 0) ≤ 1 := by
  split <;> omega
theorem lower (p : Prop) [Decidable p] : 0 ≤ (if p then (1:Int) else 0) := by
  split <;> omega
theorem one_le (p : Prop) [Decidable p] : 1 ≤ (if p then (1:Int) else 0) ↔ p := by
  by_cases h : p <;> simp [h]
theorem le_zero (p : Prop) [Decidable p] : (if p then (1:Int) else 0) ≤ 0 ↔ ¬p := by
  by_cases h : p <;> simp [h]
theorem le_min (a b k : Int) : k ≤ min a b ↔ k ≤ a ∧ k ≤ b := by omega
theorem max_le (a b k : Int) : max a b ≤ k ↔ a ≤ k ∧ b ≤ k := by omega
theorem min_le (a b k : Int) : min a b ≤ k ↔ a ≤ k ∨ b ≤ k := by omega
theorem le_max (a b k : Int) : k ≤ max a b ↔ k ≤ a ∨ k ≤ b := by omega
theorem not_both (a b : Int) : 1 - min a b = max (1 - a) (1 - b) := by omega
theorem one_sub (x : Int) : 1 - x ≤ 1 ↔ 0 ≤ x := by omega

-- Comparisons return integer flags. Abstract those flags while choosing
-- a branch so that a single condition schedules just one case split.

def flag (p : Prop) [Decidable p] : Int := if p then 1 else 0
theorem pack (p : Prop) [Decidable p] : (if p then (1:Int) else 0) = flag p := rfl
theorem is_on (p : Prop) [Decidable p] : flag p = 1 ↔ p := by
  by_cases h : p <;> simp [flag,h]
theorem guard_left (x : Int) (p : Prop) [Decidable p] :
    min x (flag p) = 1 ↔ 1 ≤ x ∧ p := by
  by_cases h : p <;> simp [flag,h] <;> omega
theorem guard_right (x : Int) (p : Prop) [Decidable p] :
    min (flag p) x = 1 ↔ p ∧ 1 ≤ x := by
  by_cases h : p <;> simp [flag,h] <;> omega
theorem flag_true : flag True = 1 := rfl
theorem flag_false : flag False = 0 := rfl

theorem eq_one (x : Int) : x = 1 ↔ x ≤ 1 ∧ 1 ≤ x := by omega
theorem one_eq (x : Int) : 1 = x ↔ x ≤ 1 ∧ 1 ≤ x := by omega
theorem flag_upper (p : Prop) [Decidable p] : flag p ≤ 1 := by unfold flag; split <;> omega
theorem flag_positive (p : Prop) [Decidable p] : 1 ≤ flag p ↔ p := by
  by_cases h : p <;> simp [flag,h]
theorem one_sub_le (x : Int) : 1 ≤ 1 - x ↔ x ≤ 0 := by omega

end ClockwingPredicates

/-- Normalize integer tests through joins before invoking the linear
    arithmetic procedure. The kernel checks the resulting proof.
    Keep the raw formula as a fallback for division or range arguments. -/
macro "clockwing_predicate" : tactic => `(tactic|
  first
  | (intro pre
     simp only [ClockwingIR.truncDiv, ClockwingPredicates.not_both]
     simp [ClockwingIR.fits]
     repeat' first | contradiction | (split <;> simp_all) | omega
     done)
  | simp only [ne_eq,ClockwingPredicates.if_eq,ClockwingPredicates.max_eq,ClockwingPredicates.min_eq,
    ClockwingPredicates.sub_eq,ClockwingPredicates.upper,ClockwingPredicates.lower,ClockwingPredicates.one_le,ClockwingPredicates.le_zero,
    ClockwingPredicates.le_min,ClockwingPredicates.max_le,ClockwingPredicates.min_le,ClockwingPredicates.le_max,ClockwingPredicates.one_sub,
    Int.reduceEq,Int.reduceLE,Int.reduceSub,and_true,true_and,false_and,and_false,or_false,false_or,
    true_or,or_true,not_false_eq_true,not_true] <;> omega
  | simp [ClockwingIR.truncDiv, ClockwingIR.fits] <;> omega
  | simp only [ClockwingIR.truncDiv,ClockwingIR.fits,true_and] <;> omega
  | omega)

/- Keep predicates in their arithmetic representation until the control
    flow is decided. Splitting on every comparison inside a conjunction
    multiplies the number of cases needlessly. Bound the depth of this
    search, and keep the original arithmetic tactic as a fallback. -/
open ClockwingPredicates in
macro "clockwing_joins" : tactic => `(tactic|
  (intro env
   simp only [pack,is_on,ne_eq]
   simp only [guard_left,guard_right]
   iterate 5
     all_goals try
       split <;> try simp (disch := decide) [Int.min_eq_left, Int.min_eq_right,
         flag_true,flag_false,is_on,guard_left,guard_right]
   all_goals simp only [one_eq,eq_one,le_min,max_le,min_le,le_max,one_sub,one_sub_le,
       flag_upper,flag_positive] <;> (try simp only [flag] at *) <;>
       (first | omega | (simp_all [le_max,max_le,min_le,le_min] <;> omega))
   done))

/- A decision on a single input can occur many times after expanding a
   bounded loop. Split on the underlying equality once per path. The
   elaborator selects an existing test and applies Lean's byCases. It
   supplies no facts about the program. Every branch still needs a proof. -/
namespace ClockwingDiscriminants
open Lean Lean.Elab.Tactic

private def decision (c : Expr) : Bool := Id.run do
  if !(c.isAppOfArity ``Eq 3 || c.isAppOfArity ``Ne 3) then return false
  let x := c.getArg! 1
  let y := c.getArg! 2
  return (x.getAppFn.isFVar && (y.getAppFn.isFVar || !y.hasFVar)) ||
         (y.getAppFn.isFVar && !x.hasFVar)

elab "clockwing_branch" : tactic => liftMetaTactic fun g => do
  let some e := (← g.getType).find? decision
    | throwError "no direct comparison of scalar inputs"
  let (yes,no) ← g.byCases e
  pure [yes.mvarId,no.mvarId]

end ClockwingDiscriminants

namespace ClockwingPredicates

theorem flag_and (p q : Prop) [Decidable p] [Decidable q] :
    min (flag p) (flag q) = flag (p ∧ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [flag,hp,hq] <;> decide
theorem flag_or (p q : Prop) [Decidable p] [Decidable q] :
    max (flag p) (flag q) = flag (p ∨ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [flag,hp,hq] <;> decide
theorem flag_or_zero (p : Prop) [Decidable p] : max 0 (flag p) = flag p := by
  by_cases hp : p <;> simp [flag,hp] <;> decide
theorem flag_or_one (p : Prop) [Decidable p] : max 1 (flag p) = 1 := by
  by_cases hp : p <;> simp [flag,hp] <;> decide
theorem flag_and_left (p : Prop) [Decidable p] : min 1 (flag p) = flag p := by
  by_cases hp : p <;> simp [flag,hp] <;> decide
theorem flag_and_right (p : Prop) [Decidable p] : min (flag p) 1 = flag p := by
  by_cases hp : p <;> simp [flag,hp] <;> decide
theorem clip_lo (x n : Int) (a : n-1 ≤ x) (b : ¬ x = n-1) : max x n = x := by omega
theorem clip_hi (x n : Int) (a : x ≤ n+1) (b : ¬ x = n+1) : min x n = x := by omega
theorem clip_zero (x : Int) : max x 1 = 0 ↔ False := by rw [Int.max_def]; split <;> simp only [iff_false] <;> omega
end ClockwingPredicates

open ClockwingPredicates in
macro "clockwing_decision" : tactic => `(tactic|
  (clockwing_branch <;>
   simp only [*,ne_eq,flag_true,flag_false,Int.reduceEq,Int.reduceLE,Int.reduceLT,ite_self,
    if_true,if_false,not_true,not_false_eq_true,and_true,true_and,false_and,and_false,
    Int.reduceAdd,Int.reduceSub,Int.zero_add,Int.add_zero,clip_lo,clip_hi,clip_zero,eq_self]))

/- Normalize integer flags before deciding the tests in a guarded
    continuation. Use at most eight case splits along any path. -/
open ClockwingPredicates in
macro "clockwing_paths" : tactic => `(tactic|
  (intro env
   try simp only [ne_eq,ClockwingPredicates.pack,is_on,flag_and,flag_or,flag_or_zero,flag_or_one,
       flag_and_left,flag_and_right,flag_true,flag_false,and_true,true_and,
       or_false,false_or,true_or,or_true,false_and,and_false,not_true,not_false_eq_true]
   try simp only [clip_zero]
   clockwing_decision
   iterate 7
     all_goals try clockwing_decision
   all_goals try simp only [flag,Int.max_def,Int.min_def, *,Int.reduceEq,Int.reduceLE,Int.reduceLT,
       ite_self,if_true,if_false,not_true,not_false_eq_true,and_true,true_and,
       or_false,false_or,or_true,true_or]
   all_goals omega
   done))

namespace ClockwingDiscriminants
open Lean Lean.Elab.Tactic

/-- Look for an integer range restriction on a single input. Under a
    precondition the bound may already follow from the admitted domain.
    Generate its equality as a separate goal before using any rewrite. -/
private def restrictedInput (c : Expr) : Bool :=
  (c.isAppOfArity ``Min.min 4 || c.isAppOfArity ``Max.max 4) &&
    (c.getArg! 2).getAppFn.isFVar && !(c.getArg! 3).hasFVar

elab "clockwing_clip_goal" : tactic => liftMetaTactic fun g => g.withContext do
  let some e := (← g.getType).find? restrictedInput
    | throwError "no direct restriction of an input"
  let eq ← Meta.mkEq e (e.getArg! 2)
  let proof ← Meta.mkFreshExprMVar eq .syntheticOpaque
  let (_,next) ← g.note `bound proof (some eq)
  pure [proof.mvarId!,next]

end ClockwingDiscriminants

macro "clockwing_clip" : tactic => `(tactic|
  (clockwing_clip_goal
   · omega
   simp only [*]))

macro "clockwing_restrictions" : tactic => `(tactic|
  (intro env
   simp only [ne_eq,ClockwingPredicates.pack,ClockwingPredicates.is_on] at env
   clockwing_clip
   iterate 7
     all_goals try clockwing_clip
   all_goals (revert env; clockwing_paths)
   done))

/-- Solve independent checks separately. An assertion used to refine a
    later path still has to hold in the original environment. -/
macro "clockwing_predicates" : tactic => `(tactic|
  first
  | clockwing_restrictions
  | clockwing_paths
  | clockwing_joins
  | (intro env
     repeat' apply And.intro
     all_goals revert env; clockwing_predicate
     done)
  | clockwing_predicate)

/- Normalize finite conjunctions and disjunctions of integer tests. -/
open ClockwingPredicates in
macro "clockwing_boolean" : tactic => `(tactic|
  simp only [eq_one,le_min,max_le,min_le,le_max,one_le,upper,ClockwingIR.fits,
    true_and,and_true] <;> omega)

/- The integer flag for a match may select an entire predicate. When
    the observable result contains an option, split those flags before
    giving arithmetic to omega. Each split also rewrites that option's
    projection in the conclusion. Retain the general tactics as a fallback. -/
open ClockwingPredicates in
macro "clockwing_choices" : tactic => `(tactic|
  (simp only [ClockwingPredicates.pack,is_on,flag_and,flag_or,flag_true,flag_false,ne_eq,
      Int.reduceEq,Int.reduceLE,Int.reduceLT,and_true,true_and,false_and,and_false,or_false,false_or,
      true_or,or_true,not_false_eq_true,not_true]
   iterate 8
     all_goals try (split <;> try simp only [*,is_on,Int.reduceEq,Int.reduceLT,Int.reduceLE,
       if_false,if_true,not_true,not_false_eq_true,and_true,true_and,false_and,and_false,
       or_false,false_or,true_or,or_true])
   all_goals first | (intros; trivial) | omega
   done))

namespace ClockwingComparisons

/- A candidate proof for results that depend on a small set of comparisons.
   Generalization strengthens the goal, as the comparisons need not be
   independent. Failure of this technique makes no claim about the program. -/
def bit (b : Bool) : Int := if b then 1 else 0
theorem asBit (p : Prop) [Decidable p] :
    (if p then 1 else 0 : Int) = bit (decide p) := by
  simp [bit]

open Lean Lean.Meta Lean.Elab.Tactic

private def operand (x : Expr) : Bool :=
  x.isFVar || (x.getAppFn.isFVar && x.getAppArgs.all (fun e => !e.hasFVar)) || !x.hasFVar

private def test (e : Expr) : Bool := Id.run do
  if !e.hasFVar || !e.isAppOfArity ``decide 2 then return false
  let c := e.getArg! 0
  let some op := c.getAppFn.constName? | return false
  if ![``Eq,``Ne,``LE.le,``LT.lt,``GE.ge,``GT.gt].contains op then return false
  let n := c.getAppNumArgs
  return n ≥ 2 && operand (c.getArg! (n-2)) && operand (c.getArg! (n-1))

elab "clockwing_generalize_comparisons" : tactic => liftMetaTactic fun g => g.withContext do
  let target ← instantiateMVars (← g.getType)
  let rest := target.replace fun e => if test e then some (mkConst ``Bool.false) else none
  if rest.hasFVar then throwError "data values remain after abstracting comparisons"
  let atoms ← IO.mkRef (#[] : Array Expr)
  Expr.forEachWhere test (fun e => do
    let a ← atoms.get
    if !a.contains e then
      if a.size ≥ 9 then throwError "more than nine input comparisons"
      atoms.set (a.push e)) target true
  let terms ← atoms.get
  if terms.isEmpty then throwError "no comparison-only obligations"
  let (bits, generalized) ← g.generalize (terms.map fun expr => {expr : GeneralizeArg})
  let (_,closed) ← generalized.revert bits
  if (← closed.getType).hasFVar then throwError "not a closed comparison formula"
  pure [closed]

end ClockwingComparisons

macro "clockwing_comparisons" : tactic => `(tactic|
  (intro _
   simp only [ClockwingComparisons.asBit]
   clockwing_generalize_comparisons
   decide +kernel))

/- A single scalar input often has correlated threshold checks. In that case
   try integer arithmetic on the conjunction before splitting it into cases.
   Only the success of the arithmetic proof discharges the obligation. -/
namespace ClockwingSingle
open Lean Lean.Meta Lean.Elab.Tactic

elab "clockwing_single_read" : tactic => liftMetaTactic fun g => g.withContext do
  let target ← instantiateMVars (← g.getType)
  let own (e : Expr) := e.getAppFn.isFVar && e.getAppArgs.all (fun a => !a.hasFVar)
  let inputs ← IO.mkRef (none : Option Expr)
  let choices ← IO.mkRef (0 : Nat)
  -- Descend through the condition and both arms of an ite. Stop at a
  -- complete read so the function and its application count only once.
  target.forEach' fun e => do
    if own e then
      if let some prev ← inputs.get then
        if prev != e then throwError "multiple input reads"
      else
        inputs.set (some e)
      return false
    if e.isAppOfArity ``ite 5 then
      if (← choices.get) ≥ 12 then throwError "large scalar decision"
      choices.modify (· + 1)
    return true
  if (← inputs.get).isNone then throwError "no direct input reads"
  pure [g]

end ClockwingSingle

macro "clockwing_scalar" : tactic => `(tactic|
  (intro _
   clockwing_single_read
   omega))

/- The domain and the remaining statements still use the actual values.
   Reduce closed interval decisions before doing symbolic reasoning. -/
macro "clockwing_remaining" : tactic => `(tactic|
  (apply ClockwingBounds.remaining
   · decide +kernel
   · dsimp only [ClockwingBounds.Residual,ClockwingBounds.explicit,ClockwingLower.Logic.domain,
       ClockwingLower.Logic.value,ClockwingLower.Logic.readReg,ClockwingLower.Logic.asks,
       ClockwingIR.calculate,List.getD,List.getElem?_cons_zero,List.getElem?_cons_succ,
       Option.getD,Nat.reduceAdd,Nat.sub_zero,Nat.reduceSub]
     try simp (config := {decide := true}) only [true_and,and_true,implies_true, false_implies, true_implies]
     all_goals first | clockwing_comparisons | clockwing_scalar | clockwing_predicates))
