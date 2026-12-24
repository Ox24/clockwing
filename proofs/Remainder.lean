/- Mathematical checks for the two arithmetic paths of signed remainder.
   Each individual guest additionally proves every intermediate fits. -/
import FunctionValues
import Intervals
set_option autoImplicit false
namespace ClockwingFront.Functions
open ClockwingIR

theorem residual_identity (x d : Int) :
    x - truncDiv x d * d = x.tmod d := by
  rw [ClockwingBounds.quotient_eq, Int.tmod_def,Int.mul_comm]

theorem signed_bounds (x d : Int) (nz : d ≠ 0) :
    -(magnitude d) < x.tmod d ∧ x.tmod d < magnitude d := by
  unfold magnitude
  by_cases pos : 0 < d
  · rw [Int.max_eq_left (by omega : -d ≤ d)]
    exact ⟨Int.lt_tmod_of_pos x pos,Int.tmod_lt_of_pos x pos⟩
  · rw [Int.max_eq_right (by omega : d ≤ -d),← Int.tmod_neg x d]
    exact ⟨Int.lt_tmod_of_pos x (by omega),Int.tmod_lt_of_pos x (by omega)⟩

theorem residual_projection (x d lo hi l h : Int) (nz : d ≠ 0)
    (arg : lo ≤ x ∧ x ≤ hi) (divisor : l ≤ d ∧ d ≤ h) :
    let b := max (magnitude l) (magnitude h) - 1
    let low := if lo < 0 then -b else 0
    let high := if hi > 0 then b else 0
    min (max (x - truncDiv x d * d) low) high = x.tmod d := by
  have tight := signed_bounds x d nz
  have nonneg : 0 ≤ x → 0 ≤ x.tmod d := Int.tmod_nonneg d
  have nonpos : x ≤ 0 → x.tmod d ≤ 0 := by
    intro n
    have e := Int.tmod_nonneg d (by omega : 0 ≤ -x)
    rw [Int.neg_tmod] at e
    omega
  rw [residual_identity]
  simp only [magnitude] at tight ⊢
  by_cases a : lo < 0 <;> by_cases b : hi > 0
  all_goals try have := nonneg (by omega)
  all_goals try have := nonpos (by omega)
  all_goals omega

theorem unit_divisor (x d : Int) (unit : magnitude d = 1) : x.tmod d = 0 := by
  have nz : d ≠ 0 := by unfold magnitude at unit; omega
  have h := signed_bounds x d nz
  omega

theorem split_identity (x d : Int) :
    (min x 0).tmod d + (max x 0).tmod d = x.tmod d := by
  by_cases h : x ≤ 0
  · rw [Int.min_eq_left h, Int.max_eq_right h, Int.zero_tmod, Int.add_zero]
  · have l : 0 ≤ x := by omega
    rw [Int.min_eq_right l, Int.max_eq_left l, Int.zero_tmod, Int.zero_add]

theorem exceptional_divisor (x : Int) (l : -2147483648 < x) (h : x ≤ 2147483647) :
    x.tmod (-2147483648) = x := by
  rw [Int.tmod_neg]
  by_cases pos : 0 ≤ x
  · rw [Int.tmod_def,Int.tdiv_eq_zero_of_lt pos (by omega),Int.mul_zero,Int.sub_zero]
  · have q := Int.tdiv_eq_zero_of_lt (by omega : 0 ≤ -x) (by omega : -x < 2147483648)
    rw [Int.neg_tdiv] at q
    rw [Int.tmod_def,show x.tdiv 2147483648 = 0 by omega,Int.mul_zero,Int.sub_zero]

theorem wide_identity (x d : Int) (l : -2147483648 ≤ x) (h : x ≤ 2147483647) :
    let clipped := max x (-2147483647)
    (if x = -2147483648 then Int.tmod (-2147483648) d
     else if d = -2147483648 then clipped
     else (min clipped 0).tmod d + (max clipped 0).tmod d) = x.tmod d := by
  by_cases lowest : x = -2147483648
  · simp [lowest]
  · have eq : max x (-2147483647) = x := by omega
    simp only [lowest, ↓reduceIte, eq, split_identity]
    split
    · next dmin => subst d; exact (exceptional_divisor x (by omega) h).symm
    · rfl

#print axioms residual_identity
#print axioms residual_projection
#print axioms wide_identity
#print axioms unit_divisor
end ClockwingFront.Functions
