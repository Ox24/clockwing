/- Check the proof shortcuts and the conditions that must select a fallback. -/
import Intervals

namespace ComparisonControls
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem conjunction (x y z : Int) : True →
    min (if x = y then 1 else 0 : Int) (if y ≤ z then 1 else 0) +
       max (if x = y then 1 else 0 : Int) (if y ≤ z then 1 else 0) =
    (if x = y then 1 else 0 : Int) + (if y ≤ z then 1 else 0) := by
  clockwing_comparisons

theorem all_orders (x y : Int) : True →
    0 ≤ (if x = y then 1 else 0 : Int) + (if x ≠ y then 1 else 0) +
      (if x < y then 1 else 0) + (if x ≤ y then 1 else 0) +
      (if x > y then 1 else 0) + (if x ≥ y then 1 else 0) := by
  clockwing_comparisons

theorem repeated (x y : Int) : True →
    ((if x = y then 1 else 0 : Int) * (if x = y then 1 else 0) =
      (if x = y then 1 else 0 : Int)) := by
  clockwing_comparisons

theorem dependent (x y : Int) : True →
    (if x = y then 1 else 0 : Int) + (if y ≠ x then 1 else 0) = 1 := by
  fail_if_success clockwing_comparisons
  intro _
  by_cases e : x = y
  · simp [e]
  · have ne := Ne.symm e
    simp [e,ne]

theorem requires (x y : Int) : x = y → (if x = y then 1 else 0 : Int) = 1 := by
  fail_if_success clockwing_comparisons
  exact fun h => if_pos h

theorem value (x y : Int) : x = y → (if x = y then 1 else 0 : Int) + x = 1 + y := by
  fail_if_success clockwing_comparisons
  intro h; rw [h, if_pos rfl]

theorem too_many (x : Int) : True →
    0 ≤ (if x = 0 then 1 else 0 : Int) + (if x = 1 then 1 else 0) +
      (if x = 2 then 1 else 0) + (if x = 3 then 1 else 0) +
      (if x = 4 then 1 else 0) + (if x = 5 then 1 else 0) +
      (if x = 6 then 1 else 0) + (if x = 7 then 1 else 0) +
      (if x = 8 then 1 else 0) + (if x = 9 then 1 else 0) := by
  fail_if_success clockwing_comparisons
  intro _
  have ok : ∀ a b : Int, 0 ≤ (if a = b then 1 else 0 : Int) := by
    intro a b; split <;> decide
  repeat' apply Int.add_nonneg
  all_goals exact ok _ _

theorem false_contract : ¬ (∀ x y : Int, True → (if x = y then 1 else 0 : Int) = 1) := by
  intro claim
  have wrong := claim 0 1 True.intro
  exact (by decide : (if (0:Int) = 1 then 1 else 0 : Int) ≠ 1) wrong

theorem threshold (port : Nat → Int) : True →
    (if port 0 < 128 then 1 else 0 : Int) + (if 128 ≤ port 0 then 1 else 0) = 1 := by
  fail_if_success clockwing_comparisons
  clockwing_scalar

theorem two_inputs (port : Nat → Int) : True →
    0 ≤ (if port 0 < 128 then 1 else 0 : Int) + (if port 1 < 128 then 1 else 0) := by
  fail_if_success clockwing_scalar
  clockwing_comparisons

theorem false_case (port : Nat → Int) : True → (if port 0 ≤ 0 then 1 else 0 : Int) = 1 ∨ 0 < port 0 := by
  fail_if_success (intro _; left; exact (by clockwing_single_read; omega))
  intro _
  split <;> omega

#print axioms threshold
#print axioms two_inputs
#print axioms false_case
#print axioms conjunction
#print axioms all_orders
#print axioms repeated
#print axioms dependent
#print axioms requires
#print axioms value
#print axioms too_many
#print axioms false_contract
end ComparisonControls
