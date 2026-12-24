/- The signed and Boolean cases of the source-to-word correspondence. -/
import Clockwing.Bits
set_option autoImplicit false
namespace ClockwingLower
namespace Logic
open ClockwingIR ClockwingTrace

theorem division (x y : Int) : x.tdiv y = truncDiv x y := by
  unfold truncDiv
  by_cases a : x < 0
  · have h : 0 ≤ -x := by omega
    by_cases b : y < 0
    · rw [if_pos a, if_pos b, ← Int.tdiv_eq_ediv_of_nonneg h, Int.neg_tdiv_neg]
    · rw [if_pos a, if_neg b, ← Int.tdiv_eq_ediv_of_nonneg h, Int.neg_tdiv]
      simp
  · have h : 0 ≤ x := by omega
    by_cases b : y < 0
    · rw [if_neg a, if_pos b, ← Int.tdiv_eq_ediv_of_nonneg h, Int.tdiv_neg]
      simp
    · rw [if_neg a, if_neg b, Int.tdiv_eq_ediv_of_nonneg h]

theorem encode_fit (v : Int) (h : fits v) : (BitVec.ofInt 32 v).toInt = v := by
  unfold fits at h
  exact BitVec.toInt_ofInt_eq_self (by decide) h.1 (by omega)

theorem canonical (x : Word) (bit : Bit x.toInt) : x = 0 ∨ x = 1 := by
  rcases bit with h | h
  · exact Or.inl (BitVec.toInt_inj.mp h)
  · exact Or.inr (BitVec.toInt_inj.mp h)

theorem canonical_flag (x : Word) (bit : Bit x.toInt) :
    (flag (x == 0)).toInt = 1-x.toInt := by
  rcases canonical x bit with rfl | rfl <;> decide

theorem flag_prop (p : Prop) [Decidable p] :
    (flag (decide p)).toInt = if p then 1 else 0 := by
  by_cases v : p
  · rw [if_pos v,decide_eq_true v]; rfl
  · rw [if_neg v,decide_eq_false v]; rfl

theorem checked (x y : Word) (op : Pair64) (v : Int)
    (divisor : zeroDiv y op = false) (math : exactMath x.toInt y.toInt op = v)
    (bound : fits v) :
    checkedMath x y op = .accept (BitVec.ofInt 32 v) := by
  have within : ¬(v < -2147483648 ∨ 2147483647 < v) := by unfold fits at bound; omega
  simp only [checkedMath, math, divisor, Bool.false_eq_true, if_false, if_neg within]

theorem booleanAnd (x y : Word) (a : Bit x.toInt) (b : Bit y.toInt) :
    (x &&& y).toInt = min x.toInt y.toInt := by
  rcases canonical x a with rfl | rfl <;> rcases canonical y b with rfl | rfl <;> decide

theorem booleanOr (x y : Word) (a : Bit x.toInt) (b : Bit y.toInt) :
    (x ||| y).toInt = max x.toInt y.toInt := by
  rcases canonical x a with rfl | rfl <;> rcases canonical y b with rfl | rfl <;> decide

theorem binary_step (x y : Word) (op : Binary)
    (flags : (op = .and ∨ op = .or) → Bit x.toInt ∧ Bit y.toInt)
    (nonzero : op = .div → y.toInt ≠ 0)
    (bound : fits (calculate op x.toInt y.toInt)) :
    ∃ w, binary x y op = .accept w ∧ w.toInt = calculate op x.toInt y.toInt := by
  cases op with
  | add | sub | mul =>
    refine ⟨_, ?_, encode_fit _ bound⟩
    rw [binary]
    exact checked x y _ _ rfl rfl bound
  | div =>
    have nz : zeroDiv y .divS = false := by
      rw [zeroDiv, beq_eq_false_iff_ne]
      intro h
      exact nonzero rfl (by rw [h]; rfl)
    exact ⟨_,checked x y .divS _ nz (division _ _) bound,encode_fit _ bound⟩
  | and =>
    obtain ⟨a,b⟩ := flags (Or.inl rfl)
    exact ⟨_,rfl,booleanAnd _ _ a b⟩
  | or =>
    obtain ⟨a,b⟩ := flags (Or.inr rfl)
    exact ⟨_,rfl,booleanOr _ _ a b⟩
  | min | max =>
    rw [binary,calculate]
    refine ⟨_,rfl,?_⟩
    split <;> omega
  | eq =>
    refine ⟨_,rfl,?_⟩
    have same : (x == y) = decide (x.toInt = y.toInt) := by
      apply Bool.eq_iff_iff.mpr
      simp [BitVec.toInt_inj]
    rw [same,flag_prop]; rfl
  | ne =>
    refine ⟨_,rfl,?_⟩
    have diff : (x != y) = decide (x.toInt ≠ y.toInt) := by
      apply Bool.eq_iff_iff.mpr
      simp [BitVec.toInt_inj]
    rw [diff,flag_prop]; rfl
  | lt | le | gt | ge =>
    refine ⟨_,rfl,?_⟩
    rw [flag_prop]
    rfl

#print axioms binary_step
end Logic
end ClockwingLower
