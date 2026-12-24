/- The reference arithmetic uses mathematical integers. The backend
   widens both operands, computes a signed i64 and checks before i32.wrap.
   Division has a separate zero test and truncates toward zero. -/
import Clockwing.Terms
set_option autoImplicit false
namespace ClockwingLower
open ClockwingTrace

def exactMath (x y : Int) : Pair64 → Int
  | .add => x+y
  | .sub => x-y
  | .mul => x*y
  | .divS => x.tdiv y

def min32 : Wide := BitVec.ofInt 64 (-2147483648)
def max32 : Wide := BitVec.ofInt 64 2147483647

def full (op : Pair64) (x y : Word) : Wide :=
  op.run (x.signExtend 64) (y.signExtend 64)

def zeroDiv (y : Word) : Pair64 → Bool
  | .divS => y == 0
  | _ => false

def overflow (v : Wide) : Bool := v.slt min32 || max32.slt v

theorem bounds32 (x : Word) : -2147483648 ≤ x.toInt ∧ x.toInt ≤ 2147483647 :=
  ⟨BitVec.le_toInt x, BitVec.toInt_le⟩

theorem wide_distinct (x : Word) : x.signExtend 64 ≠ BitVec.intMin 64 := by
  intro h
  have t := congrArg BitVec.toInt h
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_intMin_of_pos (by decide)] at t
  have := bounds32 x
  omega

theorem wide_safe (op : Pair64) (x y : Word) (h : zeroDiv y op = false) :
    op.safe (x.signExtend 64) (y.signExtend 64) = true := by
  cases op <;> try rfl
  have yn : y.signExtend 64 ≠ 0 := by
    intro hy
    have q := congrArg BitVec.toInt hy
    rw [BitVec.toInt_signExtend_of_le (by decide)] at q
    have ey : y = 0 := BitVec.toInt_inj.mp q
    simp [zeroDiv, ey] at h
  simp [Pair64.safe, wide_distinct]
  exact yn

theorem product_bound (x y : Int) (a : -2147483648 ≤ x ∧ x ≤ 2147483647)
    (b : -2147483648 ≤ y ∧ y ≤ 2147483647) :
    -4611686018427387904 ≤ x*y ∧ x*y ≤ 4611686018427387904 := by
  by_cases h : 0 ≤ y
  · have l := Int.mul_le_mul_of_nonneg_right a.1 h
    have r := Int.mul_le_mul_of_nonneg_right a.2 h
    omega
  · have n : y ≤ 0 := by omega
    have r := Int.mul_le_mul_of_nonpos_right a.1 n
    have l := Int.mul_le_mul_of_nonpos_right a.2 n
    omega

theorem full_exact (op : Pair64) (x y : Word) :
    (full op x y).toInt = exactMath x.toInt y.toInt op := by
  have a := bounds32 x
  have b := bounds32 y
  have c := product_bound _ _ a b
  have cast : ∀ w : Word, (w.signExtend 64).toInt = w.toInt :=
    fun _ => BitVec.toInt_signExtend_of_le (by decide)
  cases op with
  | divS =>
    rw [full, Pair64.run, BitVec.toInt_sdiv_of_ne_or_ne _ _ (Or.inl (wide_distinct x)),
        cast, cast, exactMath]
  | add | sub | mul =>
    simp only [full, Pair64.run, exactMath, BitVec.toInt_add, BitVec.toInt_sub,
      BitVec.toInt_mul, cast]
    apply Int.bmod_eq_self_of_le <;> omega

theorem overflow_test (v : Wide) :
    overflow v = true ↔ v.toInt < -2147483648 ∨ 2147483647 < v.toInt := by
  have a : min32.toInt = -2147483648 := by decide
  have b : max32.toInt = 2147483647 := by decide
  simp [overflow, BitVec.slt_iff_toInt_lt, a, b]

theorem narrowed (v : Wide) (fits : overflow v = false) :
    v.truncate 32 = BitVec.ofInt 32 v.toInt := by
  have range : ¬(v.toInt < -2147483648 ∨ 2147483647 < v.toInt) :=
    fun h => Bool.false_ne_true (fits.symm.trans ((overflow_test v).mpr h))
  have left : -2147483648 ≤ v.toInt := by omega
  have right : v.toInt < 2147483648 := by omega
  have ext : (BitVec.ofInt 32 v.toInt).signExtend 64 = v := by
    apply BitVec.toInt_inj.mp
    rw [BitVec.toInt_signExtend_of_le (by decide),
        BitVec.toInt_ofInt_eq_self (by decide) left right]
  calc
    v.truncate 32 = ((BitVec.ofInt 32 v.toInt).signExtend 64).truncate 32 :=
      congrArg (BitVec.truncate 32) ext.symm
    _ = _ := by
      generalize BitVec.ofInt 32 v.toInt = z
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
      simp [hi, show i < 64 by omega]

#print axioms wide_safe
#print axioms full_exact
#print axioms narrowed
end ClockwingLower
