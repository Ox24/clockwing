/- The local job counter cannot silently wrap. Widening before the
   successor check lets the reference use ordinary natural numbers. -/
import Clockwing.MathLower
set_option autoImplicit false
namespace ClockwingLower
open ClockwingTrace ClockwingIR

theorem unsigned (x : Word) : (x.zeroExtend 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := x.isLt; omega)]

theorem widen_add (x y : Word) :
    (x.zeroExtend 64 + y.zeroExtend 64).toNat = x.toNat + y.toNat := by
  rw [BitVec.toNat_add_of_lt, unsigned, unsigned]
  rw [unsigned,unsigned]
  have := x.isLt
  have := y.isLt
  omega

namespace Begin

def stepID (x : Word) := (x.zeroExtend 64 + 1).truncate 32

theorem tick_ok (x y : Word) :
    (x ≠ -1 ∧ stepID x = y) ↔ x.toNat + 1 = y.toNat := by
  have max : (-1 : Word).toNat = 4294967295 := by decide
  have one : (1 : Wide).toNat = 1 := by decide
  have b := x.isLt
  have c := y.isLt
  have mid : (x.zeroExtend 64 + 1).toNat = x.toNat + 1 := by
    rw [BitVec.toNat_add_of_lt, unsigned, one]
    rw [unsigned,one]
    omega
  have test : x = -1 ↔ x.toNat = 4294967295 := by
    rw [BitVec.toNat_eq, max]
  have eq : stepID x = y ↔ (x.toNat+1)%4294967296 = y.toNat := by
    rw [BitVec.toNat_eq, stepID, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, mid]
  unfold Ne
  rw [test, eq]
  by_cases hit : x.toNat = 4294967295
  · omega
  · rw [Nat.mod_eq_of_lt (show x.toNat+1 < 4294967296 by omega)]
    exact and_iff_right hit

theorem gap_ok (u : Snapshot) (s : Scratch) (r : Regs) (t : Wide) :
    gap.val (job u s r t) = 0 ↔
      (u.old.state 15).toNat+1 = u.stamp.expected.toNat := by
  change (flag (u.old.state 15 == -1) |||
      flag (stepID (u.old.state 15) != u.stamp.expected)) = 0 ↔ _
  rw [flag_or, flag_zero, Bool.or_eq_false_iff, ← tick_ok]
  simp only [beq_eq_false_iff_ne, bne_eq_false_iff_eq]

theorem clock_effect (u : Snapshot) (s : Scratch) (r : Regs) (t : Wide)
    (n j : Nat) (l : Limits) :
    Cmd.run (job u s r t) (clock l n) =
    expected u s (stage u r s (.clock j)) r n t (evalSlot l u r (.clock j)) := by
  have first : Cmd.run (job u s r t) (.guard (.load (.state 14)) (reject gap .sequence)) =
      if u.old.state 14 ≠ 0 ∧ (u.old.state 15).toNat + 1 ≠ u.stamp.expected.toNat
      then .done (mem u {s with fault := Cause.sequence.id}) 0
      else .live (job u s r t) := by
    rw [Cmd.guard, Cmd.run, if_pos (by rfl), reject_effect _ _ _ (by rfl)]
    simp only [gap_ok]
    change (if u.old.state 14 = 0 then _ else _) = _
    by_cases active : u.old.state 14 = 0
    · rw [if_pos active, if_neg (by simp [active])]; rfl
    by_cases good : (u.old.state 15).toNat+1 = u.stamp.expected.toNat
    · rw [if_neg active, if_pos good, if_neg (by simp [good])]
    · rw [if_neg active, if_neg good, if_pos ⟨active,good⟩]; rfl
  rw [clock, Cmd.series, Cmd.run, first, evalSlot]
  by_cases bad : u.old.state 14 ≠ 0 ∧ (u.old.state 15).toNat + 1 ≠ u.stamp.expected.toNat
  · rw [if_pos bad, if_pos bad]; rfl
  · simp only [if_neg bad]
    rw [Cmd.series, Cmd.run, reject_effect _ _ _ rfl]
    have offset : E.val (job u s r t) (.bin .gtU (.arg 4) (.lit l.jitter)) = 0 ↔
        ¬l.jitter.toNat < u.stamp.start.toNat := by
      change flag (l.jitter.ult u.stamp.start) = 0 ↔ _
      rw [ult_nat, flag_decide]
    by_cases h : l.jitter.toNat < u.stamp.start.toNat
    · rw [if_neg (mt offset.mp (not_not_intro h)), if_pos h]; rfl
    · rw [if_pos (offset.mpr h), if_neg h]; rfl

#print axioms tick_ok
#print axioms clock_effect
end Begin
end ClockwingLower
