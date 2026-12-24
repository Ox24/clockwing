/- The guarded arithmetic expansion implements checked mathematical
   arithmetic. A refusal returns through the fault store, never a trap. -/
import Clockwing.Begin
set_option autoImplicit false
namespace ClockwingLower
open ClockwingTrace ClockwingIR

theorem flag_zero (b : Bool) : flag b = 0 ↔ b = false := by cases b <;> decide

theorem flag_decide (p : Prop) [Decidable p] :
    flag (decide p) = 0 ↔ ¬p := by rw [flag_zero]; simp

theorem slt_int {n : Nat} (x y : BitVec n) :
    x.slt y = decide (x.toInt < y.toInt) := by
  apply Bool.eq_iff_iff.mpr
  simp [BitVec.slt_iff_toInt_lt]

theorem sle_int {n : Nat} (x y : BitVec n) :
    x.sle y = decide (x.toInt ≤ y.toInt) := by
  apply Bool.eq_iff_iff.mpr
  simp [BitVec.sle_iff_toInt_le]

theorem ult_nat {n : Nat} (x y : BitVec n) :
    x.ult y = decide (x.toNat < y.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp [BitVec.ult_iff_toNat_lt]

namespace Begin

theorem guard_zero (j : Nat) (op : Pair64) (e : Env) :
    Cmd.run e (checkZero j op) =
      if zeroDiv (e.bank.regs j) op then
        .done {e.mem with scratch.fault := Cause.arithmetic.id} 0
      else .live e := by
  cases op <;> try rfl
  rw [checkZero, reject_effect _ _ _ (by rfl)]
  simp only [zeroDiv,E.val,flag_zero]
  cases e.bank.regs j == 0 <;> rfl

theorem over_effect (e : Env) :
    Cmd.run e (reject (.bin .or (.test .ltS .tmp (.big min32))
      (.test .gtS .tmp (.big max32))) .arithmetic) =
    if overflow e.bank.tmp then .done {e.mem with scratch.fault := Cause.arithmetic.id} 0
    else .live e := by
  rw [reject_effect _ _ _ (by rfl)]
  simp only [E.val, Test64.run, Pair32.run, flag_or, flag_zero, overflow]
  cases e.bank.tmp.slt min32 || max32.slt e.bank.tmp <;> rfl

theorem temp_effect (e : Env) (op : Pair64) (i j : Nat)
    (divisor : zeroDiv (e.bank.regs j) op = false) :
    Cmd.run e (.temp (.wide op (.ext true (.reg i)) (.ext true (.reg j)))) =
      .live {e with bank.tmp := full op (e.bank.regs i) (e.bank.regs j)} := by
  have ok := wide_safe op (e.bank.regs i) (e.bank.regs j) divisor
  simp only [Cmd.run, E.safe, E.val, extend, if_true, ok, Bool.and_self, full]

theorem checked_equiv (x y : Word) (op : Pair64) :
    checkedMath x y op =
      if zeroDiv y op then .refuse .arithmetic
      else if overflow (full op x y) then .refuse .arithmetic
      else .accept ((full op x y).truncate 32) := by
  simp only [checkedMath]
  rw [← full_exact op x y]
  cases h : overflow (full op x y) with
  | true => rw [if_pos ((overflow_test _).mp h)]; rfl
  | false =>
    have no := mt (overflow_test (full op x y)).mpr (by simp [h])
    rw [if_neg no, narrowed _ h]
    rfl

theorem math_effect (u : Snapshot) (s : Scratch) (r : Regs) (t : Wide)
    (n i j : Nat) (op : Pair64) :
    Cmd.run (job u s r t) (math n op i j) =
    expected u s s r n (full op (r i) (r j)) (checkedMath (r i) (r j) op) := by
  rw [math, Cmd.series, Cmd.run, guard_zero, checked_equiv]
  cases div : zeroDiv (r j) op with
  | true =>
    have hit : zeroDiv ((job u s r t).bank.regs j) op = true := div
    rw [if_pos hit]; rfl
  | false =>
    have miss : zeroDiv ((job u s r t).bank.regs j) op = false := div
    rw [if_neg (Bool.not_eq_true _ |>.mpr miss)]
    simp only [Bool.false_eq_true, if_false]
    rw [Cmd.series, Cmd.run, temp_effect _ op i j miss]
    simp only
    rw [Cmd.series, Cmd.run, over_effect]
    simp only [job]
    cases ov : overflow (full op (r i) (r j)) <;> rfl

theorem select_flag (p : Prop) [Decidable p] (x y : Word) :
    select (flag (decide p)) x y = if p then x else y := by
  by_cases h : p
  · rw [select, if_neg (by rw [flag_decide]; exact not_not_intro h), if_pos h]
  · rw [select, if_pos ((flag_decide p).mpr h), if_neg h]

theorem arithmetic_effect (u : Snapshot) (s : Scratch) (r : Regs) (t : Wide)
    (n i j : Nat) (op : Binary) :
    ∃ tmp, Cmd.run (job u s r t) (arithmetic n i j op) =
      expected u s s r n tmp (binary (r i) (r j) op) := by
  cases op with
  | add => exact ⟨_,math_effect _ _ _ _ _ _ _ .add⟩
  | sub => exact ⟨_,math_effect _ _ _ _ _ _ _ .sub⟩
  | mul => exact ⟨_,math_effect _ _ _ _ _ _ _ .mul⟩
  | div => exact ⟨_,math_effect _ _ _ _ _ _ _ .divS⟩
  | eq | ne | and | or => exact ⟨t,rfl⟩
  | min | max | lt | le | gt | ge =>
    refine ⟨t,?_⟩
    simp only [arithmetic, Cmd.run, E.safe, Bool.and_self, if_true, E.val, job, Pair32.run,
      slt_int, sle_int, select_flag, binary, expected]
    rfl

theorem must_effect (u : Snapshot) (s : Scratch) (r : Regs) (t : Wide)
    (n i : Nat) (c : Cause) (unused : Fresh r n) :
    Cmd.run (job u s r t) (reject (.zero (.reg i)) c) =
      expected u s s r n t (must (r i) c) := by
  rw [reject_effect _ _ _ rfl]
  simp only [E.val, job, flag_zero, must]
  by_cases h : r i = 0
  · rw [if_pos h, h]; rfl
  · have nz : (r i == 0) = false := beq_eq_false_iff_ne.mpr h
    rw [if_pos nz, if_neg h, expected, bump_zero _ _ unused]
    rfl

theorem input_effect (u : Snapshot) (s : Scratch) (r : Regs) (t : Wide)
    (n k : Nat) (a b : Int) (bit : Bool) (bound : bounded a b = true)
    (ok : (Place.input k bit).valid = true) (l : Limits) :
    Cmd.run (job u s r t) (readInput n k a b bit) =
      expected u s s r n t (evalSlot l u r (.input k a b bit)) := by
  simp [bounded] at bound
  have a32 : (BitVec.ofInt 32 a).toInt = a :=
    BitVec.toInt_ofInt_eq_self (by decide) bound.1 (by omega)
  have b32 : (BitVec.ofInt 32 b).toInt = b :=
    BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
  simp only [readInput, Cmd.run, E.safe, ok, if_true]
  rw [reject_effect _ _ _ rfl]
  simp only [E.val, setReg, if_true, Pair32.run, flag_or, slt_int, a32, b32, flag_zero,
    evalSlot, job, Place.read, mem]
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, ← not_or]
  split
  · rfl
  · rename_i h
    rw [if_pos (Classical.byContradiction h)]
    rfl

#print axioms arithmetic_effect
#print axioms input_effect

end Begin
end ClockwingLower
