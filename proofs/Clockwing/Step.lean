/- The hypotheses at a slot come from the source contract. A guarded
   job meeting them returns a word denoting the mathematical result. -/
import Clockwing.IntegerOps
set_option autoImplicit false
namespace ClockwingLower
namespace Logic
open ClockwingIR ClockwingTrace

theorem word_bit {n : Nat} {b : Bits} {r : Regs} {rs : List Int}
    (h : Agrees n b r rs) (i : Nat) (earlier : i < n) (tag : b i = true) :
    Bit (r i).toInt := by
  rw [h.equal i earlier]
  exact h.bits i earlier tag

theorem trim_exact (x : Word) (b : Bool) (bit : b = true → Bit x.toInt) :
    trim x b = x := by
  cases b with
  | false => rfl
  | true => rcases canonical x (bit rfl) with rfl | rfl <;> decide

theorem guard_one (x : Word) (h : x.toInt = 1) (c : Cause) :
    must x c = .accept 0 := by
  rw [show x = 1 from BitVec.toInt_inj.mp h]
  rfl

theorem bin_ok (p : Plan) (u : Snapshot) (n i j : Nat) (op : Binary)
    (b : Bits) (r : Regs) (rs : List Int)
    (matchR : Agrees n b r rs)
    (ok : typedOp p n b (.binary op i j) = true)
    (promise : promises (readReg n rs)
      (value (image p u) (state u) (readReg n rs) (.binary op i j)) (.binary op i j)) :
    ∃ w, binary (r i) (r j) op = .accept w ∧
      w.toInt = value (image p u) (state u) (readReg n rs) (.binary op i j) := by
  simp only [typedOp,Bool.and_eq_true,decide_eq_true_eq] at ok
  have a := matchR.equal i ok.1.1
  have d := matchR.equal j ok.1.2
  rw [value, ← a, ← d] at promise ⊢
  apply binary_step
  · intro test
    have both : (b i && b j) = true := by
      rcases test with rfl | rfl <;> exact ok.2
    exact ⟨word_bit matchR i ok.1.1 (Bool.and_eq_true _ _ |>.mp both).1,
           word_bit matchR j ok.1.2 (Bool.and_eq_true _ _ |>.mp both).2⟩
  · rintro rfl
    rw [d]
    exact promise.1
  · cases op <;> first | exact promise | exact promise.2

theorem step (p : Plan) (u : Snapshot) (n : Nat) (op : Instr)
    (b : Bits) (r : Regs) (rs : List Int)
    (matchR : Agrees n b r rs)
    (health : Healthy p u)
    (ok : typedOp p n b op = true)
    (need : asks (image p u) (state u) (readReg n rs) op)
    (promise : promises (readReg n rs) (value (image p u) (state u) (readReg n rs) op) op) :
    ∃ w, evalSlot p.limit u r op = .accept w ∧
      w.toInt = value (image p u) (state u) (readReg n rs) op := by
  cases op with
  | input k low high bit =>
    simp [typedOp] at ok
    have widthOk : image p u k = (decode (toRaw u.input) k bit).toInt := by
      simp [image,show k ≠ 128 by omega,ok.2]
    rw [asks,widthOk] at need
    simp only [evalSlot, if_neg (show ¬((decode (toRaw u.input) k bit).toInt < low ∨
      high < (decode (toRaw u.input) k bit).toInt) by omega)]
    exact ⟨_,rfl,widthOk.symm⟩
  | clock j =>
    simp [typedOp] at ok
    have enforced := health.2.2 ok.1
    have label : ¬(u.old.state 14 ≠ 0 ∧ (u.old.state 15).toNat+1 ≠ u.stamp.expected.toNat) :=
      fun h => h.2 (enforced.2 h.1)
    have offset : u.stamp.start.toNat ≤ j := by
      simp [asks, image] at need
      omega
    simp only [evalSlot, if_neg label, if_neg (Nat.not_lt.mpr enforced.1)]
    refine ⟨_,rfl,?_⟩
    rw [BitVec.toInt_eq_toNat_of_lt (by omega),value]
    simp [image]
  | literal v =>
    simp [typedOp] at ok
    exact ⟨_,rfl,encode_fit v ok⟩
  | old => exact ⟨_,rfl,rfl⟩
  | binary op i j => exact bin_ok p u n i j op b r rs matchR ok promise
  | inv i =>
    simp [typedOp] at ok
    refine ⟨_,rfl,?_⟩
    rw [canonical_flag _ (word_bit matchR i ok.1 ok.2),matchR.equal i ok.1]
    rfl
  | select c i j =>
    simp [typedOp] at ok
    rw [evalSlot,value,← matchR.equal c ok.1.1, ← matchR.equal i ok.1.2.1,← matchR.equal j ok.1.2.2]
    refine ⟨_,rfl,?_⟩
    rcases canonical (r c) (word_bit matchR c ok.1.1 ok.2) with e | e <;> rw [e] <;> rfl
  | next _ i _ _ =>
    simp [typedOp] at ok
    exact ⟨_,rfl,matchR.equal i ok⟩
  | write _ i _ _ bit _ =>
    simp only [typedOp, Bool.and_eq_true, decide_eq_true_eq] at ok
    have one : bit = true → Bit (r i).toInt := by
      intro h
      rw [h] at ok
      exact word_bit matchR i ok.1 ok.2
    refine ⟨_,rfl,?_⟩
    rw [trim_exact _ _ one,matchR.equal i ok.1]
    rfl
  | require i =>
    simp [typedOp] at ok
    have h : (r i).toInt = 1 := (matchR.equal i ok.1).trans need
    exact ⟨0,guard_one _ h _,rfl⟩
  | check i | ensure i =>
    simp [typedOp] at ok
    have h : (r i).toInt = 1 := (matchR.equal i ok).trans promise
    exact ⟨0,guard_one _ h _,rfl⟩

theorem write_ok (p : Plan) (u : Snapshot) (s : Scratch) (n : Nat) (op : Instr)
    (b : Bits) (r : Regs) (rs : List Int)
    (matchR : Agrees n b r rs) (ok : typedOp p n b op = true) :
    stage u r s op = write s u (value (image p u) (state u) (readReg n rs) op) op := by
  cases op <;> try rfl
  case next k i a h =>
    simp [typedOp] at ok
    rw [value, ← matchR.equal i ok, write, BitVec.ofInt_toInt]
    rfl
  case write k i a h bit v =>
    simp [typedOp] at ok
    rw [value, ← matchR.equal i ok.1, write, BitVec.ofInt_toInt]
    rfl

#print axioms step
end Logic
end ClockwingLower
