/- The converse to the arithmetic simulation. On any nonrejecting
   evaluation, every machine use agrees with the mathematical use even
   before we appeal to the source contract. This rules out acceptance
   outside the stated domain of a proof. -/
import Clockwing.Source
set_option autoImplicit false
namespace ClockwingLower
namespace Logic
open ClockwingIR ClockwingTrace

theorem math_value (x y w : Word) (op : Pair64) (h : checkedMath x y op = .accept w) :
    w.toInt = exactMath x.toInt y.toInt op := by
  simp only [checkedMath] at h
  split at h
  · contradiction
  split at h
  · contradiction
  cases h
  apply encode_fit
  unfold fits
  omega

theorem binary_value (x y w : Word) (op : Binary)
    (flags : (op = .and ∨ op = .or) → Bit x.toInt ∧ Bit y.toInt)
    (h : binary x y op = .accept w) : w.toInt = calculate op x.toInt y.toInt := by
  cases op with
  | add => exact math_value x y w .add h
  | sub => exact math_value x y w .sub h
  | mul => exact math_value x y w .mul h
  | div => exact (math_value x y w .divS h).trans (division _ _)
  | min | max =>
    simp [binary] at h
    subst w
    rw [calculate]
    split <;> omega
  | and =>
    obtain ⟨a,b⟩ := flags (Or.inl rfl)
    simp only [binary,Decision.accept.injEq] at h
    rw [← h]
    exact booleanAnd x y a b
  | or =>
    obtain ⟨a,b⟩ := flags (Or.inr rfl)
    simp only [binary,Decision.accept.injEq] at h
    rw [← h]
    exact booleanOr x y a b
  | eq | ne | lt | gt | le | ge =>
    obtain ⟨v,got,eq⟩ := binary_step x y _ flags (by intro bad; contradiction)
      (by unfold fits; rw [calculate]; split <;> decide)
    rw [h] at got
    cases got
    exact eq

def OldOk (u : Snapshot) : Instr → Prop
  | .old k a b _ => a ≤ state u k ∧ state u k ≤ b
  | _ => True

def ClockOk (p : Plan) (u : Snapshot) :=
  u.stamp.start.toNat ≤ p.limit.jitter.toNat ∧
  (u.old.state 14 ≠ 0 → (u.old.state 15).toNat + 1 = u.stamp.expected.toNat)

def isClock : Instr → Bool
  | .clock _ => true
  | _ => false

theorem invert (p : Plan) (u : Snapshot) (n : Nat) (op : Instr)
    (b : Bits) (r : Regs) (rs : List Int) (w : Word)
    (matchR : Agrees n b r rs)
    (ok : typedOp p n b op = true)
    (bound : validOp p.limit op = true)
    (old : OldOk u op)
    (accepted : evalSlot p.limit u r op = .accept w) :
    asks (image p u) (state u) (readReg n rs) op ∧
    w.toInt = value (image p u) (state u) (readReg n rs) op ∧
    (isClock op = true → ClockOk p u) := by
  cases op with
  | input k low high bit =>
    simp [typedOp] at ok
    have widthOk : image p u k = (decode (toRaw u.input) k bit).toInt := by
      simp [image,show k ≠ 128 by omega,ok.2]
    simp only [evalSlot] at accepted
    split at accepted
    · contradiction
    cases accepted
    simp only [asks,widthOk,isClock, value, Bool.false_eq_true, false_implies, and_true]
    omega
  | clock j =>
    simp [typedOp] at ok
    simp [validOp] at bound
    simp only [evalSlot] at accepted
    split at accepted
    · contradiction
    split at accepted
    · contradiction
    cases accepted
    simp only [asks, image, if_true, value, isClock, ClockOk, true_implies]
    rw [BitVec.toInt_eq_toNat_of_lt (by omega)]
    refine ⟨by omega,by omega,by omega,?_⟩
    intro active
    rename_i nogap _
    exact Classical.byContradiction fun gap => nogap ⟨active, gap⟩
  | old =>
    cases accepted
    exact ⟨old,rfl,by intro bad; contradiction⟩
  | literal v =>
    cases accepted
    simp [typedOp] at ok
    exact ⟨True.intro,encode_fit _ ok,by intro bad; contradiction⟩
  | binary op i j =>
    simp only [typedOp, Bool.and_eq_true, decide_eq_true_eq] at ok
    refine ⟨True.intro,?_,by intro bad; contradiction⟩
    rw [value, ← matchR.equal i ok.1.1, ← matchR.equal j ok.1.2]
    apply binary_value _ _ _ _ _ accepted
    intro test
    have both : (b i && b j) = true := by
      rcases test with rfl | rfl <;> exact ok.2
    exact ⟨word_bit matchR i ok.1.1 (Bool.and_eq_true _ _ |>.mp both).1,
           word_bit matchR j ok.1.2 (Bool.and_eq_true _ _ |>.mp both).2⟩
  | inv i =>
    cases accepted
    simp [typedOp] at ok
    refine ⟨True.intro,?_,by intro bad; contradiction⟩
    rw [canonical_flag _ (word_bit matchR i ok.1 ok.2),matchR.equal i ok.1]
    rfl
  | select c i j =>
    cases accepted
    simp [typedOp] at ok
    refine ⟨True.intro,?_,by intro bad; contradiction⟩
    rw [value,← matchR.equal c ok.1.1, ← matchR.equal i ok.1.2.1,← matchR.equal j ok.1.2.2]
    rcases canonical (r c) (word_bit matchR c ok.1.1 ok.2) with e | e <;> rw [e] <;> rfl
  | next _ i _ _ =>
    cases accepted
    simp [typedOp] at ok
    exact ⟨True.intro,matchR.equal i ok,by intro bad; contradiction⟩
  | write _ i _ _ bit _ =>
    cases accepted
    simp only [typedOp, Bool.and_eq_true,decide_eq_true_eq] at ok
    have one : bit = true → Bit (r i).toInt := by
      intro h
      rw [h] at ok
      exact word_bit matchR i ok.1 ok.2
    refine ⟨True.intro,?_,by intro bad; contradiction⟩
    rw [trim_exact _ _ one,matchR.equal i ok.1]
    rfl
  | require i =>
    simp [typedOp] at ok
    simp only [evalSlot,must] at accepted
    split at accepted
    · contradiction
    cases accepted
    refine ⟨?_,rfl,by intro bad; contradiction⟩
    rw [asks,← matchR.equal i ok.1]
    rcases canonical (r i) (word_bit matchR i ok.1 ok.2) with e | e
    · contradiction
    · rw [e]; rfl
  | ensure i | check i =>
    simp only [evalSlot,must] at accepted
    split at accepted <;> try contradiction
    cases accepted
    exact ⟨True.intro,rfl,by intro bad; contradiction⟩

theorem accepted_path (p : Plan) (u : Snapshot) (s : Scratch) (b : Bits) (r : Regs)
    (n : Nat) (rs : List Int) (code : List Instr)
    (align : Agrees n b r rs) (machine : typed p n b code = true)
    (valid : code.all (validOp p.limit) = true)
    (old : ∀ op ∈ code, OldOk u op)
    (clean : (ClockwingLower.walk p.limit u s r n code).fault = 0) :
    domain (image p u) (state u) n rs code ∧ (code.any isClock = true → ClockOk p u) := by
  induction code generalizing s b r n rs with
  | nil => exact ⟨True.intro,by intro bad; contradiction⟩
  | cons op os ih =>
    simp only [typed, Bool.and_eq_true, List.all_cons] at machine valid
    rw [ClockwingLower.walk] at clean
    cases h : evalSlot p.limit u r op with
    | refuse c =>
      rw [h] at clean
      exact False.elim (cause_nonzero c clean)
    | accept v =>
      rw [h] at clean
      obtain ⟨pre,meaning,clock⟩ := invert p u n op b r rs v align machine.1 valid.1
        (old op List.mem_cons_self) h
      have link := extend_agreement n b r rs p (image p u) (state u) op v align machine.1 pre meaning
      obtain ⟨rest,timer⟩ := ih _ _ _ _ _ link machine.2 valid.2
        (fun i hi => old i (List.mem_cons_of_mem _ hi)) clean
      refine ⟨⟨pre,rest⟩,?_⟩
      simp only [List.any_cons, Bool.or_eq_true]
      exact fun yes => yes.elim clock timer

theorem converse (p : Plan) (u : Snapshot) (s : Scratch) (ok : Checked p) (typedCode : Typed p)
    (clock : p.limit.clocked = true → p.code.any isClock = true)
    (old : ∀ op ∈ p.code, OldOk u op) (clean : (prepare p s u).fault = 0) :
    Healthy p u ∧ Domain p u := by
  simp only [prepare] at clean
  split at clean
  · exact False.elim (cause_nonzero .invalid clean)
  split at clean
  · exact False.elim (cause_nonzero .sequence clean)
  have base : Agrees 0 (fun _ => false) clear [] :=
    ⟨fun _ bad => False.elim (Nat.not_lt_zero _ bad), fun _ bad => False.elim (Nat.not_lt_zero _ bad)⟩
  obtain ⟨inside,continuity⟩ := accepted_path p u (init s u.stamp) _ _ _ _ p.code base typedCode
    ok.ops old clean
  rename_i valid same
  exact ⟨⟨Classical.byContradiction valid,Classical.byContradiction same,fun active => continuity (clock active)⟩,inside⟩

#print axioms converse

#print axioms invert
end Logic
end ClockwingLower
