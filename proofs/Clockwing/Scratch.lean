/- The reference starts with a fresh draft. The guest may reuse every
   scratch byte from the previous transaction. Prove that all values needed
   at publication agree, even after a partially evaluated rejected job. -/
import Clockwing.Model
set_option autoImplicit false
namespace ClockwingLower
open ClockwingTrace ClockwingIR

inductive Point where
  | byte (i : Nat)
  | cell (i : Nat)

def Same (a b : Scratch) : Point → Prop
  | .byte i => toRaw a.staged i = toRaw b.staged i
  | .cell i => fetch a.next i = fetch b.next i

def touches (q : Point) (op : Instr) : Bool :=
  match q, op with
  | .byte i, .write k _ _ _ b _ => decide (k ≤ i ∧ i < k + width b)
  | .cell i, .next k _ _ _ => i == k
  | .cell i, .clock _ => i == 14 || i == 15
  | _, _ => false

def covered (code : List Instr) (q : Point) := code.any (touches q)

def assigned (code : List Instr) : Target → Bool
  | .cell i _ => covered code (.cell i)
  | .out k b _ => covered code (.byte k) && (b || (covered code (.byte (k+1)) &&
      covered code (.byte (k+2)) && covered code (.byte (k+3))))

theorem updated_byte (a b : Image) (k i : Nat) (bit : Bool) (x : Word)
    (h : (k ≤ i ∧ i < k+width bit) ∨ toRaw a i = toRaw b i) :
    toRaw (update a k bit x) i = toRaw (update b k bit x) i := by
  by_cases hi : i < 128
  · have f : ∀ img, toRaw (update img k bit x) i = patch (toRaw img) k bit x i := by
      intro img
      simp only [toRaw, dif_pos hi, update]
    rw [f, f]
    rcases h with within | old
    · cases bit <;> simp [width] at within
      · simp only [patch, Bool.false_eq_true, if_false]
        repeat' first | omega | split | rfl
      · rw [show i = k by omega, patch, if_pos rfl, patch, if_pos rfl]
    · simp only [patch, old]
  · simp [toRaw, hi]

theorem updated_cell (a b : Fin 16 → Word) (k i : Nat) (v : Word)
    (h : i = k ∨ fetch a i = fetch b i) :
    fetch (replace a k v) i = fetch (replace b k v) i := by
  by_cases hi : i < 16
  · simp [fetch, replace, hi] at *
    rcases h with e | e <;> simp [e]
  · simp [fetch, hi]

theorem same_stage (u : Snapshot) (r : Regs) (a b : Scratch) (op : Instr) (q : Point)
    (h : touches q op = true ∨ Same a b q) :
    Same (stage u r a op) (stage u r b op) q := by
  cases q <;> cases op <;> simp [touches, Same, stage] at h ⊢ <;> try exact h
  · exact updated_byte _ _ _ _ _ _ h
  · apply updated_cell
    rcases h with (x | x) | x
    · exact Or.inr (updated_cell _ _ _ _ _ (Or.inl x))
    · exact Or.inl x
    · exact Or.inr (updated_cell _ _ _ _ _ (Or.inr x))
  · exact updated_cell _ _ _ _ _ h

def TimingEq (a b : Scratch) := a.age = b.age ∧ a.start = b.start ∧ a.fault = b.fault

theorem timing_stage (u : Snapshot) (r : Regs) (a b : Scratch) (op : Instr)
    (h : TimingEq a b) : TimingEq (stage u r a op) (stage u r b op) := by
  cases op <;> exact h

def Correspond (code : List Instr) (a b x y : Scratch) : Prop :=
  TimingEq x y ∧
  (x.fault = 0 → ∀ q, covered code q = true ∨ Same a b q → Same x y q)

theorem independent (l : Limits) (u : Snapshot) (a b : Scratch) (r : Regs)
    (n : Nat) (code : List Instr) (h : TimingEq a b) :
    Correspond code a b (ClockwingLower.walk l u a r n code)
      (ClockwingLower.walk l u b r n code) := by
  induction code generalizing a b r n with
  | nil =>
    refine ⟨h, ?_⟩
    intro _ q prior
    simpa [covered] using prior
  | cons op os ih =>
    rw [ClockwingLower.walk, ClockwingLower.walk]
    cases e : evalSlot l u r op with
    | refuse c =>
      exact ⟨⟨h.1,h.2.1,rfl⟩,fun bad => False.elim (cause_nonzero c bad)⟩
    | accept v =>
      have t := ih _ _ (bump r n v) (n+1) (timing_stage u r a b op h)
      refine ⟨t.1, ?_⟩
      intro good q prior
      apply t.2 good q
      simp only [covered, List.any_cons, Bool.or_eq_true] at prior ⊢
      rcases prior with (first | later) | equal
      · exact Or.inr (same_stage _ _ _ _ _ _ (Or.inl first))
      · exact Or.inl later
      · exact Or.inr (same_stage _ _ _ _ _ _ (Or.inr equal))

theorem fresh_draft (p : Plan) (u : Snapshot) (s : Scratch) :
    Correspond p.code (init s u.stamp) (init blank u.stamp)
      (prepare p s u) (prepare p blank u) := by
  unfold prepare
  simp only
  split
  · exact ⟨⟨rfl,rfl,rfl⟩,fun h => False.elim (cause_nonzero .invalid h)⟩
  split
  · exact ⟨⟨rfl,rfl,rfl⟩,fun h => False.elim (cause_nonzero .sequence h)⟩
  exact independent _ _ _ _ _ _ _ ⟨rfl,rfl,rfl⟩

theorem same_candidate (code : List Instr) (a b : Scratch) (t : Target)
    (has : assigned code t = true)
    (agree : ∀ q, covered code q = true → Same a b q) :
    t.candidate a = t.candidate b := by
  cases t with
  | cell i _ => exact agree (.cell i) has
  | out k bit _ =>
    have eqbyte : ∀ i, covered code (.byte i) = true →
        toRaw a.staged i = toRaw b.staged i := fun i h => agree (.byte i) h
    cases bit <;> simp [assigned] at has
    · simp [Target.candidate, decode, eqbyte k has.1, eqbyte _ has.2.1.1,
        eqbyte _ has.2.1.2, eqbyte _ has.2.2]
    · simp [Target.candidate, decode, eqbyte k has]

theorem same_publication (code : List Instr) (a b x y : Scratch)
    (ts : List Target) (old : Core) (l : Limits) (elapsed : Word)
    (writes : ts.all (assigned code) = true)
    (cor : Correspond code a b x y) :
    verdict l x elapsed = verdict l y elapsed ∧
    commit x (verdict l x elapsed == 0) old ts =
    commit y (verdict l y elapsed == 0) old ts := by
  have status : verdict l x elapsed = verdict l y elapsed := by
    simp only [verdict, cor.1.1, cor.1.2.1, cor.1.2.2]
  refine ⟨status, ?_⟩
  rw [← status]
  have required : verdict l x elapsed = 0 → x.fault = 0 := by
    intro ok
    by_cases h : x.fault = 0
    · exact h
    · simp only [verdict, if_pos h] at ok
      exact ok
  induction ts generalizing old with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.all_cons, Bool.and_eq_true] at writes
    rw [commit, commit]
    cases hit : verdict l x elapsed == 0 with
    | false =>
      rw [hit] at ih
      simp only [Bool.false_eq_true, if_false]
      exact ih (t.place old t.fallback) writes.2
    | true =>
      have good := required (beq_iff_eq.mp hit)
      have eq := same_candidate code x y t writes.1
        (fun q h => cor.2 good q (Or.inl h))
      rw [eq]
      rw [hit] at ih
      exact ih (t.place old (t.candidate y)) writes.2

#print axioms fresh_draft
#print axioms same_publication

end ClockwingLower
