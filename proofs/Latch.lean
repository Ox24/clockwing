/- A single-slot periodic output register, synchronized with a separate
   controller. Times are integer microseconds unless explicitly scaled.
   No EtherCAT device properties are assumed by this theory. -/
import Std

namespace ClockwingLatch

structure Plan where
  period : Int
  phase : Int
  response : Int
  early : Int
  late : Int
  setup : Int
  hold : Int
  due : Int
  oldest : Int
  fresh : Int
  deriving Repr

def Sound (p : Plan) : Prop :=
  0 < p.period ∧ 0 ≤ p.response ∧ 0 ≤ p.early ∧ p.early ≤ p.late ∧
  0 ≤ p.setup ∧ 0 ≤ p.hold

/-- All arrivals must clear the previous hold interval strictly. Equality
    at the current setup limit is allowed. The previous and current events
    can vary independently. Times are relative to one nominal cycle. -/
def Protects (p : Plan) (t u : Int) : Prop :=
  ∀ handoff delay previous latch sample : Int,
    p.phase ≤ handoff → handoff ≤ p.phase + p.response →
    p.early ≤ delay → delay ≤ p.late →
    t - p.period - u ≤ previous → previous ≤ t - p.period + u →
    t - u ≤ latch → latch ≤ t + u → p.oldest ≤ sample →
    previous + p.hold < handoff + delay ∧ handoff + delay + p.setup ≤ latch ∧
    latch ≤ p.phase + p.due ∧ latch - sample ≤ p.fresh

def first (p : Plan) := p.phase + p.response + p.late + p.setup
def last (p : Plan) := min (p.phase + p.period + p.early - p.hold - 1)
    (min (p.phase + p.due) (p.oldest + p.fresh))

/-- The box of possible times has two sufficient corner witnesses. -/
theorem exact (p : Plan) (t u : Int) (hp : Sound p) (hu : 0 ≤ u) :
    Protects p t u ↔ first p + u ≤ t ∧ t + u ≤ last p := by
  unfold Sound at hp
  unfold first last
  constructor
  · intro h
    have a := h (p.phase + p.response) p.late (t - p.period - u) (t - u) p.oldest
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    have b := h p.phase p.early (t - p.period + u) (t + u) p.oldest
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    omega
  · intro h _ _ _ _ _ _ _ _ _ _ _ _ _ _
    omega

def tolerance (p : Plan) := (last p - first p) / 2
def center (p : Plan) := first p + tolerance p

theorem feasible (p : Plan) (u : Int) (hp : Sound p) (hu : 0 ≤ u) :
    (∃ t, Protects p t u) ↔ u ≤ tolerance p := by
  unfold tolerance
  constructor
  · rintro ⟨t, h⟩
    have := (exact p t u hp hu).mp h
    omega
  · intro h
    refine ⟨center p, (exact p _ _ hp hu).mpr ?_⟩
    unfold center tolerance
    omega

/-- Maximum controller response when the latch phase can move. -/
def ceiling (p : Plan) (u : Int) :=
  last p - p.phase - p.late - p.setup - 2*u

theorem inverse (p : Plan) (r u : Int) (hp : Sound p) (hr : 0 ≤ r) (hu : 0 ≤ u) :
    (∃ t, Protects {p with response := r} t u) ↔ r ≤ ceiling p u := by
  rw [feasible _ _ (by unfold Sound at *; dsimp; omega) hu]
  unfold ceiling tolerance first last
  dsimp
  omega

#print axioms exact
#print axioms feasible
#print axioms inverse

/- Check the association on true nanosecond instants. At most one delivery
   per index and no other writers to this single-slot register. A delivered
   frame may carry a fallback image. Lost frames have no constraints. -/
structure Stream where
  epoch : Int
  sample : Nat → Int
  transfer : Nat → Int
  arrival : Nat → Int
  latch : Nat → Int
  delivered : Nat → Prop

def base (p : Plan) (s : Stream) (n : Nat) := s.epoch + (n : Int) * (p.period * 1000)

def Transfer (p : Plan) (s : Stream) (n : Nat) : Prop :=
    base p s n + p.oldest * 1000 ≤ s.sample n ∧
    s.sample n ≤ s.transfer n ∧
    base p s n + p.phase * 1000 ≤ s.transfer n ∧
    s.transfer n ≤ base p s n + (p.phase + p.response) * 1000 ∧
    s.transfer n + p.early * 1000 ≤ s.arrival n ∧
    s.arrival n ≤ s.transfer n + p.late * 1000

def Valid (p : Plan) (s : Stream) (t u : Int) : Prop :=
  ∀ n : Nat, (s.delivered n → Transfer p s n) ∧
    base p s n + (t - u) * 1000 ≤ s.latch n ∧
    s.latch n ≤ base p s n + (t + u) * 1000

private theorem mono (p : Plan) (s : Stream) (hp : Sound p) (j n : Nat) (hj : j ≤ n) :
    base p s j ≤ base p s n := by
  unfold base
  have := Int.mul_le_mul_of_nonneg_right (a := (j:Int)) (b := (n:Int)) (c := p.period * 1000)
    (by omega) (by have := hp.1; omega)
  omega

/-- At each event exactly the intended prefix is ready. All later
    commands arrive strictly after the hold interval for that event. -/
theorem ready_iff (p : Plan) (s : Stream) (t u : Int) (hp : Sound p) (hu : 0 ≤ u)
    (ok : Protects p t u) (valid : Valid p s t u) (j n : Nat) (sent : s.delivered j) :
    (s.arrival j + p.setup * 1000 ≤ s.latch n ↔ j ≤ n) ∧
    (n < j → s.latch n + p.hold * 1000 < s.arrival j) := by
  have bounds := (exact p t u hp hu).mp ok
  have params := hp
  unfold Sound at params
  unfold first last at bounds
  have a := (valid j).1 sent
  unfold Transfer at a
  have b := (valid n).2
  by_cases hj : j ≤ n
  · have := mono p s hp j n hj
    omega
  · have later := mono p s hp (n+1) j (by omega)
    have shift : base p s (n+1) = base p s n + p.period * 1000 := by
      unfold base
      rw [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]
      omega
    omega

/-- Earlier arrivals cannot overwrite a more recent command. -/
theorem ordered (p : Plan) (s : Stream) (t u : Int) (hp : Sound p) (hu : 0 ≤ u)
    (ok : Protects p t u) (valid : Valid p s t u) (j n : Nat) (sj : s.delivered j) (sn : s.delivered n)
    (h : j < n) :
    s.arrival j < s.arrival n := by
  have a := (ready_iff p s t u hp hu ok valid j j sj).1.mpr (Nat.le_refl _)
  have b := (ready_iff p s t u hp hu ok valid n j sn).2 h
  unfold Sound at hp
  omega

theorem service (p : Plan) (s : Stream) (t u : Int) (hp : Sound p) (hu : 0 ≤ u)
    (ok : Protects p t u) (valid : Valid p s t u) (n : Nat) (sn : s.delivered n) :
    s.latch n - (base p s n + p.phase * 1000) ≤ p.due * 1000 ∧
    0 ≤ s.latch n - s.sample n ∧ s.latch n - s.sample n ≤ p.fresh * 1000 := by
  have bounds := (exact p t u hp hu).mp ok
  have a := (ready_iff p s t u hp hu ok valid n n sn).1.mpr (Nat.le_refl _)
  have b := (valid n).1 sn
  have l := (valid n).2
  unfold Transfer at b
  unfold Sound at hp
  unfold last at bounds
  omega

#print axioms ready_iff
#print axioms ordered
#print axioms service

/-- A register retains the delivered frame with the most recent arrival
    among writes that met setup. If there is no such frame, its initial
    value is outside this predicate. -/
def Selected (p : Plan) (s : Stream) (j n : Nat) : Prop :=
  s.delivered j ∧ s.arrival j + p.setup * 1000 ≤ s.latch n ∧
  ∀ k, s.delivered k → s.arrival k + p.setup * 1000 ≤ s.latch n → s.arrival k ≤ s.arrival j

def Latest (s : Stream) (j n : Nat) : Prop :=
  s.delivered j ∧ j ≤ n ∧ ∀ k, s.delivered k → k ≤ n → k ≤ j

theorem association (p : Plan) (s : Stream) (t u : Int) (hp : Sound p) (hu : 0 ≤ u)
    (ok : Protects p t u) (valid : Valid p s t u) (j n : Nat) :
    Selected p s j n ↔ Latest s j n := by
  constructor
  · rintro ⟨sj, ready, lastArr⟩
    refine ⟨sj, (ready_iff p s t u hp hu ok valid j n sj).1.mp ready, ?_⟩
    intro k sk hk
    have le := lastArr k sk ((ready_iff p s t u hp hu ok valid k n sk).1.mpr hk)
    by_cases earlier : k ≤ j
    · exact earlier
    have := ordered p s t u hp hu ok valid j k sj sk (by omega)
    omega
  · rintro ⟨sj, hj, maxi⟩
    refine ⟨sj, (ready_iff p s t u hp hu ok valid j n sj).1.mpr hj, ?_⟩
    intro k sk setup
    have := maxi k sk ((ready_iff p s t u hp hu ok valid k n sk).1.mp setup)
    by_cases h : k = j
    · exact h ▸ Int.le_refl _
    · have := ordered p s t u hp hu ok valid k j sk sj (by omega)
      omega

/-- Missing writes yield no new freshness promise. Bound the age from
    the generation actually in the register. -/
theorem retained (p : Plan) (s : Stream) (t u : Int) (hp : Sound p) (hu : 0 ≤ u)
    (ok : Protects p t u) (valid : Valid p s t u) (j n : Nat) (sel : Selected p s j n) :
    s.latch n - s.sample j ≤ (p.fresh + ((n : Int) - (j : Int)) * p.period) * 1000 := by
  have bounds := (exact p t u hp hu).mp ok
  have a := (valid j).1 sel.1
  have b := (valid n).2
  unfold Transfer base at a
  unfold base at b
  unfold last at bounds
  rw [Int.add_mul, Int.mul_assoc, Int.sub_mul]
  omega

#print axioms association
#print axioms retained

end ClockwingLatch
