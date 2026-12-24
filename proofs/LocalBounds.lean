/- The local timing test is exact for an explicit rectangle of allowed
   start delays and work durations. The upper endpoint can witness a
   violated price contract even if the corresponding hardware execution
   never occurs. All durations here are natural numbers in microseconds. -/
import HostProfile

namespace ClockwingFront.Host

/-- A periodic local task samples on wake. The arguments of a call or
    sporadic handler can already be as old as the delay since invocation. -/
def initialAge (i : Image) (delay : Nat) : Nat :=
  if i.header.activation = .periodic then 0 else delay

def withinLocal (h : Host) (i : Image) (delay age work : Nat) : Prop :=
  1280 ≤ h.memory ∧ delay + work ≤ i.header.deadline ∧ age + work ≤ i.header.fresh

/-- Every job inside the declared envelope must meet both time limits.
    The work allowance includes the whole handoff, even on a fault. -/
def coversLocal (h : Host) (i : Image) : Prop :=
  ∀ delay age work : Nat, delay ≤ h.jitter → age ≤ initialAge i delay →
    work ≤ cost h i → withinLocal h i delay age work

theorem extreme_local (h : Host) (i : Image) :
    coversLocal h i ↔ withinLocal h i h.jitter (initialAge i h.jitter) (cost h i) := by
  constructor
  · intro all
    exact all _ _ _ (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
  · rintro ⟨mem,time,fresh⟩ delay age work wait stamp charged
    have le : initialAge i delay ≤ initialAge i h.jitter := by
      unfold initialAge
      split <;> omega
    exact ⟨mem, Nat.le_trans (Nat.add_le_add wait charged) time,
      Nat.le_trans (Nat.add_le_add (Nat.le_trans stamp le) charged) fresh⟩

/-- These side conditions discharge the independent phase, clock and
    timer tests. Imported links have their own observation theorem. -/
structure LocalSetup (h : Host) (i : Image) : Prop where
  inputs : h.links = []
  timers : i.delays = []
  phase : h.phase < i.header.period
  wake : h.jitter ≤ i.header.jitter.getD h.jitter
  args : i.header.activation ≠ .periodic → h.phase = 0 ∧ h.skew = 0

/-- Equivalence with the very predicate used to admit the parsed image. -/
theorem exact_local (h : Host) (i : Image) (setup : LocalSetup h i) :
    passes h i = true ↔ coversLocal h i := by
  rw [extreme_local]
  simp only [passes, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨time,mem,_,_,fresh,events⟩, _⟩, _⟩
    refine ⟨mem, ?_, ?_⟩
    · unfold cost
      omega
    · by_cases kind : i.header.activation = .periodic
      · simpa only [initialAge, if_pos kind, Nat.zero_add] using fresh setup.inputs
      · simpa only [initialAge, if_neg kind] using (events kind).2.2.2
  · rintro ⟨mem,time,fresh⟩
    refine ⟨⟨⟨?_,mem,setup.phase,setup.wake,?_,?_⟩,?_⟩,?_⟩
    · unfold cost at time
      omega
    · intro _
      omega
    · intro kind
      obtain ⟨phase,skew⟩ := setup.args kind
      exact ⟨phase,skew,setup.inputs, by simpa only [initialAge, if_neg kind] using fresh⟩
    · simp [setup.inputs]
    · simp [setup.timers]

/-- A rejection in this class has an explicit failed resource test at
    the upper endpoint. Strict inequalities leave equality admissible. -/
theorem refused_local (h : Host) (i : Image) (setup : LocalSetup h i) :
    passes h i = false ↔
      h.memory < 1280 ∨ i.header.deadline < h.jitter + cost h i ∨
      i.header.fresh < initialAge i h.jitter + cost h i := by
  rw [← Bool.not_eq_true, exact_local h i setup, extreme_local]
  unfold withinLocal
  omega

#print axioms extreme_local
#print axioms exact_local
#print axioms refused_local
end ClockwingFront.Host
