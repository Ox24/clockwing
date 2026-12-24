/- The distinction between an integer microsecond clock and a connector
   with nanosecond observations. This model checks one compiled delay. -/
import Std

namespace ClockwingReading

def up (x : Nat) := (x+999)/1000

theorem enclosure (x : Nat) : x ≤ up x * 1000 ∧ up x * 1000 ≤ x + 999 := by
  unfold up
  omega

theorem epoch (base x : Nat) : up (1000*base+x) = base + up x := by
  unfold up
  omega

/-- A rounded decision can be early by at most 999 ns. It cannot
    postpone a threshold that was actually reached. -/
theorem resolution (first now delay : Nat) :
    (first + 1000*delay ≤ now → up first + delay ≤ up now) ∧
    (up first + delay ≤ up now → first + 1000*delay ≤ now + 999) := by
  unfold up
  omega

theorem sharp : up 1000 + 2000 ≤ up 2000001 ∧
    1000 + 2000*1000 = 2000001 + 999 := by decide

/-- Even a correct integer response budget allows 999 ns of extra time
    when measured from the first observation on the finer time base. -/
theorem slack (first now transfer work budget : Nat)
    (tick : up now + work ≤ up first + budget)
    (cost : transfer ≤ now + 1000 * work) :
    transfer ≤ first + 1000 * budget + 999 := by
  unfold up at tick
  omega

theorem response_sharp : up 3010000 + 106 ≤ up 1 + 3115 ∧
    3010000 + 106000 = 1 + 3115000 + 999 := by decide

/-- Both sides of the actual gate are bounded separately. -/
theorem handoff (release read gate sent jitter work tail : Nat)
    (a : release ≤ read) (b : read ≤ gate)
    (j : up (read-release) ≤ jitter) (w : up (gate-read) ≤ work)
    (g : gate ≤ sent) (t : sent ≤ gate + 1000 * tail) :
    release ≤ sent ∧ sent ≤ release + 1000 * (jitter + work + tail) := by
  have := enclosure (read - release)
  have := enclosure (gate - read)
  omega

structure Sample where
  read : Nat
  due : Bool
  /-- Inclusive end of the reserved commit interval. -/
  close : Nat
  actual : Nat

def Limit (first close : Nat) : Option Nat → Prop
  | none => True
  | some budget => close ≤ first + 1000 * budget

/-- One high run, split on a low observation, any reset or a failure.
    Only committed observations with a timely receipt are included. -/
def Allowed (d : Nat) (budget : Option Nat) (first : Nat) (mature : Bool) :
    List Sample → Prop
  | [] => True
  | s::rest =>
    (s.due = true ↔ first + 1000*d ≤ s.read) ∧
    (s.due = true → mature = false → Limit first s.close budget) ∧
    s.read ≤ s.actual ∧ s.actual ≤ s.close ∧
    Allowed d budget first (mature || s.due) rest

/-- Boolean implementation of the monitor for a run of high readings.
    The input decision is an arbitrary bit, including one from a faulty
    task. Check the scheduled tail and the separate handoff receipt. -/
def check (d : Nat) (budget : Option Nat) (first : Nat) (mature : Bool) :
    List Sample → Bool
  | [] => true
  | x::rest =>
    let actual := decide (x.read - first ≥ d*1000)
    let permits := match budget with
      | none => true
      | some b => mature || !actual || decide (x.close ≤ first + b * 1000)
    x.due == actual && permits && decide (x.read ≤ x.actual) &&
      decide (x.actual ≤ x.close) && check d budget first (mature || actual) rest

theorem checked (d first : Nat) (budget : Option Nat) (mature : Bool) (xs : List Sample)
    (positive : 0 < d) (pass : check d budget first mature xs = true) :
    Allowed d budget first mature xs := by
  induction xs generalizing mature with
  | nil => exact True.intro
  | cons x xs ih =>
    simp only [check] at pass
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at pass
    obtain ⟨⟨⟨⟨same, permits⟩, lo⟩, hi⟩, rest⟩ := pass
    rw [Allowed]
    refine ⟨?_, ?_, lo, hi, ?_⟩
    · rw [same, decide_eq_true_eq]
      omega
    · intro yes fresh
      cases budget with
      | none => trivial
      | some b =>
        rw [← same, yes, fresh] at permits
        simp at permits
        simp only [Limit]
        omega
    · rw [same]
      exact ih _ rest

theorem decisions (d first : Nat) (budget : Option Nat) (mature : Bool)
    (xs : List Sample) (ok : Allowed d budget first mature xs) :
    ∀ x ∈ xs, (x.due = true ↔ first + 1000*d ≤ x.read) := by
  induction xs generalizing mature with
  | nil => simp
  | cons a xs ih =>
    rw [Allowed] at ok
    intro x h
    rcases List.mem_cons.mp h with e|mem
    · exact e.symm ▸ ok.1
    · exact ih _ ok.2.2.2.2 x mem

/-- The first qualifying handoff in any such run meets the nanosecond
    budget, even if a rounded threshold alone would allow an overrun. -/
theorem first_handoff (d budget first : Nat) (before after : List Sample) (hit : Sample)
    (ok : Allowed d (some budget) first false (before ++ hit::after))
    (miss : ∀ s ∈ before, s.read < first + 1000*d)
    (qualified : first + 1000*d ≤ hit.read) :
    hit.due = true ∧ first + 1000*d ≤ hit.actual ∧ hit.actual ≤ first + 1000*budget := by
  induction before with
  | nil =>
    simp only [List.nil_append, Allowed] at ok
    have due := ok.1.mpr qualified
    have bound := ok.2.1 due trivial
    simp only [Limit] at bound
    exact ⟨due, by omega⟩
  | cons x xs ih =>
    simp only [List.cons_append, Allowed] at ok
    have early := miss x (by simp)
    have no : x.due = false := by
      cases h : x.due
      · rfl
      · have := ok.1.mp h
        omega
    rw [no] at ok
    exact ih ok.2.2.2.2 (fun s hs => miss s (List.mem_cons_of_mem _ hs))

#print axioms enclosure
#print axioms epoch
#print axioms resolution
#print axioms sharp
#print axioms slack
#print axioms response_sharp
#print axioms handoff
theorem guarded_run (d budget first : Nat) (before after : List Sample) (hit : Sample)
    (pos : 0 < d)
    (pass : check d (some budget) first false (before ++ hit::after) = true)
    (miss : ∀ s ∈ before, s.read < first + 1000*d)
    (qualified : first + 1000*d ≤ hit.read) :
    hit.due = true ∧ first + 1000*d ≤ hit.actual ∧ hit.actual ≤ first + 1000*budget :=
  first_handoff d budget first before after hit (checked d first _ false _ pos pass) miss qualified

#print axioms checked
#print axioms guarded_run
#print axioms decisions
#print axioms first_handoff
end ClockwingReading
