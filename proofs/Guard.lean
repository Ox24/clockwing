/- A clocked output guard, from the first edge after a valid release through
   the publication edge inclusive. A send here already passed the session,
   job, status, range and padding checks. Fault includes bad offers, a health
   trip and any rearm attempt in this interval. No processor progress is assumed. -/
import Std
set_option autoImplicit false
namespace ClockwingGuard

variable {α : Type}

inductive Event (α : Type) where
  | quiet
  | fault
  | send (value : α)

inductive Stage (α : Type) where
  | empty
  | saved (value : α)
  | stopped

def advance (cut tick : Nat) (s : Stage α) : Event α → Stage α
  | .quiet => s
  | .fault => .stopped
  | .send v =>
    match s with
    | .empty => if tick ≤ cut then .saved v else .stopped
    | _ => .stopped

def run (cut tick : Nat) (s : Stage α) : List (Event α) → Stage α
  | [] => s
  | e :: es => run cut (tick+1) (advance cut tick s e) es

def silent (n : Nat) : List (Event α) := List.replicate n .quiet

theorem stopped (cut t : Nat) (es : List (Event α)) :
    run cut t .stopped es = .stopped := by
  induction es generalizing t with
  | nil => rfl
  | cons e es ih => cases e <;> simp only [run, advance, ih]

theorem silent_run (n t cut : Nat) (s : Stage α) :
    run cut t s (silent n) = s := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    change run cut t s (Event.quiet :: silent n) = s
    exact ih (t+1)

theorem saved (cut t : Nat) (a b : α) (es : List (Event α)) :
    run cut t (.saved a) es = .saved b ↔ a=b ∧ es = silent es.length := by
  induction es generalizing t with
  | nil => simp [run, silent]
  | cons e es ih =>
    cases e <;> simp [run, advance, stopped, ih, silent, List.replicate_succ]

/-- A scheduled publication is possible precisely for one timely send
    surrounded by silence. The saved value equals that particular offer. -/
theorem one_send (cut t : Nat) (v : α) (es : List (Event α)) :
    run cut t .empty es = .saved v ↔
      ∃ i j : Nat, t+i ≤ cut ∧ es = silent i ++ .send v :: silent j := by
  induction es generalizing t with
  | nil =>
    constructor
    · simp [run]
    · rintro ⟨i,j,_,bad⟩
      have := congrArg List.length bad
      simp [silent] at this
      omega
  | cons e es ih =>
    constructor
    · cases e with
      | fault => simp [run, advance, stopped]
      | quiet =>
        intro h
        obtain ⟨i,j,ht,rfl⟩ := (ih (t+1)).mp h
        exact ⟨i+1,j,by omega,rfl⟩
      | send x =>
        intro h
        simp only [run, advance] at h
        split at h
        · rename_i ok
          obtain ⟨rfl,sil⟩ := (saved _ _ _ _ _).mp h
          exact ⟨0,es.length, ok, by simpa [silent] using sil⟩
        · rw [stopped] at h
          contradiction
    · rintro ⟨i,j,ht,equal⟩
      cases i with
      | zero =>
        change e :: es = Event.send v :: silent j at equal
        cases equal
        simp only [run, advance, if_pos (show t ≤ cut by omega), silent_run]
      | succ i =>
        change e :: es = Event.quiet :: (silent i ++ Event.send v :: silent j) at equal
        cases equal
        exact (ih (t+1)).mpr ⟨i,j,by omega,rfl⟩

/-- None is a fallback decision, even if a normal payload can have
    the same bytes as that fallback. -/
def decideAt (cut : Nat) (es : List (Event α)) : Option α :=
  match run cut 1 .empty es with
  | .saved v => some v
  | _ => none

theorem publish (cut : Nat) (es : List (Event α)) (v : α) :
    decideAt cut es = some v ↔
      ∃ i j : Nat, 1+i ≤ cut ∧ es = silent i ++ .send v :: silent j := by
  rw [←one_send]
  unfold decideAt
  cases run cut 1 .empty es <;> simp

theorem stalled (cut n : Nat) :
    decideAt (α:=α) cut (silent n) = none := by
  unfold decideAt
  rw [silent_run]

theorem fault_falls_back (cut : Nat) (es : List (Event α)) (h : Event.fault ∈ es) :
    decideAt cut es = none := by
  cases verdict : decideAt cut es with
  | none => rfl
  | some v =>
    obtain ⟨i,j,_,rfl⟩ := (publish _ _ _).mp verdict
    simp [silent,List.mem_replicate] at h

def clockNext (period tick : Nat) : Nat :=
  if tick = period-1 then 0 else tick+1

def elapsed (period first : Nat) : Nat → Nat
  | 0 => first
  | n+1 => clockNext period (elapsed period first n)

/-- A continuously ticking counter resets its offset at the given phase. -/
theorem clock (p b n : Nat) (hb : b < p) :
    elapsed p b n = (b+n)%p := by
  induction n with
  | zero => exact (Nat.mod_eq_of_lt hb).symm
  | succ n ih =>
    rw [elapsed,ih,← Nat.add_assoc]
    have lt := Nat.mod_lt (b+n) (show 0 < p by omega)
    rw [Nat.add_mod (b+n) 1 p]
    by_cases small : p=1
    · subst p
      simp [clockNext, Nat.mod_one]
    rw [Nat.mod_eq_of_lt (show 1<p by omega)]
    unfold clockNext
    split
    · have h : (b+n)%p + 1 = p := by omega
      rw [h,Nat.mod_self]
    · exact (Nat.mod_eq_of_lt (by omega)).symm

theorem offset (p phase first job t : Nat) (hp : 0 < p) (phaseOk : phase < p)
    (initial : first = (p-phase)%p) (ht : t < p) :
    elapsed p first (phase+p*job+t) = t := by
  have lt : first<p := by rw [initial]; exact Nat.mod_lt _ hp
  rw [clock _ _ _ lt, initial, Nat.mod_add_mod]
  have e : p-phase+(phase+p*job+t) = t+p*(job+1) := by
    rw [Nat.mul_add,Nat.mul_one]
    omega
  rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ht]

/-- The gate compares against fresh-due, without adding two machine words. -/
theorem fresh (age due f : Nat) (enough : due ≤ f) :
    age ≤ f-due ↔ age+due ≤ f := by omega

theorem contract (period phase first cut due deadline f age job : Nat)
    (es : List (Event α)) (shape : 0 < cut ∧ cut < due ∧ due ≤ deadline ∧ due < period)
    (origin : first = (period-phase)%period) (phaseOk : phase < period)
    (slack : due ≤ f) (snapshot : age ≤ f-due) (n : es.length = due) :
    elapsed period first (phase+period*job+es.length) = due ∧
    es.length ≤ deadline ∧ age+es.length ≤ f ∧
    (∀ v, decideAt cut es = some v ↔
        ∃ i j : Nat, 1+i ≤ cut ∧ i+1+j = due ∧ es = silent i ++ .send v :: silent j) := by
  refine ⟨?_, by omega, by omega, ?_⟩
  · rw [n]
    exact offset _ _ _ _ _ (by omega) phaseOk origin shape.2.2.2
  · intro v
    rw [publish]
    constructor
    · rintro ⟨i,j,ht,h⟩
      rw [h] at n
      simp only [silent,List.length_append,List.length_cons,List.length_replicate] at n
      exact ⟨i,j,ht,by omega,h⟩
    · rintro ⟨i,j,ht,_,h⟩
      exact ⟨i,j,ht,h⟩

/-- On two valid releases, the last accepted send can be published after
    its sender has stopped. If the second window is silent it falls back.
    Times here are measured from the first of those two releases. -/
theorem after_send (period cut due tail atTick : Nat) (v : α)
    (hs : 1 ≤ atTick ∧ atTick ≤ cut)
    (shape : cut + tail = due ∧ cut < due ∧ due < period) :
    let xs := silent (atTick-1) ++ Event.send v :: silent (due-atTick)
    xs.length = due ∧ decideAt cut xs = some v ∧
    decideAt (α:=α) cut (silent due) = none ∧
    period+tail ≤ period+due-atTick ∧ period+due-atTick ≤ period+due-1 := by
  dsimp only
  refine ⟨?_, ?_, stalled _ _, by omega, by omega⟩
  · simp only [silent, List.length_append, List.length_cons, List.length_replicate]
    omega
  · exact (publish _ _ _).mpr ⟨atTick-1, due-atTick, by omega, rfl⟩

/-- Every integer delay in the interval has an offer offset that attains it.
    A physical sender can impose a later earliest offer. -/
theorem gap_iff (period cut due tail gap : Nat)
    (shape : 0 < cut ∧ cut + tail = due ∧ cut < due ∧ due < period) :
    (∃ i : Nat, 1 ≤ i ∧ i ≤ cut ∧ period+due-i = gap) ↔
      period+tail ≤ gap ∧ gap ≤ period+due-1 := by
  constructor
  · rintro ⟨i,_,_,_⟩
    omega
  · intro h
    exact ⟨period+due-gap, by omega, by omega, by omega⟩

/-- Bound on the *current snapshot* at any integer edge of an uninterrupted
    hold. Older state dependencies require their own provenance analysis. -/
theorem held_age (age due f period t : Nat) (p : 0 < period)
    (fits : age+due ≤ f) (held : due ≤ t ∧ t < period+due) :
    age+t ≤ f+period-1 ∧ (age+t = f+period-1 ↔ age+due = f ∧ t+1 = period+due) := by
  omega

/-- A pair of requirements must hold for every accepted final offset and
    for every admissible current snapshot throughout an uninterrupted hold.
    No controller execution time lower bound or sampler correlation is used. -/
theorem limits (period cut due f gapCap ageCap : Nat)
    (shape : 0 < cut ∧ cut < due ∧ due < period ∧ due ≤ f) :
    ((∀ i : Nat, 1 ≤ i ∧ i ≤ cut → period+due-i ≤ gapCap) ∧
     (∀ age t : Nat, age+due ≤ f → due ≤ t ∧ t < period+due → age+t ≤ ageCap)) ↔
      period+due-1 ≤ gapCap ∧ f+period-1 ≤ ageCap := by
  constructor
  · rintro ⟨gap, bound⟩
    have last := bound (f-due) (period+due-1) (by omega) (by omega)
    exact ⟨gap 1 (by omega), by omega⟩
  · rintro ⟨_,_⟩
    constructor
    · intros
      omega
    · intros
      omega

/-- When a sampler can promise a stronger age bound and the earliest
    legal send is known, the same witnesses characterize both caps.
    Keep the period on the left to avoid truncated subtraction on tight caps. -/
theorem period_budget (period cut due earliest ageMax gapCap ageCap : Nat)
    (shape : 1 ≤ earliest ∧ earliest ≤ cut ∧ cut < due ∧ due < period) :
    ((∀ i : Nat, earliest ≤ i ∧ i ≤ cut → period+due-i ≤ gapCap) ∧
     (∀ age t : Nat, age ≤ ageMax → due ≤ t ∧ t < period+due → age+t ≤ ageCap)) ↔
      period+due ≤ gapCap+earliest ∧ period+due+ageMax ≤ ageCap+1 := by
  constructor
  · rintro ⟨gap, bound⟩
    have last := bound ageMax (period+due-1) (by omega) (by omega)
    have first := gap earliest (by omega)
    omega
  · rintro ⟨_,_⟩
    constructor <;> intros <;> omega

theorem diverter_period (period : Nat) (deadline : 180 ≤ period) :
    ¬ ((∀ i : Nat, 48 ≤ i ∧ i ≤ 64 → period+74-i ≤ 1000) ∧
       (∀ age t : Nat, age ≤ 235 → 74 ≤ t ∧ t < period+74 → age+t ≤ 420)) := by
  rw [period_budget period 64 74 48 235 1000 420 (by omega)]
  omega

#print axioms contract
#print axioms stalled
#print axioms fault_falls_back
#print axioms after_send
#print axioms gap_iff
#print axioms held_age
#print axioms limits
#print axioms period_budget
#print axioms diverter_period
end ClockwingGuard
