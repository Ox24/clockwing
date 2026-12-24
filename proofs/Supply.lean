/- A single processor with a sliding-window availability contract.
   S(t) counts the available nanoseconds in [0,t), even when idle.
   Unlike an aligned server, every translated window is constrained. -/
import Std
set_option autoImplicit false
namespace ClockwingSupply

abbrev Curve := Nat → Nat

structure Provides (s : Curve) (width loss : Nat) : Prop where
  starts : s 0 = 0
  rate (a b : Nat) : a ≤ b → s a ≤ s b ∧ s b ≤ s a + (b-a)
  every (t : Nat) : s t + (width-loss) ≤ s (t+width)

def floor (width loss t : Nat) : Nat :=
  (t/width) * (width-loss) + (t%width-loss)

theorem periods (s : Curve) (w b t k : Nat) (hs : Provides s w b) :
    s t + k*(w-b) ≤ s (t+k*w) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step := hs.every (t+k*w)
    rw [Nat.succ_mul,Nat.succ_mul]
    rw [← Nat.add_assoc t]
    omega

/-- A lower service curve derived from capacity and the sliding contract. -/
theorem supply (s : Curve) (w b t n : Nat) (valid : b < w) (hs : Provides s w b) :
    s t + floor w b n ≤ s (t+n) := by
  let q := n/w
  let r := n%w
  have split : q*w+r = n := by
    rw [Nat.mul_comm q]
    exact Nat.div_add_mod n w
  have few : r < w := Nat.mod_lt _ (by omega)
  have full := periods s w b t q hs
  have next := hs.every (t+q*w)
  have early := hs.rate (t+q*w) (t+n) (by omega)
  have late := hs.rate (t+n) (t+q*w+w) (by omega)
  change s t + (q*(w-b)+(r-b)) ≤ _
  omega

theorem floor_step (w b t : Nat) (valid : b < w) :
    floor w b t ≤ floor w b (t+1) ∧ floor w b (t+1) ≤ floor w b t + 1 := by
  have r := Nat.mod_lt t (show w > 0 by omega)
  have eq := Nat.div_add_mod t w
  by_cases edge : t%w+1 = w
  · have e : t+1 = 0 + w*(t/w+1) := by rw [Nat.mul_succ]; omega
    unfold floor
    rw [e,Nat.add_mul_div_left _ _ (by omega), Nat.add_mul_mod_self_left, Nat.zero_div,
        Nat.zero_mod, Nat.zero_add, Nat.add_mul, Nat.one_mul]
    omega
  · have e : t+1 = t%w+1 + w*(t/w) := by omega
    have d : t%w+1 < w := by omega
    unfold floor
    rw [e, Nat.add_mul_div_left _ _ (by omega), Nat.add_mul_mod_self_left,
        Nat.div_eq_of_lt d, Nat.mod_eq_of_lt d, Nat.zero_add]
    omega

/-- Lose the first b nanoseconds of each width w. This one legal
    availability pattern attains the lower bound for all prefixes. -/
theorem periodic (w b : Nat) (valid : b < w) : Provides (floor w b) w b := by
  constructor
  · simp [floor]
  · intro a t h
    induction t with
    | zero => have : a = 0 := by omega
              subst a
              simp
    | succ t ih =>
      by_cases last : a = t+1
      · subst a
        simp
      · have sofar := ih (by omega)
        have next := floor_step w b t valid
        omega
  · intro t
    unfold floor
    rw [Nat.add_div_right _ (by omega),Nat.add_mod_right,Nat.succ_mul]
    omega

/-- A continuously ready stage consumes available service from t until
    its demand has been supplied. Completion is the first such instant. -/
def Completes (s : Curve) (t demand elapsed : Nat) : Prop :=
  s t + demand ≤ s (t+elapsed) ∧
  ∀ prior, prior < elapsed → s (t+prior) < s t + demand

theorem first (s : Curve) (t c n : Nat) (done : s t+c ≤ s (t+n)) :
    ∃ d, d ≤ n ∧ Completes s t c d := by
  suffices find : ∀ bound, (∃ i, i ≤ bound ∧ s t+c ≤ s (t+i)) →
      ∃ d, d ≤ bound ∧ Completes s t c d from find n ⟨n,Nat.le_refl n,done⟩
  intro bound
  induction bound with
  | zero =>
    rintro ⟨i,hi,ok⟩
    exact ⟨i,hi,ok,by intro j hj; omega⟩
  | succ k ih =>
    rintro ⟨i,hi,ok⟩
    by_cases earlier : ∃ j, j ≤ k ∧ s t+c ≤ s (t+j)
    · obtain ⟨d,limit,finished⟩ := ih earlier
      exact ⟨d,by omega,finished⟩
    · exact ⟨i,hi,ok,by intro j hj; exact Nat.lt_of_not_ge (fun bad => earlier ⟨j,by omega,bad⟩)⟩

theorem unique (s : Curve) (t c x y : Nat)
    (a : Completes s t c x) (b : Completes s t c y) : x = y := by
  rcases Nat.lt_trichotomy x y with h | h | h
  · exact False.elim (Nat.not_le_of_lt (b.2 x h) a.1)
  · exact h
  · exact False.elim (Nat.not_le_of_lt (a.2 y h) b.1)

/-- Exact test for a given service demand, independent of how any
    execution-time upper bound was obtained. -/
theorem criterion (w b limit demand : Nat) (valid : b < w) :
    (∀ s : Curve, Provides s w b → ∀ t,
      ∃ d, d ≤ limit ∧ Completes s t demand d) ↔ demand ≤ floor w b limit := by
  constructor
  · intro complete
    have legal := periodic w b valid
    obtain ⟨d,h,finished⟩ := complete _ legal 0
    have haveIt := finished.1
    rw [Nat.zero_add] at haveIt
    have enough := (legal.rate d limit h).1
    omega
  · intro ok s hs t
    exact first s t demand limit (Nat.le_trans (Nat.add_le_add_left ok _) (supply s w b t limit valid hs))

/-- A nonzero demand ends exactly when it is paid. There is no service
    credit for the next stage and no lost fractional processor tick. -/
theorem paid (s : Curve) (w b t c d : Nat) (hs : Provides s w b)
    (completed : Completes s t c d) : s (t+d) = s t + c := by
  have enough := completed.1
  cases d with
  | zero => simp at *; omega
  | succ k =>
    have prev := completed.2 k (by omega)
    have step := (hs.rate (t+k) (t+(k+1)) (by omega)).2
    omega

/-- Two consecutive stages on the same core see one service stream. -/
theorem concatenate (s : Curve) (w b t u v a d : Nat) (hs : Provides s w b)
    (head : Completes s t u a) (tail : Completes s (t+a) v d) :
    Completes s t (u+v) (a+d) := by
  have paidHead := paid s w b t u a hs head
  constructor
  · rw [← Nat.add_assoc t a d]
    have enough := tail.1
    omega
  · intro j early
    by_cases before : j < a
    · have h := head.2 j before
      omega
    · have h := tail.2 (j-a) (by omega)
      rw [show t+a+(j-a)=t+j by omega] at h
      omega

theorem duration (s : Curve) (w b t demand n d : Nat) (valid : b < w) (hs : Provides s w b)
    (completed : Completes s t demand d) (ok : demand ≤ floor w b n) : d ≤ n := by
  obtain ⟨e,he,done⟩ := (criterion w b n demand valid).mpr ok s hs t
  exact (unique s t demand d e completed done).symm ▸ he

/-- Constructive existence and uniqueness for any amount of work. -/
theorem progress (s : Curve) (w b t demand : Nat) (valid : b < w) (hs : Provides s w b) :
    ∃ d, Completes s t demand d := by
  have enough := periods s w b t demand hs
  have : demand ≤ demand*(w-b) := Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨d,_,ok⟩ := first s t demand (demand*w) (by omega)
  exact ⟨d,ok⟩

#print axioms criterion
#print axioms concatenate
#print axioms progress
end ClockwingSupply
