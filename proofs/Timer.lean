/- A delay starts at the first positive observation. Offsets are measured
   from nominal release, in the same integer unit as the period. Faults
   include a broken sample sequence and an out-of-contract offset. -/
import Std
set_option autoImplicit false
namespace ClockwingTimer

structure Memory where
  count : Nat
  first : Nat
deriving Repr, DecidableEq

def zero : Memory := ⟨0,0⟩

inductive Event where
  | sample (positive : Bool) (offset : Nat)
  | fault
deriving Repr

def admissible (j : Nat) : Event → Prop
  | .sample _ u => u ≤ j
  | .fault => True

def origin (m : Memory) (u : Nat) := if m.count = 0 then u else m.first

/-- This counter has no upper bound. It counts consecutive positive
    observations ending at the preceding scan. -/
def next : Memory → Event → Memory
  | m, .sample true u => ⟨m.count+1, origin m u⟩
  | _, _ => zero

def view (p d : Nat) (m : Memory) : Event → Bool
  | .sample true u => decide (d+origin m u ≤ m.count*p+u)
  | _ => false

def clip (q : Nat) (m : Memory) : Memory := ⟨min q m.count,m.first⟩

def exactRun (p d : Nat) (m : Memory) : List Event → List Bool
  | [] => []
  | e :: es => view p d m e :: exactRun p d (next m e) es

def boundedRun (p d q : Nat) (m : Memory) : List Event → List Bool
  | [] => []
  | e :: es => view p d m e :: boundedRun p d q (clip q (next m e)) es

/-- The arithmetic comparison counts elapsed time at observation edges.
    Neither the first true level nor the publication tail adds a period. -/
theorem elapsed (p d k n a u : Nat) :
    d+(k*p+a) ≤ (k+n)*p+u ↔ d+a ≤ n*p+u := by
  rw [Nat.add_mul]
  omega

theorem first_observation (p d u : Nat) (positive : 0 < d) :
    view p d zero (.sample true u) = false := by
  simp [view, origin, zero, positive]

theorem origin_clip (q u : Nat) (m : Memory) (hq : 0<q) :
    origin (clip q m) u = origin m u := by
  simp only [origin, clip]
  split <;> split <;> first | rfl | omega

theorem next_bound (j : Nat) (m : Memory) (e : Event)
    (old : m.first ≤ j) (ok : admissible j e) : (next m e).first ≤ j := by
  cases e with
  | fault => simp [next, zero]
  | sample x u =>
    change u ≤ j at ok
    cases x <;> simp [next, zero, origin]
    split <;> assumption

theorem next_commutes (q : Nat) (m : Memory) (e : Event) (hq : 0<q) :
    clip q (next (clip q m) e) = clip q (next m e) := by
  cases e with
  | fault => rfl
  | sample x u =>
    cases x
    · rfl
    change Memory.mk (min q ((clip q m).count+1)) (origin (clip q m) u) =
      Memory.mk (min q (m.count+1)) (origin m u)
    rw [origin_clip q u m hq]
    simp only [clip,Memory.mk.injEq]
    exact ⟨by omega,True.intro⟩

theorem view_commutes (p d j q : Nat) (m : Memory) (e : Event)
    (old : m.first ≤ j) (hq : 0<q) (enough : d+j ≤ q*p) :
    view p d (clip q m) e = view p d m e := by
  cases e with
  | fault => rfl
  | sample x u =>
    cases x
    · rfl
    simp only [view, origin_clip q u m hq]
    by_cases small : m.count ≤ q
    · simp [clip,Nat.min_eq_right small]
    · have h : q ≤ m.count := by omega
      have le := Nat.mul_le_mul_right p h
      have eq : origin m u = m.first := by simp [origin, show m.count ≠ 0 by omega]
      have a : d+origin m u ≤ (clip q m).count*p+u := by
        simp only [clip, Nat.min_eq_left h, eq]
        omega
      have b : d+origin m u ≤ m.count*p+u := by omega
      rw [decide_eq_true a, decide_eq_true b]

/-- Every finite trace of samples, refusals and resets gives the exact
    same decisions using the bounded implementation. -/
theorem trace (p d j q : Nat) (m : Memory) (events : List Event)
    (old : m.first ≤ j) (hq : 0<q) (enough : d+j ≤ q*p)
    (ok : ∀ e ∈ events, admissible j e) :
    boundedRun p d q (clip q m) events = exactRun p d m events := by
  induction events generalizing m with
  | nil => rfl
  | cons e es ih =>
    rw [boundedRun,exactRun,view_commutes p d j q m e old hq enough,
        next_commutes q m e hq]
    rw [ih (next m e) (next_bound j m e old (ok _ (by simp))) (by
      intro x hx
      exact ok x (by simp [hx]))]

/-- A smaller cap cannot suffice for all possible observation offsets.
    The older run starts as late as allowed and the current sample is early. -/
theorem minimal (p d j q r : Nat)
    (positive : 0<d) (enough : d+j ≤ q*p) (below : r*p < d+j) :
    let m : Memory := ⟨q,j⟩
    view p d m (.sample true 0) = true ∧
    view p d (clip r m) (.sample true 0) = false := by
  have big : 0 < q := by
    by_cases hz : q=0
    · simp [hz] at enough
      omega
    · omega
  have small : r < q := by
    by_cases hs : q ≤ r
    · have := Nat.mul_le_mul_right p hs
      omega
    · omega
  dsimp only
  constructor
  · simp [view, origin, Nat.ne_of_gt big, enough]
  · simp only [view, clip, Nat.min_eq_left (Nat.le_of_lt small), origin, Nat.add_zero]
    split <;> simp_all <;> omega

theorem edge (old now : Bool) :
    ((now && !old) = true ↔ old = false ∧ now = true) ∧
    ((old && !now) = true ↔ old = true ∧ now = false) := by
  cases old <;> cases now <;> decide

#print axioms elapsed
#print axioms first_observation
#print axioms trace
#print axioms minimal
#print axioms edge
end ClockwingTimer

/- A sustained run starts at release index 0. It has no reset and every
   observation is true. Work c starts at the snapshot and includes handoff. -/
namespace ClockwingTimer
def streamOK (j : Nat) (u : Nat → Nat) : Prop := ∀ n, u n ≤ j
def due (p d : Nat) (u : Nat → Nat) (n : Nat) := d+u 0 ≤ n*p+u n
def earliest (p d : Nat) (u : Nat → Nat) (n : Nat) :=
  due p d u n ∧ ∀ k, k<n → ¬ due p d u k
def pivot (p d q : Nat) := ((q-1)*p+1)-d
def window (p d j q : Nat) := q*p+j-pivot p d q
def extreme (p d j q i : Nat) := if i=0 then pivot p d q else if i=q then j else 0

def high (u : Nat → Nat) : Nat → Memory
  | 0 => zero
  | i+1 => next (high u i) (.sample true (u i))

theorem sustained (u : Nat → Nat) (n : Nat) :
    (high u n).count = n ∧ origin (high u n) (u n) = u 0 := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    simp [high, next, ih.1, ih.2]
    simp [origin]

theorem decision_time (p d : Nat) (u : Nat → Nat) (n : Nat) :
    view p d (high u n) (.sample true (u n)) = true ↔ due p d u n := by
  simp [view, due, (sustained u n).1, (sustained u n).2]

theorem has_first (p d : Nat) (u : Nat → Nat) (m : Nat) (hit : due p d u m) :
    ∃ n, n ≤ m ∧ earliest p d u n := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases prior : ∃ k, k < m ∧ due p d u k
    · obtain ⟨k, lt, early⟩ := prior
      obtain ⟨n, le, first⟩ := ih k lt early
      exact ⟨n, by omega, first⟩
    · exact ⟨m, Nat.le_refl _, hit, fun k lt h => prior ⟨k, lt, h⟩⟩

theorem limit (p d j q : Nat) (u : Nat → Nat) (ok : streamOK j u)
    (enough : d+j ≤ q*p) : due p d u q := by
  have := ok 0
  unfold due
  omega

/-- Upper bound on handoff relative to the first positive snapshot. -/
theorem reaction (p d j q c : Nat) (positive : 0 < q)
    (earlier : (q-1)*p < d+j) (enough : d+j ≤ q*p) (sep : j < p)
    (u : Nat → Nat) (ok : streamOK j u) (n work : Nat)
    (first : earliest p d u n) (cost : work ≤ c) :
    n*p+u n+work ≤ u 0 + (window p d j q + c) := by
  have last : n ≤ q := by
    by_cases late : q < n
    · exact False.elim (first.2 q late (limit p d j q u ok enough))
    · omega
  have small : pivot p d q ≤ j := by unfold pivot; omega
  have step : (q-1)*p+p = q*p := by
    rw [← Nat.succ_mul, show (q-1).succ = q by omega]
  have bounded := ok n
  unfold window
  by_cases h : n=q
  · subst n
    have missed := first.2 (q-1) (by omega)
    unfold due at missed
    unfold pivot
    omega
  · have := Nat.mul_le_mul_right p (show n ≤ q-1 by omega)
    omega

/-- The ceiling is attained in this integer model with cost exactly c. -/
theorem sharp (p d j q c : Nat) (posD : 0 < d) (posQ : 0 < q)
    (earlier : (q-1)*p < d+j) (enough : d+j ≤ q*p) :
    let u := extreme p d j q
    streamOK j u ∧ earliest p d u q ∧
    q*p+u q+c = u 0 + (window p d j q + c) := by
  have small : pivot p d q ≤ j := by unfold pivot; omega
  have ok : streamOK j (extreme p d j q) := by
    intro n
    unfold extreme
    split <;> first | assumption | (split <;> omega)
  dsimp only
  refine ⟨ok, ⟨limit p d j q _ ok enough, ?_⟩, ?_⟩
  · intro k lt h
    have le := Nat.mul_le_mul_right p (show k ≤ q-1 by omega)
    unfold due at h
    by_cases z : k=0
    · simp [z] at h
      omega
    · simp only [extreme, z, Nat.ne_of_lt lt, if_false, if_true, Nat.add_zero] at h
      unfold pivot at h
      omega
  · simp only [extreme, Nat.ne_of_gt posQ, if_false, if_true, window]
    omega

#print axioms decision_time
#print axioms has_first
#print axioms reaction
#print axioms sharp
end ClockwingTimer

/- A delay retains its first offset while high. Even if that value is
   very old, only a finite suffix can influence the current decision. -/
namespace ClockwingTimer
theorem merge_or_grow (es : List Event) (m n : Memory) :
    es.foldl next m = es.foldl next n ∨
    (m.count+es.length ≤ (es.foldl next m).count ∧
     n.count+es.length ≤ (es.foldl next n).count) := by
  induction es generalizing m n with
  | nil => right; simp
  | cons e es ih =>
    cases e with
    | fault => left; rfl
    | sample x u =>
      cases x
      · left; rfl
      · have result := ih (next m (.sample true u)) (next n (.sample true u))
        simp only [List.foldl_cons, List.length_cons]
        rcases result with same | ⟨le, ge⟩
        · exact Or.inl same
        · right
          rw [show (next m (.sample true u)).count = m.count+1 by rfl] at le
          rw [show (next n (.sample true u)).count = n.count+1 by rfl] at ge
          constructor <;> omega

theorem saved (es : List Event) (m : Memory) (j : Nat)
    (start : m.first ≤ j) (ok : ∀ e ∈ es, admissible j e) :
    (es.foldl next m).first ≤ j := by
  induction es generalizing m with
  | nil => exact start
  | cons e es ih =>
    exact ih _ (next_bound j _ e start (ok e (by simp))) (by
      intro x hx
      exact ok x (by simp [hx]))

theorem saturated (p d j : Nat) (m : Memory) (e : Event)
    (old : m.first ≤ j) (positive : 0 < m.count) (enough : d+j ≤ m.count*p) :
    view p d m e = (match e with | .sample t _ => t | .fault => false) := by
  cases e with
  | fault => rfl
  | sample x u =>
    cases x
    · rfl
    · simp [view, origin, Nat.ne_of_gt positive]
      omega

/-- Keeping the last q completed observations and the current observation
    suffices, even if the two incoming timer memories and earlier inputs differ. -/
theorem forget (p d j q : Nat) (hq : 0 < q) (enough : d+j ≤ q*p)
    (m n : Memory) (es : List Event) (e : Event)
    (left : m.first ≤ j) (right : n.first ≤ j)
    (ok : ∀ a ∈ es, admissible j a) (len : q ≤ es.length) :
    view p d (es.foldl next m) e = view p d (es.foldl next n) e := by
  rcases merge_or_grow es m n with same | ⟨a,b⟩
  · rw [same]
  · have s := Nat.mul_le_mul_right p (show q ≤ (es.foldl next m).count by omega)
    have t := Nat.mul_le_mul_right p (show q ≤ (es.foldl next n).count by omega)
    rw [saturated p d j _ e (saved es m j left ok) (by omega) (by omega),
        saturated p d j _ e (saved es n j right ok) (by omega) (by omega)]

#print axioms forget
end ClockwingTimer

/- An observed pre-handoff check grants a reserve at least as large as
   the actual remaining time. No claim about unsampled execution follows. -/
namespace ClockwingTimer
def passes (j c ddl fresh tail age u elapsed : Nat) : Prop :=
  u ≤ j ∧ u ≤ elapsed ∧ elapsed+tail ≤ ddl ∧
  elapsed+tail-u ≤ c ∧ age+elapsed+tail-u ≤ fresh

theorem monitored (p d j q c ddl fresh tail age elapsed remaining : Nat)
    (positive : 0 < q) (earlier : (q-1)*p < d+j) (enough : d+j ≤ q*p) (sep : j < p)
    (u : Nat → Nat) (ok : streamOK j u) (n : Nat) (hit : earliest p d u n)
    (pass : passes j c ddl fresh tail age (u n) elapsed) (reserve : remaining ≤ tail) :
    elapsed+remaining ≤ ddl ∧ age+elapsed+remaining-u n ≤ fresh ∧
    n*p+elapsed+remaining ≤ u 0+(window p d j q+c) := by
  unfold passes at pass
  have work := reaction p d j q c positive earlier enough sep u ok n
    (elapsed+remaining-u n) hit (by omega)
  omega

#print axioms monitored
end ClockwingTimer

/- Invert the response inequality while holding the slot count and
   the profile fixed. The saturation at zero means no positive duration. -/
namespace ClockwingTimer
def durationLimit (p j c w : Nat) :=
  let b := w-c-j
  b - min (p-1) (b%p+j)

theorem inverse (p d j q c w : Nat)
    (pos : 0 < d) (hq : 0 < q) (sep : j < p)
    (early : (q-1)*p < d+j) (late : d+j ≤ q*p) :
    window p d j q+c ≤ w ↔ d ≤ durationLimit p j c w := by
  let b := w-c-j
  let k := b/p
  let r := b%p
  have hr : r < p := Nat.mod_lt _ (by omega)
  have link : r+k*p=b := by
    dsimp [r,k]
    rw [Nat.mul_comm (b/p) p]
    exact Nat.mod_add_div b p
  have step : (q-1)*p+p = q*p := by
    rw [← Nat.succ_mul, show (q-1).succ = q by omega]
  change window p d j q+c ≤ w ↔ d ≤ b - min (p-1) (r+j)
  unfold window pivot
  by_cases small : q ≤ k
  · have := Nat.mul_le_mul_right p small
    omega
  by_cases equal : q = k+1
  · have x : (q-1)*p = k*p := by rw [equal]; rfl
    omega
  · have gt : k+1 ≤ q-1 := by omega
    have := Nat.mul_le_mul_right p gt
    rw [Nat.succ_mul] at this
    omega

#print axioms inverse
end ClockwingTimer

/- A threshold exactly at a period multiple has a discontinuity at
   zero jitter. With any positive jitter the last two possible qualifying
   jobs are separated by a whole release. -/
namespace ClockwingTimer
theorem aligned (p m j : Nat) (sep : j < p)
    (u : Nat → Nat) (ok : streamOK j u) :
    (earliest p (m*p) u m ↔ u 0 ≤ u m) ∧
    (earliest p (m*p) u (m+1) ↔ u m < u 0) := by
  have before (k : Nat) (lt : k < m) : ¬ due p (m*p) u k := by
    have le := Nat.mul_le_mul_right p (show k+1 ≤ m by omega)
    rw [Nat.succ_mul] at le
    have := ok k
    unfold due
    omega
  have there : due p (m*p) u m ↔ u 0 ≤ u m := by unfold due; omega
  have last : due p (m*p) u (m+1) := by
    have := ok 0
    unfold due
    rw [Nat.succ_mul]
    omega
  constructor
  · exact ⟨fun h => there.mp h.1, fun h => ⟨there.mpr h,before⟩⟩
  · constructor
    · intro h
      have hf := h.2 m (by omega)
      rw [there] at hf
      omega
    · intro h
      refine ⟨last, ?_⟩
      intro k lt
      by_cases early : k < m
      · exact before k early
      · rw [show k=m by omega, there]
        omega

theorem jump (p m j c : Nat) (period : 0 < p) (many : 0 < m) (noise : 0 < j) :
    window p (m*p) j (m+1)+c = window p (m*p) 0 m+c+p+(j-1) := by
  have step : (m-1)*p+p = m*p := by
    rw [← Nat.succ_mul, show (m-1).succ = m by omega]
  simp only [window,pivot,Nat.add_sub_cancel,Nat.succ_mul]
  omega

#print axioms aligned
#print axioms jump
end ClockwingTimer
