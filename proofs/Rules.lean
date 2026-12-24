/- Clockwing. Lean 4.19.0 with the standard library only. -/
import Std

namespace Clockwing

structure Link where
  epoch : Int
  early : Int
  late : Int
deriving Repr

def lower (l : Link) := l.epoch + l.late
def upper (l : Link) (t j c f : Int) :=
  min (l.epoch + t + l.early - j - 1) (l.epoch + f - j - c)

/-- A read at the same tick as a publication sees the new image. -/
def Observes (l : Link) (t j c f x r : Int) : Prop :=
  ∀ offset start now nxt work : Int,
    -r ≤ offset → offset ≤ r → 0 ≤ start → start ≤ j →
    l.early ≤ now → now ≤ l.late → l.early ≤ nxt → nxt ≤ l.late →
    0 ≤ work → work ≤ c →
    l.epoch + offset + now ≤ x + start ∧
    x + start < l.epoch + offset + t + nxt ∧
    x + start + work - (l.epoch + offset) ≤ f

theorem exact (l : Link) (t j c f x r : Int)
    (hd : l.early ≤ l.late) (hj : 0 ≤ j) (hc : 0 ≤ c) (hr : 0 ≤ r) :
    Observes l t j c f x r ↔ lower l + r ≤ x ∧ x + r ≤ upper l t j c f := by
  unfold lower upper
  constructor
  · intro h
    have a := h r 0 l.late l.early c (by omega) (by omega) (by omega)
      hj hd (by omega) (by omega) hd hc (by omega)
    have b := h (-r) j l.late l.early c (by omega) (by omega) hj
      (by omega) hd (by omega) (by omega) hd hc (by omega)
    omega
  · intro h offset start now nxt work h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    omega

/-- Tight bounds on a nonempty family, with witnesses for both extremes. -/
def Extremes (ls : List Link) (t j c f lo hi : Int) : Prop :=
  (∀ l ∈ ls, lower l ≤ lo ∧ hi ≤ upper l t j c f) ∧
  (∃ l ∈ ls, lower l = lo) ∧ (∃ l ∈ ls, upper l t j c f = hi)

theorem family (ls : List Link) (t j c f x r lo hi : Int)
    (hd : ∀ l ∈ ls, l.early ≤ l.late)
    (hj : 0 ≤ j) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (e : Extremes ls t j c f lo hi) :
    (∀ l ∈ ls, Observes l t j c f x r) ↔ lo + r ≤ x ∧ x + r ≤ hi := by
  obtain ⟨hb, ⟨a, ha, he⟩, ⟨b, hb', hf⟩⟩ := e
  constructor
  · intro h
    have u := (exact a t j c f x r (hd a ha) hj hc hr).mp (h a ha)
    have v := (exact b t j c f x r (hd b hb') hj hc hr).mp (h b hb')
    omega
  · intro h l hl
    have bnd := hb l hl
    apply (exact l t j c f x r (hd l hl) hj hc hr).mpr
    omega

def center (lo hi last : Int) := max 0 (min last (lo + (hi - lo) / 2))
def margin (lo hi x : Int) := min (x - lo) (hi - x)

theorem optimal (lo hi last x : Int) (hx : 0 ≤ x) (ht : x ≤ last) :
    margin lo hi x ≤ margin lo hi (center lo hi last) := by
  unfold center margin
  omega

theorem feasible (lo hi last r : Int) (ht : 0 ≤ last) :
    (∃ x : Int, 0 ≤ x ∧ x ≤ last ∧ lo + r ≤ x ∧ x + r ≤ hi) ↔
      r ≤ margin lo hi (center lo hi last) := by
  constructor
  · rintro ⟨x, hx, ht', h, h'⟩
    have o := optimal lo hi last x hx ht'
    unfold margin at *
    omega
  · intro h
    refine ⟨center lo hi last, ?_⟩
    unfold center margin at *
    omega

/-- Eliminating phase from the joint skew and execution-time budget.
    beforeNext is the last read offset after deducting jitter.
    ageBase is the age upper endpoint before deducting execution. -/
theorem capacity (lo beforeNext ageBase last deadline jitter cost r : Int) :
    (∃ x : Int, 0 ≤ x ∧ x ≤ last ∧ lo + r ≤ x ∧ x + r ≤ beforeNext ∧
      x + r + cost ≤ ageBase ∧ jitter + cost ≤ deadline) ↔
    (let first := max 0 (lo + r)
     first ≤ last ∧ first + r ≤ beforeNext ∧
     cost ≤ min (deadline - jitter) (ageBase - first - r)) := by
  constructor
  · rintro ⟨x, h⟩
    omega
  · intro h
    exact ⟨max 0 (lo + r), by omega⟩

/-- The extrema needed when the cost of the new program is still unknown.
    The three limiting links may be different. -/
def Limits (ls : List Link) (t j f a b e : Int) : Prop :=
  (∀ l ∈ ls, lower l ≤ a ∧ b ≤ l.epoch + t + l.early - j - 1 ∧
              e ≤ l.epoch + f - j) ∧
  (∃ l ∈ ls, lower l = a) ∧
  (∃ l ∈ ls, l.epoch + t + l.early - j - 1 = b) ∧
  (∃ l ∈ ls, l.epoch + f - j = e)

theorem vary_cost (ls : List Link) (t j f a b e cost : Int)
    (h : Limits ls t j f a b e) :
    Extremes ls t j cost f a (min b (e - cost)) := by
  obtain ⟨hb, ha, ⟨u, hu, ux⟩, ⟨v, hv, vx⟩⟩ := h
  refine ⟨?_, ha, ?_⟩
  · intro l hl
    have bounds := hb l hl
    unfold upper
    omega
  · by_cases order : b ≤ e - cost
    · refine ⟨u, hu, ?_⟩
      have bounds := hb u hu
      unfold upper
      omega
    · refine ⟨v, hv, ?_⟩
      have bounds := hb v hv
      unfold upper
      omega

theorem budget (ls : List Link) (t j f a b e deadline r cost : Int)
    (hd : ∀ l ∈ ls, l.early ≤ l.late)
    (hj : 0 ≤ j) (hr : 0 ≤ r) (hc : 0 ≤ cost)
    (h : Limits ls t j f a b e) :
    (∃ x : Int, 0 ≤ x ∧ x < t ∧ (∀ l ∈ ls, Observes l t j cost f x r) ∧
      j + cost ≤ deadline) ↔
    (let first := max 0 (a + r)
     first ≤ t - 1 ∧ first + r ≤ b ∧
     cost ≤ min (deadline - j) (e - first - r)) := by
  rw [← capacity a b e (t-1) deadline j cost r]
  apply exists_congr
  intro x
  rw [family ls t j cost f x r a (min b (e-cost)) hd hj hc hr
    (vary_cost ls t j f a b e cost h)]
  omega

/-- In the arrival-limited region each extra tick of skew consumes two
    ticks of the freshness budget. -/
theorem skew_cost (lo r ageBase : Int) (h : 0 ≤ lo + r) :
    ageBase - max 0 (lo + r + 1) - (r + 1) =
      ageBase - max 0 (lo + r) - r - 2 := by omega

theorem price_ceiling (available price n : Int) (hp : 0 < price) :
    n * price ≤ available ↔ n ≤ available / price := by
  exact (Int.le_ediv_iff_mul_le hp).symm

/-- Advance to the first admissible residue past a single periodic blocker. -/
def jump (g b length d : Int) :=
  if d < b then b - d else if g - length < d then g - d + b else 0

def shiftOnce (g d h : Int) :=
  if d + h < g then d + h else d + h - g

theorem first_gap (g b len d : Int) (p : 0 < b) (q : 0 < len)
    (room : b + len ≤ g) (dl : 0 ≤ d) (du : d < g) :
    let j := jump g b len d
    0 ≤ j ∧ j < g ∧
      b ≤ shiftOnce g d j ∧ shiftOnce g d j ≤ g - len ∧
      ∀ h : Int, 0 ≤ h → h < j →
        (shiftOnce g d h < b ∨ g - len < shiftOnce g d h) := by
  simp only [jump, shiftOnce]
  split <;> try split
  all_goals
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    intro h h1 h2
    split <;> omega

/-- Prefix executions also fit the full list price. -/
theorem sum_price (xs : List Nat) (k : Nat) (h : ∀ a ∈ xs, a ≤ k) :
    xs.sum ≤ xs.length * k := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have u := h a (by simp)
    have v := ih (fun b hb => h b (by simp [hb]))
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem response (xs : List Nat) (n k j fixed tail deadline : Nat)
    (count : xs.length ≤ n) (prices : ∀ a ∈ xs, a ≤ k)
    (budget : j + fixed + n * k + tail ≤ deadline) :
    j + fixed + xs.sum + tail ≤ deadline := by
  have h := Nat.le_trans (sum_price xs k prices) (Nat.mul_le_mul_right k count)
  omega

/-- Abstract transaction. The annotation covers everything after the clock read. -/
def gate {α : Type} (ok : Bool) (start elapsed tail age d f : Nat)
    (pending fallback : α) : α :=
  if ok ∧ start ≤ elapsed ∧ elapsed + tail ≤ d ∧
      age + (elapsed - start) + tail ≤ f then pending else fallback

theorem rollback {α : Type} (ok : Bool) (start elapsed tail age d f : Nat)
    (pending fallback : α)
    (bad : ok = false ∨ elapsed < start ∨ d < elapsed + tail ∨
      f < age + (elapsed - start) + tail) :
    gate ok start elapsed tail age d f pending fallback = fallback := by
  unfold gate
  split
  · rename_i h
    rcases bad with h' | h' | h' | h'
    · simp [h'] at h
    all_goals omega
  · rfl

theorem timely (start elapsed tail actual age d f : Nat)
    (bound : actual ≤ tail) (clock : start ≤ elapsed)
    (time : elapsed + tail ≤ d) (fresh : age + (elapsed - start) + tail ≤ f) :
    elapsed + actual ≤ d ∧ age + (elapsed + actual - start) ≤ f := by
  omega

/-- The producer-clock label may be later than the physical sample by
    up to the relative clock uncertainty. The host takes the maximum bound
    over the accepted frames before using the shared freshness gate. -/
theorem packet_age (sample label skew read gate tail actual oldest fresh : Int)
    (clock : label - skew ≤ sample) (snapshot : sample ≤ read)
    (advance : read ≤ gate) (delivery : 0 ≤ actual ∧ actual ≤ tail)
    (age : read + skew - label ≤ oldest)
    (guard : oldest + (gate - read) + tail ≤ fresh) :
    0 ≤ gate + actual - sample ∧ gate + actual - sample ≤ fresh := by omega

end Clockwing
