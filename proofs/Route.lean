/- A multi-rate chain, listed backwards from the consumer to the source.
   Each link has a monotonic latest-generation mailbox. The data-age claim
   follows the current sample only. No timing is inferred from machine code. -/
import Std

set_option autoImplicit false
namespace ClockwingRoute

structure Hop where
  period : Int
  phase : Int
  senderError : Int
  response : Int
  wireMin : Int
  wireMax : Int
  readerError : Int
  jitter : Int
  back : Int

def delay (h : Hop) := h.senderError + h.response + h.wireMax + h.readerError

/-- Nominal time of the latest guaranteed generation. -/
def sender (h : Hop) (x : Int) : Int :=
  h.phase + h.period * ((x - delay h - h.phase) / h.period)

/-- Every generation is indexed relative to an indefinitely repeating origin. -/
theorem latest (h : Hop) (x : Int) (p : 0 < h.period) :
    sender h x + delay h ≤ x ∧ x < sender h x + h.period + delay h := by
  let a := x - delay h - h.phase
  have zero := Int.emod_nonneg a (Int.ne_of_gt p)
  have size := Int.emod_lt_of_pos a p
  have eq := Int.ediv_add_emod a h.period
  unfold sender
  dsimp [a] at *
  omega

def test (h : Hop) (x : Int) : Bool :=
  decide (sender h x + delay h ≤ x ∧
          x + h.readerError + h.jitter <
            sender h x + h.period - h.senderError + h.wireMin)

/-- An arrival at the read tick is visible. The next one must be strictly later. -/
def UniqueGeneration (h : Hop) (x : Int) : Prop :=
  ∀ current next read : Int,
    current ≤ sender h x + h.senderError + h.response + h.wireMax →
    sender h x + h.period - h.senderError + h.wireMin ≤ next →
    x - h.readerError ≤ read → read ≤ x + h.readerError + h.jitter →
    current ≤ read ∧ read < next

theorem endpoints (h : Hop) (x : Int) (width : 0 ≤ 2*h.readerError + h.jitter) :
    test h x = true ↔ UniqueGeneration h x := by
  simp only [test, decide_eq_true_eq, delay, UniqueGeneration]
  constructor
  · intro fit current next read a b c d
    omega
  · intro all
    have e := all (sender h x + h.senderError + h.response + h.wireMax)
      (sender h x + h.period - h.senderError + h.wireMin)
      (x - h.readerError) (by omega) (by omega) (by omega) (by omega)
    have l := all (sender h x + h.senderError + h.response + h.wireMax)
      (sender h x + h.period - h.senderError + h.wireMin)
      (x + h.readerError + h.jitter) (by omega) (by omega) (by omega) (by omega)
    omega

def origin : List Hop → Int → Int
  | [], x => x
  | h :: rest, x => origin rest (sender h x)

def checks : List Hop → Int → Bool
  | [], _ => true
  | h :: rest, x => test h x && checks rest (sender h x)

def Stable : List Hop → Int → Prop
  | [], _ => True
  | h :: rest, x => UniqueGeneration h x ∧ Stable rest (sender h x)

def Valid (hs : List Hop) (d : Int) : Prop :=
  ∀ h ∈ hs, 0 < h.period ∧ h.period ∣ d ∧ 0 ≤ 2*h.readerError + h.jitter

theorem stable_of_checks (hs : List Hop) (x d : Int) (v : Valid hs d)
    (ok : checks hs x = true) : Stable hs x := by
  induction hs generalizing x with
  | nil => trivial
  | cons h hs ih =>
    obtain ⟨a, b⟩ := Bool.and_eq_true _ _ |>.mp ok
    exact ⟨(endpoints h x (v h (by simp)).2.2).mp a,
      ih _ (fun g hg => v g (by simp [hg])) b⟩

theorem shift_sender (h : Hop) (x d : Int) (p : 0 < h.period)
    (mul : h.period ∣ d) : sender h (x+d) = sender h x + d := by
  obtain ⟨k, hk⟩ := mul
  unfold sender
  rw [show x+d-delay h-h.phase = x-delay h-h.phase + h.period*k by omega,
      Int.add_mul_ediv_left _ _ (Int.ne_of_gt p), Int.mul_add]
  omega

theorem shift_chain (hs : List Hop) (x d : Int) (v : Valid hs d) :
    checks hs (x+d) = checks hs x ∧ origin hs (x+d) = origin hs x + d := by
  induction hs generalizing x with
  | nil => exact ⟨rfl,rfl⟩
  | cons h hs ih =>
    have facts := v h (by simp)
    have trans := shift_sender h x d facts.1 facts.2.1
    have same : test h (x+d) = test h x := by
      simp only [test, trans]
      apply decide_eq_decide.mpr
      omega
    obtain ⟨chk, time⟩ := ih (sender h x) (fun g hg => v g (by simp [hg]))
    simp only [checks, origin, same, trans, chk, time, and_self]

def fits (hs : List Hop) (x charge limit : Int) : Bool :=
  checks hs x && decide (x - origin hs x + charge ≤ limit)

/-- One finite set of jobs suffices for ALL integer releases, even when
    a chosen producer job lies in the preceding hyperperiod. -/
theorem repeat_all (hs : List Hop) (phase period charge limit : Int) (n : Nat)
    (pos : 0 < (n : Int)) (common : Valid hs (period * n))
    (certificate : ∀ i : Fin n, fits hs (phase + period * i.val) charge limit = true)
    (job : Int) :
    let x := phase + period * job
    Stable hs x ∧ x - origin hs x + charge ≤ limit := by
  let i : Fin n := ⟨(job % n).toNat, by
    have m := Int.emod_nonneg job (Int.ne_of_gt pos)
    exact (Int.toNat_lt m).mpr (Int.emod_lt_of_pos job pos)⟩
  let d := period * n * (job / n)
  have v : Valid hs d := by
    intro h hh
    obtain ⟨p, ⟨k,hk⟩, w⟩ := common h hh
    refine ⟨p, ⟨k * (job / n), ?_⟩, w⟩
    unfold d
    rw [hk, Int.mul_assoc]
  have split : phase + period * job = phase + period * i.val + d := by
    have ir : (i.val : Int) = job % n :=
      Int.toNat_of_nonneg (Int.emod_nonneg job (Int.ne_of_gt pos))
    have div : job = (i.val : Int) + n * (job / n) := by
      rw [ir, Int.emod_add_ediv]
    calc
      _ = phase + period * ((i.val : Int) + n * (job / n)) := congrArg (fun z => phase + period * z) div
      _ = _ := by rw [Int.mul_add, ← Int.mul_assoc, ← Int.add_assoc]
  have cert := certificate i
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at cert
  have t := shift_chain hs (phase + period * i.val) d v
  dsimp only
  rw [split, t.2]
  exact ⟨stable_of_checks hs _ d v (t.1.trans cert.1), by omega⟩

theorem physical_age (hs : List Hop) (x sourceError targetError response limit : Int)
    (bound : x - origin hs x + (sourceError + targetError + response) ≤ limit)
    (sample finish : Int) (first : origin hs x - sourceError ≤ sample)
    (last : finish ≤ x + targetError + response) : finish - sample ≤ limit := by
  omega

/-- Upper bounds for finite histories. A dependency may choose any earlier
    read within the allowed lookback. Real task indices are a subset. -/
def Depends : List Hop → Int → Int → Prop
  | [], x, t => x = t
  | h :: rest, x, t => ∃ atTime : Int, x - h.back ≤ atTime ∧ atTime ≤ x ∧
                           Depends rest (sender h atTime) t

def oldest : List Hop → Int → Int
  | [], x => x
  | h :: rest, x => oldest rest (sender h (x - h.back))

theorem monotone_sender (h : Hop) (p : 0 < h.period) (x y : Int) (le : x ≤ y) :
    sender h x ≤ sender h y := by
  have cmp := Int.ediv_le_ediv p
    (show x - delay h - h.phase ≤ y - delay h - h.phase by omega)
  have m := Int.mul_le_mul_of_nonneg_left cmp (Int.le_of_lt p)
  unfold sender
  omega

theorem covers (hs : List Hop) (x y t d : Int) (v : Valid hs d)
    (le : x ≤ y) (dep : Depends hs y t) : oldest hs x ≤ t := by
  induction hs generalizing x y with
  | nil => simp only [Depends] at dep; simp only [oldest]; omega
  | cons h hs ih =>
    obtain ⟨atTime,low,_,later⟩ := dep
    apply ih _ _ (fun g hg => v g (by simp [hg])) _ later
    exact monotone_sender h (v h (by simp)).1 _ _ (by omega)

theorem shift_oldest (hs : List Hop) (x d : Int) (v : Valid hs d) :
    oldest hs (x+d) = oldest hs x + d := by
  induction hs generalizing x with
  | nil => rfl
  | cons h hs ih =>
    have facts := v h (by simp)
    simp only [oldest, show x+d-h.back = x-h.back+d by omega,
      shift_sender h (x-h.back) d facts.1 facts.2.1]
    exact ih _ (fun g hg => v g (by simp [hg]))

/-- Use one residue per sink release in the hyperperiod. The charge includes
    the two clock envelopes, sink response and source-local lookback time. -/
theorem history_all (hs : List Hop) (phase period charge limit : Int) (n : Nat)
    (pos : 0 < (n : Int)) (common : Valid hs (period * n))
    (certificate : ∀ i : Fin n,
      let x : Int := phase + period * i.val
      x - oldest hs x + charge ≤ limit)
    (job t : Int) (dep : Depends hs (phase + period * job) t) :
    phase + period * job - t + charge ≤ limit := by
  let i : Fin n := ⟨(job % n).toNat, by
    have m := Int.emod_nonneg job (Int.ne_of_gt pos)
    exact (Int.toNat_lt m).mpr (Int.emod_lt_of_pos job pos)⟩
  let d := period * n * (job / n)
  have v : Valid hs d := by
    intro h hh
    obtain ⟨p, ⟨k,hk⟩, w⟩ := common h hh
    refine ⟨p, ⟨k * (job / n), ?_⟩, w⟩
    unfold d
    rw [hk, Int.mul_assoc]
  have split : phase + period * job = phase + period * i.val + d := by
    have ir : (i.val : Int) = job % n :=
      Int.toNat_of_nonneg (Int.emod_nonneg job (Int.ne_of_gt pos))
    have div : job = (i.val : Int) + n * (job / n) := by
      rw [ir, Int.emod_add_ediv]
    calc
      _ = phase + period * ((i.val : Int) + n * (job / n)) := congrArg (fun z => phase + period * z) div
      _ = _ := by rw [Int.mul_add, ← Int.mul_assoc, ← Int.add_assoc]
  have low := covers hs _ _ t _ common (Int.le_refl _) dep
  rw [split, shift_oldest hs _ d v] at low
  have checked := certificate i
  dsimp only at checked
  omega

end ClockwingRoute
