/- This is an analysis of the three exact programs in the route.
   Time is expressed in microseconds. Values are signed mathematical integers.
   First prove the code for one successful invocation at each node. -/
namespace SamplePath
open ClockwingFront ClockwingContract ClockwingIR ClockwingLower.Logic
open ClockwingFront.Functions
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def octet (x : Int) : Prop := 0 ≤ x ∧ x ≤ 255

def classify (d : Int) : Int :=
  if d < -12 then 2 else if 12 < d then 3 else 1

def computesTrend (src : List Nat) : Prop :=
    Refines src "classify" (fun a _ => -255 ≤ a 0 ∧ a 0 ≤ 255)
      (fun a _ out changed => out = [(0,classify (a 0))] ∧ changed = [])

-- End of shared specification.

theorem acquire_spec :
    Refines Acquire.source "observe" (fun a _ => octet (a 0))
      (fun a _ out changed => out = [(0,a 0)] ∧ changed = []) := by
  apply refines Acquire.verified Acquire.expanded Acquire.Definition0.expected
    (by simp) (by decide +kernel)
  · intro a old
    change domain a old 0 [] Acquire.Definition0.Scan.program ↔ _
    simp only [Acquire.Definition0.Scan.program,domain,asks,true_and,and_true,octet]
  · intro a old _
    exact ⟨rfl,rfl⟩

theorem difference_spec :
    Refines Delta.source "difference" (fun a old => octet (a 0) ∧ octet (old 0))
      (fun a old out changed => out = [(0,a 0-old 0)] ∧ changed = [(0,a 0)]) := by
  apply refines Delta.verified Delta.expanded Delta.Definition0.expected
    (by simp) (by decide +kernel)
  · intro a old
    change domain a old 0 [] Delta.Definition0.Scan.program ↔ _
    simp only [Delta.Definition0.Scan.program,domain,asks,true_and,and_true,octet,and_assoc]
  · intro a old _
    exact ⟨rfl,rfl⟩

theorem calculated (a old : Values) :
    returned Trend.Definition0.Scan.program a old = [(0,classify (a 0))] := by
  change [(0, if (if a 0 < -12 then 1 else (0 : Int)) = 1 then 2
             else if (if max (a 0) (-12) > 12 then 1 else (0 : Int)) = 1 then 3 else (1 : Int))] = _
  unfold classify
  by_cases lt : a 0 < -12
  · simp [lt]
  · simp [lt, Int.max_eq_left (show -12 ≤ a 0 by omega), gt_iff_lt]

theorem trend_spec : computesTrend Trend.source := by
  unfold computesTrend
  apply refines Trend.verified Trend.expanded Trend.Definition0.expected
    (by simp) (by decide +kernel)
  · intro a old
    change domain a old 0 [] Trend.Definition0.Scan.program ↔ _
    simp only [Trend.Definition0.Scan.program,domain,asks,true_and,and_true]
  · intro a old _
    exact ⟨calculated a old,rfl⟩

#print axioms acquire_spec
#print axioms difference_spec
#print axioms trend_spec
end SamplePath

/- Arrival and freshness for an ideal mailbox with the latest generation.
   The time base for the generation labels is the nominal release time.
   Arrival order may differ from that order. -/
namespace SamplePath
open ClockwingRoute RouteCertificate
set_option autoImplicit false

def release (h : Hop) (i : Int) : Int := h.phase + h.period*i

def Wire (h : Hop) (arrival : Int → Int) : Prop :=
  ∀ i : Int, release h i - h.senderError + h.wireMin ≤ arrival (release h i) ∧
    arrival (release h i) ≤ release h i + h.senderError + h.response + h.wireMax

def Read (h : Hop) (x read : Int) : Prop :=
  x - h.readerError ≤ read ∧ read ≤ x + h.readerError + h.jitter

/-- Select the largest delivered generation. All later ones are absent,
    even if latency varies independently every time. -/
def Latest (h : Hop) (arrival : Int → Int) (read which : Int) : Prop :=
  (∃ i : Int, which = release h i) ∧ arrival which ≤ read ∧
  ∀ i : Int, which < release h i → read < arrival (release h i)

theorem latest_generation (h : Hop) (x : Int) (pos : 0 < h.period)
    (cert : UniqueGeneration h x) (arrival : Int → Int) (wire : Wire h arrival)
    (read : Int) (window : Read h x read) :
    Latest h arrival read (sender h x) := by
  let k := (x - delay h - h.phase) / h.period
  have eq : sender h x = release h k := rfl
  have cut := cert (arrival (release h k))
    (sender h x + h.period - h.senderError + h.wireMin)
    read (wire k).2 (Int.le_refl _) window.1 window.2
  refine ⟨⟨k,eq⟩,cut.1,?_⟩
  intro i later
  have inc : k < i := by
    by_cases back : k < i
    · exact back
    have mul := Int.mul_le_mul_of_nonneg_left (show i ≤ k by omega) (Int.le_of_lt pos)
    rw [eq] at later
    unfold release at later
    omega
  have mul := Int.mul_le_mul_of_nonneg_left (show k+1 ≤ i by omega) (Int.le_of_lt pos)
  rw [Int.mul_add,Int.mul_one] at mul
  apply Int.lt_of_lt_of_le _ (wire i).1
  have edge := cut.2
  rw [eq] at edge
  unfold release at *
  omega

def first : Hop := ⟨500,40,3,38,20,116,3,10,750⟩
def second : Hop := ⟨750,200,3,50,20,80,3,10,0⟩
def tick (j : Int) := 410 + 1000*j
def mid (j : Int) := sender second (tick j)
def current (j : Int) := sender first (mid j)
def earlier (j : Int) := sender first (mid j - 750)

/-- The previous read of the middle task has its own generation proof.
    A proof of the current train of reads alone would not select it. -/
theorem actual_route (a b : Int → Int) (ha : Wire first a) (hb : Wire second b)
    (r s : Int → Int) (hr : ∀ t, Read first t (r t)) (hs : ∀ t, Read second t (s t))
    (j : Int) :
    Latest second b (s (tick j)) (mid j) ∧
    Latest first a (r (mid j)) (current j) ∧
    Latest first a (r (mid j - 750)) (earlier j) := by
  have cur : UniqueGeneration second (tick j) ∧ UniqueGeneration first (mid j) ∧ True :=
    (stable2 j).1
  let k := (tick j - delay second - second.phase) / second.period
  have eq : mid j - 750 = 200 + 750 * (k-1) := by
    change 200 + 750 * k - 750 = _
    omega
  have prev : UniqueGeneration first (mid j - 750) := by
    rw [eq]
    exact (stable1 (k-1)).1.1
  exact ⟨latest_generation second _ (by decide) cur.1 b hb _ (hs _),
    latest_generation first _ (by decide) cur.2.1 a ha _ (hr _),
    latest_generation first _ (by decide) prev a ha _ (hr _)⟩

theorem age (j x y finish : Int) (new : current j - 3 ≤ x)
    (old : earlier j - 3 ≤ y) (endTime : finish ≤ tick j + 105) :
    finish - x ≤ 978 ∧ finish - y ≤ 1978 := by
  have last : finish ≤ 410 + 1000*j + 3 + 102 := by unfold tick at endTime; omega
  have dep : Depends route2 (tick j) (earlier j) := by
    change Depends [second, first] (tick j) (earlier j)
    exact ⟨tick j,by change tick j - 0 ≤ _; omega,Int.le_refl _,
      mid j - 750,Int.le_refl _,by change mid j - 750 ≤ mid j; omega,rfl⟩
  have adj : earlier j - 500 * depth0 - 3 ≤ y := by
    change earlier j - 500 * (0:Int) - 3 ≤ y
    omega
  exact ⟨handoff2 _ _ _ new last,(history2 _ _ _ _ dep adj last).1⟩

/-- A concrete execution takes its samples at the earliest permitted time,
    uses 28 us before the first handoff and 40 us before the second, and takes
    every allowed microsecond at the sink. Transport uses its upper endpoints. -/
def send1 (t : Int) := t - 3 + 28 + 116
def send2 (t : Int) := t + 13 + 40 + 80
def atRead (t : Int) := t + 13
theorem arrivals : Wire first send1 ∧ Wire second send2 ∧
    (∀ t, Read first t (atRead t)) ∧ (∀ t, Read second t (atRead t)) := by
  simp only [Wire,Read,first,second,atRead,send1,send2,release]
  constructor
  · intro i; omega
  constructor
  · intro i; omega
  exact ⟨by intro t; omega, by intro t; omega⟩

theorem concrete :
    Latest second send2 2423 1700 ∧
    Latest first send1 1713 1540 ∧
    Latest first send1 963 540 ∧
    (2515 : Int) - 1537 = 978 ∧ (2515 : Int) - 537 = 1978 := by
  have h := actual_route send1 send2 arrivals.1 arrivals.2.1 atRead atRead
    arrivals.2.2.1 arrivals.2.2.2 2
  exact ⟨h.1,h.2.1,h.2.2,rfl,rfl⟩

#print axioms latest_generation
#print axioms actual_route
#print axioms age
#print axioms concrete
end SamplePath

/- Two consecutive successful reads of the middle task feed one reply.
   Full postconditions constrain the assignments at the source. -/
namespace SamplePath
open ClockwingFront ClockwingContract ClockwingIR ClockwingLower.Logic
open ClockwingFront.Functions
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def action (src : List Nat) (i : Image) (a s : Values)
    (out writes : Assignments) : Prop :=
  Checked src ∧ units src = some [i] ∧ domain a s 0 [] i.code ∧ goals a s 0 [] i.code ∧
  returned i.code a s = out ∧ updates i.code a s = writes

theorem single {src : List Nat} {n : String} {i : Image}
    {legal : Values → Values → Prop}
    {f g : Values → Values → Assignments}
    (checked : Refines src n legal (fun a s out writes => out = f a s ∧ writes = g a s))
    (parse : units src = some [i]) (a s : Values) (ok : legal a s) :
    action src i a s (f a s) (g a s) := by
  obtain ⟨verified,is,j,actual,mem,_,spec⟩ := checked
  rw [parse] at actual
  have eq := Option.some.inj actual
  rw [← eq] at mem
  have same : j = i := by simpa using mem
  subst j
  exact ⟨verified,parse,((spec a s).1).mpr ok,(spec a s).2 ok⟩

def scalar (x : Int) : Values := fun i => if i = 0 then x else 0
def one (x : Int) : Assignments := [(0,x)]

/-- A witness records that each postcondition holds and the exact code
    computes all outputs and updates, including the previous, unused delta. -/
def stream (a b initial ans : Int) : Prop :=
  seeded (scalar 0) Delta.Definition0.expected.code ∧
  action Acquire.source Acquire.Definition0.expected (scalar initial) (scalar 0) (one initial) [] ∧
  action Delta.source Delta.Definition0.expected (scalar initial) (scalar 0)
    (one initial) (one initial) ∧
  action Acquire.source Acquire.Definition0.expected (scalar a) (scalar 0) (one a) [] ∧
  action Acquire.source Acquire.Definition0.expected (scalar b) (scalar 0) (one b) [] ∧
  action Delta.source Delta.Definition0.expected (scalar a) (commit (scalar 0) (one initial))
    (one (a-initial)) (one a) ∧
  action Delta.source Delta.Definition0.expected (scalar b) (commit (commit (scalar 0) (one initial)) (one a))
    (one (b-a)) (one b) ∧
  action Trend.source Trend.Definition0.expected (scalar (b-a)) (scalar 0) (one ans) []

theorem recorded (a b initial : Int) (ha : octet a) (hb : octet b) (hi : octet initial) :
    stream a b initial (classify (b-a)) := by
  have permitted : -255 ≤ b-a ∧ b-a ≤ 255 := by
    unfold octet at ha hb
    omega
  have start := single difference_spec Delta.expanded (scalar initial) (scalar 0)
    ⟨hi,show octet 0 by unfold octet; decide⟩
  change action _ _ _ _ [(0,initial - 0)] [(0,initial)] at start
  rw [Int.sub_zero] at start
  exact ⟨by decide +kernel,
    single acquire_spec Acquire.expanded (scalar initial) (scalar 0) hi,
    start,
    single acquire_spec Acquire.expanded (scalar a) (scalar 0) ha,
    single acquire_spec Acquire.expanded (scalar b) (scalar 0) hb,
    single difference_spec Delta.expanded (scalar a) (scalar initial) ⟨ha,hi⟩,
    single difference_spec Delta.expanded (scalar b) (commit (scalar initial) (one a)) ⟨hb,ha⟩,
    single trend_spec Trend.expanded (scalar (b-a)) (scalar 0) permitted⟩

/-- Latest arrivals fix the two generations. This executable example uses
    earliest acquisition and late consumption. The middle task reads twice.
    Nominal times uniquely label generations in this steady-state model. -/
def episode (trace : Int → Int) (ans : Int) : Prop :=
  Latest second send2 (atRead (tick 2)) (mid 2) ∧
  Latest first send1 (atRead (mid 2)) (current 2) ∧
  Latest first send1 (atRead (mid 2 - 750)) (earlier 2) ∧
  Latest first send1 (atRead (mid 2 - 1500)) 40 ∧
  (∀ t : Int, t - 3 + 28 ≤ t + Acquire.Definition0.expected.header.deadline ∧
    atRead t + 40 ≤ t + Delta.Definition0.expected.header.deadline ∧
    atRead t + 92 ≤ t + Trend.Definition0.expected.header.deadline) ∧
  let finish := atRead (tick 2) + 92
  let a := earlier 2 - 3
  let b := current 2 - 3
  finish - b = (Trend.Definition0.expected.header.fresh : Int) ∧ finish - a = 1978 ∧ finish - a > 1977 ∧
  stream (trace a) (trace b) (trace (40-3)) ans

def counter (z t : Int) : Int := if t = 537 then z else if t = 1537 then 128 else 15

theorem realization (z : Int) (ok : octet z) :
    episode (counter z) (classify (128-z)) := by
  have prev := latest_generation first 200 (by decide)
    (RouteCertificate.stable1 0).1.1 send1 arrivals.1 213 (arrivals.2.2.1 200)
  refine ⟨concrete.1,concrete.2.1,concrete.2.2.1,prev,?_,rfl,rfl,by decide,?_⟩
  · intro t
    change t - 3 + 28 ≤ t + 80 ∧ t + 13 + 40 ≤ t + 120 ∧ t + 13 + 92 ≤ t + 150
    omega
  · exact recorded z 128 15 ok (by unfold octet; decide) (by unfold octet; decide)

/-- Changing just the old byte can change the final classification. -/
theorem sensitive :
    (∀ t : Int, t ≠ 537 → counter 0 t = counter 255 t) ∧
    counter 0 537 ≠ counter 255 537 ∧
    episode (counter 0) 3 ∧ episode (counter 255) 2 := by
  exact ⟨by intro t h; simp [counter,h], by decide,
    realization 0 (by unfold octet; decide),realization 255 (by unfold octet; decide)⟩

#print axioms recorded
#print axioms realization
#print axioms sensitive
end SamplePath
