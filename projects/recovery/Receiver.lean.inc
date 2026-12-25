/- The decision rule below works directly on serial numbers. It has no
   dependency on the program's order of tests or the intermediate registers. -/
namespace Receiver
open ClockwingFront ClockwingContract ClockwingIR ClockwingLower.Logic LibraryProof
open ClockwingFront.Functions
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

abbrev body := Definition2.Scan.program
def byte (x : Int) := 0 ≤ x ∧ x ≤ 255
def flag (x : Int) := 0 ≤ x ∧ x ≤ 1
def valid (a : Values) := flag (a 0) ∧ flag (a 1) ∧ byte (a 2) ∧ byte (a 6)
def stable (s : Values) := flag (s 0) ∧ flag (s 1) ∧ byte (s 2) ∧
  flag (s 3) ∧ byte (s 4) ∧ (s 0 = 1 → s 1 = 1)
def legal (a s : Values) := valid a ∧ stable s

/-- Order is defined only inside the open half range. -/
def serial (d : Int) : Int :=
  if d = 0 then 5 else if d = 1 then 3 else if d < 128 then 4
  else if d = 128 then 7 else 6

def status (a s : Values) : Int :=
  if a 0 = 0 then 0 else if a 1 = 1 then 1 else if s 0 = 1 then 8
  else if s 1 = 0 then 2 else serial ((a 2 - s 2) % 256)

def accepted (q : Int) : Prop := 1 ≤ q ∧ q ≤ 4
instance (q : Int) : Decidable (accepted q) := by unfold accepted; infer_instance

def answer (q : Int) (a s : Values) : Assignments :=
  if q = 3 ∧ s 3 = 1 then [(0,q), (4,1), (5,a 6 - s 4)]
  else [(0,q), (4,0), (5,0)]

def store (q : Int) (a s : Values) : Assignments :=
  if accepted q then [(3,1), (4,a 6), (0,0), (1,1), (2,a 2)]
  else [(3,0), (4,0), (0,if q = 7 then 1 else s 0), (1,s 1), (2,s 2)]

def specification (a s : Values) (out next : Assignments) :=
  out = answer (status a s) a s ∧ next = store (status a s) a s

theorem admissible (a s : Values) : domain a s 0 [] body ↔ legal a s := by
  simp only [body,Definition2.Scan.program,domain,asks,true_and,and_true,legal,
    valid,stable,byte,flag,readReg,value,List.getD,Option.getD,List.getElem?_cons_zero,
    List.getElem?_cons_succ,Nat.reduceAdd,Nat.sub_zero,Nat.reduceSub,calculate]
  omega

private def rem8 (x : Int) :=
  min (max (x - truncDiv x 256 * 256) 0) 255
private def decoded (x : Int) : Int :=
  if (if x = 0 then (1:Int) else 0) = 1 then 5
  else if (if max x 1 = 1 then (1:Int) else 0) = 1 then 3
  else if (if max (max x 1) 2 < 128 then (1:Int) else 0) = 1 then 4
  else if (if max (max (max x 1) 2) 128 = 128 then (1:Int) else 0) = 1 then 7
  else 6
private def classified (a s : Values) : Int :=
  if 1 - a 0 = 1 then 0 else if a 1 = 1 then 1 else if s 0 = 1 then 8
  else if 1 - s 1 = 1 then 2 else decoded (rem8 (256 + a 2 - s 2))

theorem classification (a s : Values) (ok : legal a s) : classified a s = status a s := by
  unfold legal valid stable byte flag at ok
  have rem : rem8 (256 + a 2 - s 2) = (a 2 - s 2) % 256 := by
    have xpos : ¬ 256 + a 2 - s 2 < 0 := by omega
    simp only [rem8,truncDiv,if_neg xpos,show ¬ (256 : Int) < 0 by decide,if_false]
    omega
  unfold classified status
  simp only [rem,show 1 - a 0 = 1 ↔ a 0 = 0 by omega,show 1 - s 1 = 1 ↔ s 1 = 0 by omega]
  have dec : ∀ x, byte x → decoded x = serial x := by
    intro x h
    unfold byte at h
    unfold decoded serial
    repeat' first | omega | split
  rw [dec _ (by unfold byte; omega)]

private def eqWord (x y : Int) := if x = y then (1:Int) else 0
private def keep (q : Int) :=
  max (max (max (eqWord q 1) (eqWord q 2)) (eqWord q 3)) (eqWord q 4)
private def selected (q old : Int) :=
  if (if q ≠ 3 then (1:Int) else 0) = 1 then 0 else old
private def words (q : Int) (a s : Values) : Assignments :=
  [(0,q),(4,if 1 - keep q = 1 then 0 else if selected q (s 3) = 1 then 1 else 0),
   (5,if 1 - keep q = 1 then 0 else if selected q (s 3) = 1 then a 6 - selected q (s 4) else 0)]
private def writes (q : Int) (a s : Values) : Assignments :=
  [(3,if keep q = 1 then 1 else 0),(4,if keep q = 1 then a 6 else 0),
   (0,if eqWord q 7 = 1 then 1 else if keep q = 1 then 0 else s 0),
   (1,if keep q = 1 then 1 else s 1),(2,if keep q = 1 then a 2 else s 2)]

theorem implementation (a s : Values) (ok : legal a s) :
    specification a s (returned body a s) (updates body a s) := by
  change words (classified a s) a s = answer (status a s) a s ∧
    writes (classified a s) a s = store (status a s) a s
  rw [classification a s ok]
  generalize status a s = q
  have bounded : keep q = if accepted q then 1 else 0 := by
    unfold keep eqWord accepted
    repeat' first | omega | split
  unfold words writes answer store
  rw [bounded]
  by_cases h : q = 3
  · subst q
    by_cases validOld : s 3 = 1 <;> simp [selected,eqWord,accepted,validOld]
  · have nz : selected q (s 3) = 0 := by simp [selected,h]
    by_cases k : accepted q
    · have h7 : q ≠ 7 := by unfold accepted at k; omega
      simp [nz,h,k,eqWord,h7]
    · by_cases h7 : q = 7
      · subst q; simp [eqWord,accepted,selected]
      · simp [nz,h,k,eqWord,h7]

def next (a s : Values) := commit s (store (status a s) a s)
def publication (out : Assignments) := out[1]? = some (4,1)
def consecutive (a b : Values) :=
  b 0 = 1 ∧ b 1 = 0 ∧ (b 2 - a 2) % 256 = 1

theorem has_value (q : Int) (a s : Values) :
    publication (answer q a s) ↔ q = 3 ∧ s 3 = 1 := by
  unfold answer
  split <;> simp_all [publication]

theorem ready (a s : Values) : next a s 3 = 1 ↔ accepted (status a s) := by
  unfold next store
  split
  · exact iff_of_true rfl ‹_›
  · exact iff_of_false (show ¬ (0:Int) = 1 by decide) ‹_›

theorem anchor (a s : Values) (take : accepted (status a s)) :
    next a s 0 = 0 ∧ next a s 1 = 1 ∧ next a s 2 = a 2 ∧ next a s 4 = a 6 := by
  unfold next store
  rw [if_pos take]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem keeps (a s : Values) (va : valid a) (ss : stable s) : stable (next a s) := by
  have off : flag 0 := by unfold flag; decide
  have on_ : flag 1 := by unfold flag; decide
  have zero : byte 0 := by unfold byte; decide
  unfold next store
  split
  · exact ⟨off,on_,va.2.2.1,on_,va.2.2.2,by intro; rfl⟩
  · refine ⟨?_,ss.2.1,ss.2.2.1,off,zero,?_⟩
    · change flag (if status a s = 7 then 1 else s 0)
      split
      · exact on_
      · exact ss.1
    · change (if status a s = 7 then 1 else s 0) = 1 → s 1 = 1
      split
      · rename_i h
        unfold status at h
        have := ss.2.1
        unfold flag at this
        repeat' first | omega | split at h
      · exact ss.2.2.2.2.2

theorem adjacency (a b s : Values) (validB : valid b) (take : accepted (status a s)) :
    status b (next a s) = 3 ↔ consecutive a b := by
  obtain ⟨held,seen,seq,_⟩ := anchor a s take
  have ser : ∀ d, serial d = 3 ↔ d = 1 := by
    intro d
    unfold serial
    repeat' first | omega | split
  unfold status consecutive
  rw [held,seen,seq]
  unfold valid flag at validB
  simp only [show (0:Int) ≠ 1 by decide, show (1:Int) ≠ 0 by decide, if_false]
  split <;> try omega
  split <;> try omega
  rw [ser]
  omega

/-- All states, including unreachable ones. An observation can carry a
    value exactly when the preceding observation supplied a usable sample
    and the new packet is its successor in the same epoch. -/
theorem first_publication (a b s : Values) (ok : valid b) :
    publication (answer (status b (next a s)) b (next a s)) ↔
      accepted (status a s) ∧ consecutive a b := by
  rw [has_value,ready]
  constructor
  · rintro ⟨code,take⟩
    exact ⟨take,(adjacency a b s ok take).mp code⟩
  · rintro ⟨take,c⟩
    exact ⟨(adjacency a b s ok take).mpr c,take⟩

theorem first_difference (a b s : Values) (ok : valid b)
    (take : accepted (status a s)) (c : consecutive a b) :
    answer (status b (next a s)) b (next a s) = [(0,3),(4,1),(5,b 6 - a 6)] := by
  have data := (anchor a s take).2.2.2
  rw [(adjacency a b s ok take).mpr c]
  simp [answer,(ready a s).mpr take,data]

/-- At the antipode, no ordering decision is possible. Only a present,
    trusted epoch boundary can resume delivery after entering the hold. -/
theorem hold (a s : Values) (held : s 0 = 1) (noStart : a 0 = 0 ∨ a 1 ≠ 1) :
    next a s 0 = 1 ∧ ¬ publication (answer (status a s) a s) := by
  have q : status a s = 0 ∨ status a s = 8 := by
    unfold status
    rw [held]
    repeat' first | omega | split
  rw [has_value]
  unfold next
  rcases q with h|h <;> rw [h] <;> simp [store,accepted] <;> exact held

theorem ambiguous (a s : Values) (q : status a s = 7) :
    next a s 0 = 1 ∧ next a s 3 = 0 := by
  unfold next
  rw [q]
  simp [store,accepted]
  exact ⟨rfl,rfl⟩

/-- The semantics of an entire successful request history. -/
def replay (s : Values) : List Values → List Assignments
  | [] => []
  | a::xs => answer (status a s) a s :: replay (next a s) xs

theorem history {s last : Values} {xs : List Values} {ys : List Assignments}
    (run : Completed body s xs ys last) : ys = replay s xs := by
  induction run with
  | done => rfl
  | @call a old _ _ _ pre _ _ ih =>
    obtain ⟨out,change⟩ := implementation a old ((admissible a old).mp pre)
    rw [out,ih,change]
    rfl

/-- A handoff that is refused before commit causes a full reset. No first
    call from the seed can emit a delta. -/
def cold : Values := fun _ => 0
theorem no_first_result (a : Values) :
    ¬ publication (answer (status a cold) a cold) := by
  rw [has_value]
  simp [cold]

theorem recovery (a b s : Values) (mark : a 0 = 1 ∧ a 1 = 1)
    (ok : valid b) (c : consecutive a b) :
    ¬ publication (answer (status a s) a s) ∧
    answer (status b (next a s)) b (next a s) = [(0,3),(4,1),(5,b 6 - a 6)] := by
  have started : status a s = 1 := by simp [status,mark.1,mark.2]
  constructor
  · simp [has_value,started]
  · apply first_difference a b s ok _ c
    rw [started]
    unfold accepted; decide

/-- At the next handoff the first post-reset result is independent of
    every earlier sample and status, provided a successor actually arrives. -/
theorem first_after_fault (a b : Values) (sample : a 0 = 1)
    (ok : valid b) (c : consecutive a b) :
    answer (status b (next a cold)) b (next a cold) = [(0,3),(4,1),(5,b 6 - a 6)] := by
  apply first_difference a b cold ok _ c
  simp [status,sample,cold,accepted]
  split <;> decide

/-- Assume the epoch marker is processed on the next release and a
    successor on the one after that. A deadline alone supplies neither
    assumption. Time is measured in microseconds from the disturbed release. -/
theorem two_periods (a b s : Values) (mark : a 0 = 1 ∧ a 1 = 1)
    (ok : valid b) (c : consecutive a b)
    (disturbed nextRelease handoff : Nat)
    (periods : nextRelease = disturbed + 2 * 1000)
    (deadline : handoff ≤ nextRelease + 350) :
    answer (status b (next a s)) b (next a s) = [(0,3),(4,1),(5,b 6 - a 6)] ∧
    handoff ≤ disturbed + 2350 := by
  exact ⟨(recovery a b s mark ok c).2,by omega⟩

/-- The progress assumption concerns the original generation numbers,
    not just two bytes observed on the wire. Without it, whole counter
    revolutions are indistinguishable. -/
theorem generations (a b s : Values) (ok : valid b)
    (previous current : Int) (ea : a 2 = previous % 256) (eb : b 2 = current % 256)
    (progress : -128 < current - previous ∧ current - previous < 128) :
    publication (answer (status b (next a s)) b (next a s)) ↔
      accepted (status a s) ∧ b 0 = 1 ∧ b 1 = 0 ∧ current = previous + 1 := by
  rw [first_publication a b s ok]
  unfold consecutive
  have order : (b 2 - a 2) % 256 = 1 ↔ current = previous + 1 := by omega
  rw [order]

theorem aliases (n : Int) : (n+257)%256 = (n+1)%256 ∧ n+257 ≠ n+1 := by omega

theorem no_bound (s : Values) (held : s 0 = 1) (xs : List Values)
    (absent : ∀ a ∈ xs, a 0 = 0 ∨ a 1 ≠ 1) :
    ∀ result ∈ replay s xs, ¬ publication result := by
  induction xs generalizing s with
  | nil => simp [replay]
  | cons a xs ih =>
    obtain ⟨nextHeld,silent⟩ := hold a s held (absent a (by simp))
    intro result mem
    rw [replay,List.mem_cons] at mem
    rcases mem with rfl | later
    · exact silent
    · exact ih _ nextHeld (fun b h => absent b (by simp [h])) result later

#print axioms generations
#print axioms aliases
#print axioms no_bound

theorem safe : ∀ a old, valid a → stable old →
    domain a old 0 [] body ∧ goals a old 0 [] body ∧
      stable (commit old (updates body a old)) := by
  intro a old v stableOld
  have pre := (admissible a old).mpr ⟨v,stableOld⟩
  refine ⟨pre,included source verified _ expanded Definition2.expected (by simp) a old pre,?_⟩
  rw [(implementation a old ⟨v,stableOld⟩).2]
  exact keeps a old v stableOld

theorem exact_source : Refines source "receive" legal specification := by
  apply refines verified expanded Definition2.expected (by simp) (by decide +kernel)
  · exact admissible
  · exact implementation

theorem every_history :
    ClockwingState.Certified source ∧
    ∃ images i, units source = some images ∧ i ∈ images ∧
      i.header.name = key "receive" ∧ seeded cold i.code ∧
      ∀ seed, seeded seed i.code → ∀ xs : List Values, (∀ a ∈ xs, valid a) →
        ∃ last, Completed i.code seed xs (replay seed xs) last ∧ stable last := by
  refine ⟨invariants,_,Definition2.expected,expanded,by simp,by decide +kernel,
    by decide +kernel,?_⟩
  intro seed init xs h
  change seeded seed body at init
  simp only [body,Definition2.Scan.program,seeded,and_true] at init
  have inv : stable seed := by
    unfold stable byte flag
    omega
  obtain ⟨ys,s,run,ok⟩ := histories valid stable safe xs h seed inv
  rw [history run] at run
  exact ⟨s,run,ok⟩

#print axioms exact_source
#print axioms first_publication
#print axioms first_difference
#print axioms hold
#print axioms ambiguous
#print axioms first_after_fault
#print axioms two_periods
#print axioms every_history
end Receiver
