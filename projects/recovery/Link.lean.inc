/- Append after Receiver.lean.inc in the grouped sender/receiver proof.
   The receiver also has a standalone specification. -/
namespace Sender
open ClockwingFront ClockwingContract ClockwingIR ClockwingLower.Logic
open ClockwingFront.Functions
open GroupProof.Document1.LibraryProof
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
abbrev body := Definition0.Scan.program
def byte (n : Int) := 0 ≤ n ∧ n ≤ 255
def stable (s : Values) := 0 ≤ s 0 ∧ s 0 ≤ 1 ∧ byte (s 1) ∧ (s 0 = 1 → s 1 = 0)
def valid (a : Values) := byte (a 0) ∧ 0 ≤ a 4 ∧ a 4 ≤ 1
def args (value restart : Int) : Values := fun i =>
  if i = 0 then value else if i = 4 then restart else 0
def frame (start serial value : Int) : Assignments := [(0,1),(1,start),(2,serial),(6,value)]
def start (a s : Values) : Int := if s 0 = 1 ∨ a 4 = 1 then 1 else 0
def number (a s : Values) : Int := if start a s = 1 then 0 else s 1
def next (serial : Int) : Assignments := [(0,0),(1,(serial+1)%256)]

theorem admissible (a s : Values) : domain a s 0 [] body ↔ valid a ∧ stable s := by
  simp only [body,Definition0.Scan.program,domain,asks,true_and,and_true,valid,stable,
    byte,readReg,value,List.getD,Option.getD,List.getElem?_cons_zero,
    List.getElem?_cons_succ,Nat.reduceAdd,Nat.sub_zero,Nat.reduceSub,calculate]
  omega

private def truncated (n : Int) := min (max (n+1-truncDiv (n+1) 256*256) 0) 255
private def selected (flag n : Int) := if flag = 1 then 0 else n
theorem implementation (a s : Values) (ok : valid a ∧ stable s) :
    returned body a s = frame (start a s) (number a s) (a 0) ∧
    updates body a s = next (number a s) := by
  change frame (max (s 0) (a 4)) (selected (max (s 0) (a 4)) (s 1)) (a 0) = _ ∧
    [(0,0),(1,truncated (selected (max (s 0) (a 4)) (s 1)))] = _
  unfold valid stable byte at ok
  have d : max (s 0) (a 4) = start a s := by unfold start; split <;> omega
  rw [d]
  have nz : ¬ number a s + 1 < 0 := by unfold number; split <;> omega
  change _ ∧ [(0,0),(1,truncated (number a s))] = next (number a s)
  refine ⟨rfl,?_⟩
  have rem : truncated (number a s) = (number a s + 1) % 256 := by
    simp only [truncated,truncDiv,if_neg nz,show ¬ (256 : Int) < 0 by decide,if_false]
    omega
  rw [rem]
  rfl

theorem pair (x y : Int) (s : Values) (init : stable s) (hx : byte x) (hy : byte y) :
    returned body (args x 1) s = frame 1 0 x ∧
    updates body (args x 1) s = next 0 ∧
    returned body (args y 0) (commit s (next 0)) = frame 0 1 y ∧
    updates body (args y 0) (commit s (next 0)) = next 1 := by
  have a : valid (args x 1) := by simp [valid,args,hx]
  have b : valid (args y 0) := by simp [valid,args,hy]
  have c : stable (commit s (next 0)) := by
    change 0 ≤ (0:Int) ∧ (0:Int) ≤ 1 ∧ byte 1 ∧ ((0:Int) = 1 → (1:Int) = 0)
    unfold byte
    decide
  have u := implementation _ _ ⟨a,init⟩
  have v := implementation _ _ ⟨b,c⟩
  have t : start (args x 1) s = 1 := by simp [start,args]
  have r : number (args x 1) s = 0 := by simp [number,t]
  rw [t,r] at u
  exact ⟨u.1,u.2,v⟩

theorem emitted (x y : Int) (s : Values) (init : stable s) (hx : byte x) (hy : byte y) :
    Completed body s [args x 1,args y 0] [frame 1 0 x,frame 0 1 y] (commit (commit s (next 0)) (next 1)) := by
  have a : valid (args x 1) := by simp [valid,args,hx]
  have b : valid (args y 0) := by simp [valid,args,hy]
  have c : stable (commit s (next 0)) := by
    change 0 ≤ (0:Int) ∧ (0:Int) ≤ 1 ∧ byte 1 ∧ ((0:Int) = 1 → (1:Int) = 0)
    unfold byte
    decide
  have safe : ∀ a old, valid a → stable old →
      domain a old 0 [] body ∧ goals a old 0 [] body := by
    intro a old v stableOld
    have pre := (admissible a old).mpr ⟨v,stableOld⟩
    exact ⟨pre,included source verified _ expanded Definition0.expected (by simp) a old pre⟩
  obtain ⟨ap,ag⟩ := safe _ _ a init
  obtain ⟨bp,bg⟩ := safe _ _ b c
  obtain ⟨p,q,r,t⟩ := pair x y s init hx hy
  rw [← p,← r]
  apply Completed.call ap ag
  rw [q]
  apply Completed.call bp bg
  rw [t]
  exact Completed.done _
#print axioms emitted
end Sender

namespace RecoveryLink
set_option autoImplicit false

/-- All times are integral microseconds on a common reference. Offsets can
    change at each release. The reader samples at wake. A packet delivered
    exactly at that instant is visible. The mailbox keeps the greatest
    generation received, even if deliveries are out of order. -/
structure Window where
  period : Int
  sendClock : Int
  sendResponse : Int
  transportMin : Int
  transportMax : Int
  readClock : Int
  jitter : Int

def low (h : Window) := h.transportMin - h.sendClock
def high (h : Window) := h.sendClock + h.sendResponse + h.transportMax

def WellFormed (h : Window) : Prop :=
  0 < h.period ∧ 0 ≤ h.sendClock ∧ 0 ≤ h.sendResponse ∧
  0 ≤ h.transportMin ∧ h.transportMin ≤ h.transportMax ∧
  0 ≤ h.readClock ∧ 0 ≤ h.jitter

/-- 'now' and 'following' are delays relative to their own nominal
    releases. Delivery of 'now' is required. This is a timing criterion
    at the boundary, not a proof of availability. -/
def Separates (h : Window) (phase : Int) : Prop :=
  ∀ now following wake : Int, low h ≤ now → now ≤ high h →
    low h ≤ following → following ≤ high h →
    phase - h.readClock ≤ wake → wake ≤ phase + h.readClock + h.jitter →
    now ≤ wake ∧ wake < h.period + following

theorem exact (h : Window) (ok : WellFormed h) (phase : Int) :
    Separates h phase ↔ high h + h.readClock ≤ phase ∧
      phase < h.period + low h - h.readClock - h.jitter := by
  have order : low h ≤ high h := by unfold WellFormed at ok; unfold low high; omega
  unfold WellFormed at ok
  constructor
  · intro all
    have left := (all (high h) (low h) (phase - h.readClock) order (by omega)
      (by omega) order (by omega) (by omega)).1
    have right := (all (high h) (low h) (phase + h.readClock + h.jitter) order (by omega)
      (by omega) order (by omega) (by omega)).2
    omega
  · intro bounds now following wake a b c d e f
    omega

def Arrival (h : Window) (arrive : Int → Option Int) : Prop :=
  ∀ k t, arrive k = some t →
    k * h.period + low h ≤ t ∧ t ≤ k * h.period + high h

def Present (arrive : Int → Option Int) (k wake : Int) :=
  ∃ t, arrive k = some t ∧ t ≤ wake

def Latest (arrive : Int → Option Int) (k wake : Int) :=
  Present arrive k wake ∧ ∀ j, Present arrive j wake → j ≤ k

def Reads (h : Window) (phase k wake : Int) :=
  k * h.period + phase - h.readClock ≤ wake ∧
  wake ≤ k * h.period + phase + h.readClock + h.jitter

theorem deliver (h : Window) (ok : WellFormed h) (phase : Int) (sep : Separates h phase)
    (arrive : Int → Option Int) (wire : Arrival h arrive)
    (k wake : Int) (got : ∃ t, arrive k = some t) (read : Reads h phase k wake) :
    Latest arrive k wake := by
  obtain ⟨t,here⟩ := got
  have bd := wire _ _ here
  have lim := (exact h ok phase).mp sep
  unfold Reads at read
  refine ⟨⟨t,here,by omega⟩,?_⟩
  rintro j ⟨u,there,seen⟩
  have other := wire _ _ there
  by_cases earlier : j ≤ k
  · exact earlier
  have inc := Int.mul_le_mul_of_nonneg_right (show k + 1 ≤ j by omega)
    (Int.le_of_lt ok.1)
  rw [Int.add_mul,Int.one_mul] at inc
  omega

def exampleLink : Window := ⟨1000,5,134,0,100,5,10⟩
theorem well_formed : WellFormed exampleLink := by
  unfold WellFormed exampleLink
  decide

theorem interval (phase : Int) :
    Separates exampleLink phase ↔ 244 ≤ phase ∧ phase ≤ 979 := by
  rw [exact _ well_formed]
  simp only [low,high,exampleLink]
  omega

/-- Tightness of the lower edge and of the open upper edge. -/
theorem outside : ¬ Separates exampleLink 243 ∧ ¬ Separates exampleLink 980 := by
  rw [interval,interval]
  decide

/-- The selected release can drift by up to 5 µs in either direction.
    The local response includes the wake delay, so we add it only once. -/
theorem bounds (k disturbance txFirst txSecond rx publish : Int)
    (old : (k-1)*1000 + 244 - 5 ≤ disturbance)
    (a : k*1000 - 5 ≤ txFirst) (b : (k+1)*1000 - 5 ≤ txSecond)
    (tick : rx ≤ (k+1)*1000 + 244 + 5)
    (service : publish ≤ rx + 310) :
    publish - disturbance ≤ 2320 ∧ publish - txFirst ≤ 1564 ∧
    publish - txSecond ≤ 564 ∧ publish ≤ rx + 350 := by
  omega

#print axioms exact
#print axioms deliver
#print axioms interval
#print axioms outside
#print axioms bounds
end RecoveryLink

namespace RecoveryLink
open ClockwingFront ClockwingContract ClockwingIR ClockwingLower.Logic
open ClockwingFront.Functions
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

/-- The standalone receiver uses the local prices with phase 244.
    Bind both timing constants to independently parsed deployment images
    and to exactly the code used by the functional proofs. -/
def profile (phase : Nat) : Host := ⟨10,10,2,10,1536,phase,0,[]⟩
def priced (doc : List Nat) (program : List Instr) (phase response deadline : Nat) : Bool :=
  (ClockwingFront.read doc).any fun i =>
    Host.passes (profile phase) i &&
    decide (i.code = program ∧ i.header.activation = .periodic ∧
            i.header.period = 1000 ∧ i.header.deadline = deadline ∧
            (profile phase).jitter + Host.cost (profile phase) i = response)

theorem endpoints :
    priced GroupProof.Document1.LibraryProof.source Sender.body 0 134 150 = true ∧
    priced GroupProof.Document2.LibraryProof.source Receiver.body 244 310 350 = true := by
  constructor <;> decide +kernel

/-- The receiver's input image reads exactly the four fields of the
    corresponding successful sender result. -/
def packet (m n v : Int) : Values := fun i =>
  if i = 0 then 1 else if i = 1 then m else if i = 2 then n else if i = 6 then v else 0
def transfer (out : Assignments) (a : Values) : Prop :=
  out = [(0,a 0),(1,a 1),(2,a 2),(6,a 6)]

theorem received (x y : Int) (s : Values) (init : Receiver.stable s)
    (hx : Sender.byte x) (hy : Sender.byte y) :
    ∃ ys last, Completed Receiver.body s [packet 1 0 x,packet 0 1 y] ys last ∧
       ys = [[(0,1),(4,0),(5,0)], [(0,3),(4,1),(5,y-x)]] ∧ Receiver.stable last := by
  have a : Receiver.valid (packet 1 0 x) := by
    change 0 ≤ x ∧ x ≤ 255 at hx
    simp [Receiver.valid,Receiver.flag,Receiver.byte,packet,hx]
  have b : Receiver.valid (packet 0 1 y) := by
    change 0 ≤ y ∧ y ≤ 255 at hy
    simp [Receiver.valid,Receiver.flag,Receiver.byte,packet,hy]
  have input : ∀ p ∈ [packet 1 0 x,packet 0 1 y], Receiver.valid p := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro p (rfl|rfl) <;> assumption
  have c := Receiver.recovery (packet 1 0 x) (packet 0 1 y) s ⟨rfl,rfl⟩ b ⟨rfl,rfl,rfl⟩
  have start : Receiver.status (packet 1 0 x) s = 1 := rfl
  obtain ⟨ys,last,run,ok⟩ := histories Receiver.valid Receiver.stable Receiver.safe
    _ input s init
  refine ⟨_,_,run,?_,ok⟩
  rw [Receiver.history run, Receiver.replay,Receiver.replay,Receiver.replay,c.2,start]
  rfl

/-- A reliable two-packet suffix suffices even after any earlier loss.
    Other generations may be missing, early or out of order. Deliveries
    have intact fields, and the mailbox selects the newest source index.
    Real time runs from the disturbed receiver release, not its nominal
    label. Sample times are bounded below by the sender release. -/
theorem composed
    (tx rx : Values) (st : Sender.stable tx) (sr : Receiver.stable rx)
    (x y : Int) (hx : Sender.byte x) (hy : Sender.byte y)
    (arrive : Int → Option Int) (wire : Arrival exampleLink arrive)
    (k wakeA wakeB : Int) (first : ∃ t, arrive k = some t)
    (second : ∃ t, arrive (k+1) = some t)
    (readA : Reads exampleLink 244 k wakeA) (readB : Reads exampleLink 244 (k+1) wakeB)
    (disturbance txFirst txSecond tick publish : Int)
    (old : (k-1)*1000 + 244 - 5 ≤ disturbance)
    (a : k*1000 - 5 ≤ txFirst) (b : (k+1)*1000 - 5 ≤ txSecond)
    (release : tick ≤ (k+1)*1000 + 244 + 5)
    (service : publish ≤ tick + 310) :
    (priced GroupProof.Document1.LibraryProof.source Sender.body 0 134 150 = true ∧
     priced GroupProof.Document2.LibraryProof.source Receiver.body 244 310 350 = true) ∧
    Latest arrive k wakeA ∧ Latest arrive (k+1) wakeB ∧
    (∃ p q u v last₁ last₂,
      Completed Sender.body tx [Sender.args x 1,Sender.args y 0] [p,q] last₁ ∧
      transfer p u ∧ transfer q v ∧
      Completed Receiver.body rx [u,v] [[(0,1),(4,0),(5,0)],[(0,3),(4,1),(5,y-x)]] last₂ ∧
      Receiver.stable last₂) ∧
    publish - disturbance ≤ 2320 ∧ publish - txFirst ≤ 1564 ∧
    publish - txSecond ≤ 564 ∧ publish ≤ tick + 350 := by
  have sep := (interval 244).mpr (by decide)
  refine ⟨endpoints,deliver _ well_formed _ sep _ wire _ _ first readA,
    deliver _ well_formed _ sep _ wire _ _ second readB,?_,
    bounds k _ _ _ _ _ old a b release service⟩
  obtain ⟨ys,last,run,rfl,good⟩ := received x y rx sr hx hy
  exact ⟨_,_,packet 1 0 x,packet 0 1 y,_,last,Sender.emitted x y tx st hx hy,rfl,rfl,run,good⟩

#print axioms endpoints
#print axioms received
#print axioms composed
end RecoveryLink
