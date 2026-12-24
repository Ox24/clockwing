/- Specialize the direct WebAssembly scan contract to the diagnostic
   controller. The adapter that packs the five output bytes into physical
   bits, as well as real device timing, is a separate boundary. -/
import Clockwing.Service
import Labels
set_option autoImplicit false

namespace ClockwingRank
open ClockwingTrace ClockwingLower
open ClockwingLabels

abbrev Cells := Int × Int × Int
abbrev Bits := Nat × Nat × Nat
abbrev Pins := Nat × Nat × Bits
abbrev Reading := Bool × Bool × Bool
abbrev Count := Bool → Nat
abbrev Symbol := Bool × Fin 7

def cells (c : Core) : Cells := ((c.state 0).toInt,(c.state 1).toInt,(c.state 2).toInt)
def pins (c : Core) : Pins :=
  ((c.output 0).toNat,(c.output 1).toNat,
    (c.output 2).toNat,(c.output 3).toNat,(c.output 4).toNat)

def numberOf (b : Bool) : Int := if b then 1 else 0
def sensor (img : Image) (r : Reading) : Prop :=
  (decode (toRaw img) 0 true).toInt = numberOf r.1 ∧
  (decode (toRaw img) 1 true).toInt = numberOf r.2.1 ∧
  (decode (toRaw img) 2 true).toInt = numberOf r.2.2

def cell (x : Int) := (BitVec.ofInt 32 x).toInt
def pin (x : Int) := (lo ((lo (BitVec.ofInt 32 x)).zeroExtend 32)).toNat

/-- Write and read the diagnostic field as three separate logical
    bits. The right side deliberately imports no compiler expressions. -/
def splitBits (n : Nat) : Bits := (n % 2, n / 2 % 2, n / 4)

def digits (n : Int) : Bits :=
  let half := ClockwingIR.truncDiv n 2
  let top := ClockwingIR.truncDiv half 2
  (pin (if n ≠ 2*half then 1 else 0),
   pin (if half ≠ 2*top then 1 else 0),
   pin (if top = 1 then 1 else 0))

def bump7 (n : Int) : Int := if (if n = 6 then (1:Int) else 0) = 1 then 0 else min 6 (n+1)

def updateCells (good cmd on off : Int) : Cells × Pins :=
  let label := if cmd = 1 then on else off
  ((cell good,cell (if cmd = 1 then bump7 label else on),
              cell (if cmd = 1 then off else bump7 label)),
    (pin cmd,pin (1-cmd),digits label))

def formula (u : Snapshot) : Cells × Pins :=
  let prev := cells u.old
  let d := fun k => (decode (toRaw u.input) k true).toInt
  let good := min (min (d 0) (d 1)) (1-d 2)
  updateCells good (min prev.1 good) prev.2.1 prev.2.2

def view (c : Core) := (cells c,pins c)
def fallback : Cells × Pins := ((0,0,0),(0,1,1,1,1))

/-- The instance must discharge both equalities by conversion on its
    very own concrete instructions and target lists. -/
def Implements (p : Plan) : Prop :=
  (∀ u, view (commit (Logic.desired p u blank) true u.old p.targets) = formula u) ∧
  (∀ c, view (commit blank false c p.targets) = fallback)

def ready (r : Reading) := r.1 && r.2.1 && !r.2.2
def on (prev : Bool) (r : Reading) := prev && ready r
def slot (k : Nat) := tag (q:=7) (by decide) k
def stateOf (prev : Bool) (n : Count) : Cells :=
  (numberOf prev,(slot (n true)).val,(slot (n false)).val)
def outputs (s : Symbol) : Pins :=
  (if s.1 then 1 else 0,if s.1 then 0 else 1,splitBits s.2.val)

theorem encoded : ∀ a : Fin 7,
    digits a.val = splitBits a.val ∧ cell a.val = a.val ∧ cell (bump7 a.val) = (slot (a.val+1)).val := by
  decide

theorem triple : ∀ r : Reading, ∀ prev : Bool,
    let g := min (min (numberOf r.1) (numberOf r.2.1)) (1-numberOf r.2.2)
    g = numberOf (ready r) ∧ min (numberOf prev) g = numberOf (on prev r) := by
  rintro ⟨d,r,b⟩ p
  cases d <;> cases r <;> cases b <;> cases p <;> exact ⟨rfl,rfl⟩

theorem next_slot (n : Nat) : slot ((slot n).val+1) = slot (n+1) := by
  simp [slot,tag,Nat.mod_add_mod]

theorem advances (b cmd : Bool) (n : Count) :
    updateCells (numberOf b) (numberOf cmd) (slot (n true)).val (slot (n false)).val =
      (stateOf b (tick n cmd),outputs (cmd,slot (n cmd))) := by
  have one (k : Nat) : cell (bump7 (slot k).val) = (slot (k+1)).val := by
    rw [(encoded (slot k)).2.2,next_slot]
  have two (k : Nat) : cell (slot k).val = (slot k).val := (encoded (slot k)).2.1
  have three (k : Nat) : digits (slot k).val = splitBits (slot k).val := (encoded (slot k)).1
  cases b <;> cases cmd <;>
    simp [updateCells,stateOf,outputs,tick,numberOf,one,two,three] <;> decide

theorem accepted (u : Snapshot) (r : Reading) (prev : Bool) (n : Count)
    (sample : sensor u.input r) (mem : cells u.old = stateOf prev n) :
    formula u = (stateOf (ready r) (tick n (on prev r)),
      outputs (on prev r,slot (n (on prev r)))) := by
  simp only [formula,mem,stateOf,sample.1,sample.2.1,sample.2.2]
  obtain ⟨eq,a⟩ := triple r prev
  rw [a,eq]
  exact advances _ _ n

def bit (w : Word) : Prop := 0 ≤ w.toInt ∧ w.toInt ≤ 1

def AcceptsBits (p : Plan) : Prop :=
  ∀ u : Snapshot,
    bit (decode (toRaw u.input) 0 true) →
    bit (decode (toRaw u.input) 1 true) →
    bit (decode (toRaw u.input) 2 true) →
    bit (u.old.state 0) →
    (0 ≤ (u.old.state 1).toInt ∧ (u.old.state 1).toInt ≤ 6) →
    (0 ≤ (u.old.state 2).toInt ∧ (u.old.state 2).toInt ≤ 6) →
    Logic.Domain p u

def Profile (p : Plan) := p.limit.clocked = false ∧ Logic.Window p.limit 20 223 96

def stamp (k : Word) : Stamp := ⟨k,k,1,223,20⟩

def staged (p : Plan) (c : Core) (img : Image) (k : Word) :=
  prepare p blank ⟨c,img,stamp k⟩

def complete (p : Plan) (c : Core) (img : Image) (k : Word) :=
  let work := staged p c img k
  let v := verdict p.limit work 96
  commit work (v == 0) c p.targets

theorem bool_bound (b : Bool) : 0 ≤ numberOf b ∧ numberOf b ≤ 1 := by cases b <;> decide

theorem stamp_ok (p : Plan) (permits : AcceptsBits p) (profile : Profile p)
    (u : Snapshot) (prev : Bool) (n : Count) (r : Reading) (k : Word)
    (obs : sensor u.input r) (mem : cells u.old = stateOf prev n) (given : u.stamp = stamp k) :
    Logic.Healthy p u ∧ Logic.Domain p u ∧ Logic.Window p.limit u.stamp.start u.stamp.age 96 := by
  refine ⟨?_,?_,?_⟩
  · simp [Logic.Healthy,profile.1,given,stamp]
  · have limit (i : Nat) : 0 ≤ ((slot i).val : Int) ∧ ((slot i).val : Int) ≤ 6 := by
      have := (slot i).isLt
      omega
    obtain ⟨a,b,c⟩ := obs
    simp only [cells,stateOf,Prod.mk.injEq] at mem
    apply permits u
    · rw [bit,a]; exact bool_bound _
    · rw [bit,b]; exact bool_bound _
    · rw [bit,c]; exact bool_bound _
    · rw [bit,mem.1]; exact bool_bound _
    · rw [mem.2.1]; exact limit _
    · rw [mem.2.2]; exact limit _
  · rw [given]
    exact profile.2

theorem series_step (p : Plan) (matchesCode : Implements p) (ok : Logic.Verified p)
    (permits : AcceptsBits p) (profile : Profile p)
    (c : Core) (img : Image) (k : Word) (r : Reading) (prev : Bool) (n : Count)
    (obs : sensor img r) (mem : cells c = stateOf prev n) (inv : Logic.InRange p c) :
    let out := complete p c img k
    verdict p.limit (staged p c img k) 96 = 0 ∧ Logic.InRange p out ∧
    view out = (stateOf (ready r) (tick n (on prev r)), outputs (on prev r,slot (n (on prev r)))) := by
  let u : Snapshot := ⟨c,img,stamp k⟩
  have good := Logic.transaction p ok u 96 inv
  have pass := good.2.1.mpr (stamp_ok p permits profile u prev n r k obs mem rfl)
  have response := (good.2.2.1 pass).2
  exact ⟨pass,good.1,(congrArg view response).trans
    ((matchesCode.1 u).trans (accepted u r prev n obs mem))⟩

theorem reset (p : Plan) (matchesCode : Implements p) (u : Snapshot) (x v : Word)
    (out : Core) (ok : Logic.Good p u x out v) (bad : v ≠ 0) :
    view out = fallback := by
  rw [ok.2.2.2 bad]
  exact matchesCode.2 _

/-- Issue one complete transaction and read back all five logical output
    bytes. The local host supplies its job tag. The controller does not
    read a clock or infer sequence continuity internally. -/
def put (i : Word) (b : Bool) : Call := .access (.put i (flag b))
def get (i : Word) : Call := .access (.get i)

def scans (k : Word) : List Reading → List Call
  | [] => []
  | r :: rs =>
    put 0 r.1 :: put 1 r.2.1 :: put 2 r.2.2 :: .prepare (stamp k) :: .finish 96 ::
    get 0 :: get 1 :: get 2 :: get 3 :: get 4 :: scans (k+1) rs

def load (img : Image) (r : Reading) : Image :=
  fun i => if i.val = 2 then BitVec.ofNat 8 (flag r.2.2).toNat
    else if i.val = 1 then BitVec.ofNat 8 (flag r.2.1).toNat
    else if i.val = 0 then BitVec.ofNat 8 (flag r.1).toNat else img i

theorem loaded (img : Image) (r : Reading) : sensor (load img r) r := by
  obtain ⟨d,readyBit,b⟩ := r
  cases d <;> cases readyBit <;> cases b <;> exact ⟨rfl,rfl,rfl⟩

def reports (code : Word) (c : Core) (rest : List Int) : List Int :=
  0 :: 0 :: 0 :: 0 :: code.toNat :: (c.output 0).toNat :: (c.output 1).toNat ::
    (c.output 2).toNat :: (c.output 3).toNat :: (c.output 4).toNat :: rest

/-- Decode the actual i32 replies. A failing write, begin or finish
    terminates the trace. The theorem below implies all frames return. -/
def readback : List Value → List Pins
  | .i d :: .i a :: .i b :: .i start :: .i stop ::
      .i x :: .i y :: .i l :: .i m :: .i h :: tail =>
    if d=0 ∧ a=0 ∧ b=0 ∧ start=0 ∧ stop=0 then
      (x.toNat,y.toNat,l.toNat,m.toNat,h.toNat) :: readback tail else []
  | _ => []

theorem read_after (k : Word) (r : Reading) (rs : List Reading) (c : Core) (rest : List Int) :
    readback (answers (scans k (r::rs)) (reports 0 c rest)) =
      pins c :: readback (answers (scans (k+1) rs) rest) := by
  have byte (x : Byte) : (BitVec.ofInt 32 (Int.ofNat x.toNat)).toNat = x.toNat := by
    change x.toNat % 2^32 = x.toNat
    apply Nat.mod_eq_of_lt
    have := x.isLt
    omega
  let val := fun i : Fin 128 => (BitVec.ofInt 32 (Int.ofNat (c.output i).toNat)).toNat
  change (val 0,val 1,val 2,val 3,val 4) :: _ = _
  simp only [val,byte,pins,answers]

theorem replies (p : Plan) (c : Core) (img : Image) (k : Word) (r : Reading) (rs : List Reading) :
    let data := load img r
    let out := complete p c data k
    let v := verdict p.limit (staged p c data k) 96
    (ClockwingTrace.runSpec (reference p) ⟨c,img,none⟩ (scans k (r::rs))).2 =
      reports v out (ClockwingTrace.runSpec (reference p) ⟨out,data,none⟩ (scans (k+1) rs)).2 := by
  obtain ⟨d,a,b⟩ := r
  cases d <;> cases a <;> cases b <;> rfl

def commands (prev : Bool) : List Reading → List Bool
  | [] => []
  | r :: rs => on prev r :: commands (ready r) rs

def code (n : Count) (cmd : List Bool) : List Symbol := ranked (q:=7) (by decide) n cmd

theorem playback (p : Plan) (matchCode : Implements p) (ok : Logic.Verified p)
    (admit : AcceptsBits p) (profile : Profile p) (c : Core) (img : Image) (k : Word)
    (prev : Bool) (n : Count) (rs : List Reading) (mem : cells c = stateOf prev n)
    (inv : Logic.InRange p c) :
    readback (answers (scans k rs) (ClockwingTrace.runSpec (reference p) ⟨c,img,none⟩ (scans k rs)).2) =
      (code n (commands prev rs)).map outputs := by
  induction rs generalizing c img k prev n with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨status,safe,frame⟩ := series_step p matchCode ok admit profile c (load img r) k
      r prev n (loaded _ _) mem inv
    obtain ⟨next,cmd⟩ := Prod.mk.inj frame
    rw [replies,status,read_after,cmd,ih _ _ _ _ _ next safe]
    rfl

def startSymbol : Symbol := (false,slot 0)
def following (r : Reading) (rs : List Reading) :=
  code (tick (fun _ => 0) false) (commands (ready r) rs)

def BestLabels (r : Reading) (rs : List Reading) : Prop :=
  ∀ (old : Symbol) (others : List Symbol), old.1 = false →
    others.map Prod.fst = commands (ready r) rs →
    (ClockwingLabels.all old others).length ≤ (ClockwingLabels.all startSymbol (following r rs)).length

theorem maximal (r : Reading) (rs : List Reading) : BestLabels r rs := by
  intro old others first sameCmd
  have bound := optimal (by decide : 0 < 7) old others
  rw [first,sameCmd] at bound
  exact bound

/-- Extract the observed five bytes per job directly from the raw call
    answers of the supplied file. The first command is inhibiting. Count
    histories assuming this initial symbol reaches the register and each
    later symbol is either delivered or lost in its own slot. -/
def Tracks (p : Plan) (file : List Nat) : Prop :=
  ∃ b, Decode.read file = some b ∧
    (∀ u x v out, Logic.Good p u x out v → v ≠ 0 → view out = fallback) ∧
    ∀ k r rs, ∃ mem replies,
      runRaw b (instantiate b) (scans k (r::rs)) = some (mem,replies) ∧
      readback replies = (startSymbol :: following r rs).map outputs ∧ BestLabels r rs

theorem tracks (p : Plan) (file : List Nat) (peak : Int) (matchCode : Implements p)
    (ok : Logic.Verified p) (admit : AcceptsBits p) (profile : Profile p)
    (artifact : Certified p file peak) : Tracks p file := by
  obtain ⟨_,b,read,refines,_⟩ := artifact
  refine ⟨b,read,fun u x v out => reset p matchCode u x v out,?_⟩
  intro k r rs
  obtain ⟨m,ran,_⟩ := refines.2 (scans k (r::rs))
  refine ⟨pack m p.table,_,ran,?_,maximal r rs⟩
  have mem : cells (initial p) = stateOf false (fun _ => 0) :=
    congrArg Prod.fst (matchCode.2 ⟨fun _ => 0,fun _ => 0⟩)
  have link := playback p matchCode ok admit profile (initial p) (fun _ => 0) k false
    (fun _ => 0) (r::rs) mem (Logic.reset_range p ok _)
  exact link

#print axioms encoded
#print axioms advances
#print axioms series_step
#print axioms reset
#print axioms playback
#print axioms maximal
#print axioms tracks

end ClockwingRank
