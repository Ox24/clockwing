/- A deployment is a manifest, an ordered list of actual source, host and
   WebAssembly byte strings, and nanosecond reservations. File access is
   external. The checker ties each path label to exactly one list position. -/
import Clockwing.Origin
import Clockwing.Dispatch
import Lane
set_option autoImplicit false
namespace ClockwingSystem
open ClockwingFront ClockwingDispatch ClockwingLane ClockwingSupply
open ClockwingLower.Transfer

abbrev Bytes := List Nat
abbrev Names := Bytes × Bytes

structure Config where
  target : ClockwingDispatch.Target
  memory : Nat
  tasks : List Names
deriving DecidableEq

def load (src : Bytes) : Option Config := do
  guard (src.length ≤ 16384)
  let [s,n,l,b] :: [g,k,h,a,t,z] :: [m,capacity] :: lines ←
    Host.words false [] [] [] src | none
  guard (packWord s == key "supply" && packWord l == key "loss" &&
    packWord g == key "opcode" && packWord h == key "entry" && packWord t == key "exit" &&
    packWord m == key "memory")
  guard (0 < lines.length && lines.length ≤ 8)
  let tasks ← lines.mapM fun row => do
    let [r,source,profile] := row | none
    guard (packWord r == key "run")
    return (source,profile)
  return ⟨⟨← Host.decimal n, ← Host.decimal b, ← Host.decimal k,
            ← Host.decimal a, ← Host.decimal z⟩,← Host.decimal capacity,tasks⟩

structure Entry where
  names : Names
  source : Bytes
  profile : Bytes
  guest : Bytes
  slot : Slot
  caps : Caps

/-- At the quantified CPU demand, reducing the active part of the slot by
    one nanosecond invalidates a universal supply guarantee. This makes no
    assertion about which operation prices real hardware can attain. -/
def Boundary (m : ClockwingDispatch.Target) (p : ClockwingLower.Plan)
    (c : Caps) (r : Nat) : Prop :=
  (∀ s : Curve, Provides s m.width m.loss → ∀ t,
    ∃ d, d ≤ r-jitter p ∧ Completes s t (m.both c) d) ∧
  ¬ (∀ s : Curve, Provides s m.width m.loss → ∀ t,
    ∃ d, d ≤ r-jitter p-1 ∧ Completes s t (m.both c) d)

def Ready (m : ClockwingDispatch.Target) (e : Entry) : Prop :=
  Delivered e.source e.profile e.guest e.caps ∧
  ∃ (i : Image) (h : Host) (b : ClockwingLower.Module),
    let p := build i h
    read e.source = some i ∧ Host.read e.profile = some h ∧
    ClockwingLower.Decode.read e.guest = some b ∧
    i.header.activation = .periodic ∧
    e.slot.period = p.period*1000 ∧ e.slot.phase = p.phase*1000 ∧
    e.slot.length ≤ deadline p ∧ deadline p ≤ e.slot.period ∧
    Boundary m p e.caps e.slot.length ∧ Reliable m p b e.slot.length

theorem ready (m : ClockwingDispatch.Target) (e : Entry) (i : Image) (h : Host)
    (file : Delivered e.source e.profile e.guest e.caps)
    (prog : read e.source = some i) (conf : Host.read e.profile = some h)
    (policy : i.header.activation = .periodic)
    (period : e.slot.period = (build i h).period*1000)
    (phase : e.slot.phase = (build i h).phase*1000)
    (check : Accepts m (build i h) e.caps e.slot.length)
    (tight : floor m.width m.loss (e.slot.length-jitter (build i h)-1) < m.both e.caps) :
    Ready m e := by
  refine ⟨file,?_⟩
  obtain ⟨img,host,actual,config,_,_,_,_,_,b,parsed,svc⟩ := file
  rw [prog] at actual
  rw [conf] at config
  cases actual
  cases config
  have times := reliable m (build i h) b e.caps e.slot.length svc check
  obtain ⟨pos,_,_,_,_,met,deadlineOK,_,_,total⟩ := check
  exact ⟨i,h,b,prog,conf,parsed,policy,period,phase,met,by rw [period]; exact deadlineOK,
    ⟨(criterion _ _ _ _ pos).mpr total,fun earlier =>
      Nat.not_le_of_lt tight ((criterion _ _ _ _ pos).mp earlier)⟩,times⟩

def Verified (raw : Bytes) (entries : List Entry) : Prop :=
  ∃ cfg : Config, load raw = some cfg ∧ cfg.tasks = entries.map Entry.names ∧
    entries.length * 65536 ≤ cfg.memory ∧
    (∀ e ∈ entries, Ready cfg.target e) ∧ Exclusive (entries.map Entry.slot)

theorem system (raw : Bytes) (cfg : Config) (entries : List Entry)
    (manifest : load raw = some cfg) (order : cfg.tasks = entries.map Entry.names)
    (pages : entries.length * 65536 ≤ cfg.memory)
    (programs : ∀ e ∈ entries, Ready cfg.target e)
    (timing : separated (entries.map Entry.slot) = true) : Verified raw entries :=
  ⟨cfg,manifest,order,pages,programs,exclusive _ timing⟩

#print axioms ready
#print axioms system
end ClockwingSystem
