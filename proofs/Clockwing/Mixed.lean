/- From the actual source, host and guest bytes to release-to-handoff
   deadlines on a single mixed FIFO processor. -/
import Clockwing.System
import Mixed
set_option autoImplicit false
namespace ClockwingMixed
open ClockwingFront ClockwingDispatch ClockwingSupply ClockwingFifo
open ClockwingLower.Transfer ClockwingTrace

abbrev Bytes := List Nat

def load (src : Bytes) : Option (Nat × ClockwingSystem.Config) := do
  guard (src.length ≤ 16384)
  let header := src.takeWhile (· != 10)
  let [[label,cost]] ← Host.words false [] [] [] header | none
  guard (packWord label == key "mixed")
  return (← Host.decimal cost, ← ClockwingSystem.load (src.drop (header.length + 1)))

structure Handler where
  names : ClockwingSystem.Names
  source : Bytes
  profile : Bytes
  guest : Bytes
  flow : Flow
  caps : Caps
  offset : Option Nat

/-- An isolated call cannot be admitted as a recurring stream. -/
def activation (i : ClockwingFront.Image) (h : Host) : Option (Option Nat) :=
  match i.header.activation with
  | .periodic => some (some ((build i h).phase * 1000))
  | .sporadic => some none
  | _ => none

def Matches (e : Handler) (i : ClockwingFront.Image) (h : Host) (b : ClockwingLower.Module) : Prop :=
  let p := build i h
  read e.source = some i ∧ Host.read e.profile = some h ∧
  ClockwingLower.Decode.read e.guest = some b ∧
  activation i h = some e.offset ∧ e.flow.gap = p.period*1000 ∧
  e.flow.due = deadline p ∧ e.flow.jitter = jitter p

def Ready (m : ClockwingDispatch.Target) (e : Handler) : Prop :=
  Delivered e.source e.profile e.guest e.caps ∧
  ∃ (i : ClockwingFront.Image) (h : Host) (b : ClockwingLower.Module),
    let p := build i h
    let r := jitter p + e.flow.service
    Matches e i h b ∧ Service p b e.caps ∧ Accepts m p e.caps r ∧
    ClockwingSystem.Boundary m p e.caps r

theorem ready (m : ClockwingDispatch.Target) (e : Handler) (i : ClockwingFront.Image) (h : Host)
    (file : Delivered e.source e.profile e.guest e.caps)
    (prog : read e.source = some i) (conf : Host.read e.profile = some h)
    (policy : activation i h = some e.offset)
    (gap : e.flow.gap = (build i h).period*1000)
    (due : e.flow.due = deadline (build i h))
    (start : e.flow.jitter = jitter (build i h))
    (check : Accepts m (build i h) e.caps (jitter (build i h) + e.flow.service))
    (tight : floor m.width m.loss (e.flow.service-1) < m.both e.caps) : Ready m e := by
  refine ⟨file,?_⟩
  obtain ⟨img,host,actual,config,_,_,_,_,_,b,parsed,svc⟩ := file
  rw [prog] at actual
  rw [conf] at config
  cases actual
  cases config
  have pos := check.1
  have total := check.2.2.2.2.2.2.2.2.2
  refine ⟨i,h,b,⟨prog,conf,parsed,policy,gap,due,start⟩,svc,check,
    (criterion _ _ _ _ pos).mpr total,?_⟩
  intro earlier
  have lower := (criterion _ _ _ _ pos).mp earlier
  rw [Nat.add_sub_cancel_left] at lower
  exact Nat.not_le_of_lt tight lower

/-- At every legal extension of a prefix there is room to enqueue the
    release, the guest can complete, and *all* completions respect both the
    response bound and the source deadline. Their actual elapsed service is
    sufficient to extend the prefix. This includes every fault return. -/
def Handles (ps : Phases) (setup : Nat) (m : ClockwingDispatch.Target) (flows : List Flow) (e : Handler) : Prop :=
  ∃ (i : ClockwingFront.Image) (h : Host) (b : ClockwingLower.Module),
    Matches e i h b ∧
    ∀ (jobs : List Job) (t dispatch : Nat),
      Trace setup flows jobs → Aligned ps jobs → Next flows jobs e.flow t →
      OnGrid ps e.flow t → dispatch ≤ setup →
      Room ps setup flows jobs e.flow t dispatch ∧
      ∀ (ops : List ClockwingTrace.Call) (ins : Updates) (outs : List Word)
        (s : Stamp) (curve : Curve) (work : Work m),
        let p := build i h
        let wake := waitFor jobs t dispatch
        (runSpec (ClockwingLower.reference p) (ClockwingLower.startSpec p) ops).1.saved = none →
        ins.length ≤ 128 → outs.length ≤ 128 →
        Provides curve m.width m.loss → s.start.toNat = micro wake →
        (∃ a d f l v, Round m p b ops ins outs s curve work t wake a d f l v) ∧
        ∀ a d f l v, Round m p b ops ins outs s curve work t wake a d f l v →
          Timely p (total ps setup e.flow flows) (snapshot p ops ins s) t wake f l v ∧
          Trace setup flows (⟨e.flow,t,t+wake+f+l⟩ :: jobs) ∧
          Aligned ps (⟨e.flow,t,t+wake+f+l⟩ :: jobs)

theorem handles (ps : Phases) (setup : Nat) (m : ClockwingDispatch.Target) (flows : List Flow) (e : Handler)
    (admit : Admits ps setup flows) (valid : Ready m e) : Handles ps setup m flows e := by
  obtain ⟨_,i,h,b,matchFile,service,accepted,_⟩ := valid
  refine ⟨i,h,b,matchFile,?_⟩
  intro jobs t dispatch hist grid next new paid
  have space := admission ps setup flows admit jobs hist grid e.flow t dispatch next new paid
  refine ⟨space,?_⟩
  intro ops ins outs s curve work p wake idle inputs outputs supply clock
  have start : wake ≤ jitter p := by
    rw [← show e.flow.jitter = jitter p from matchFile.2.2.2.2.2.2]
    exact space.2.2.1
  obtain ⟨existsRun,every⟩ := reliable m p b e.caps _ service accepted
    ops ins outs s curve work t wake idle inputs outputs supply start clock
  refine ⟨existsRun,?_⟩
  intro a d f l v run
  have timely := every _ _ _ _ _ run
  obtain ⟨occurs,head,tail⟩ := run
  have cap := charges p b e.caps service ops ins outs s idle _ _ _ _ occurs
  have duration := (timed_stages _ _ _ _ accepted curve supply work _ _ _ _ _ _ _ _
    inputs outputs cap head tail).2.2
  rw [Nat.add_sub_cancel_left] at duration
  have bound : wake + e.flow.service ≤ total ps setup e.flow flows := space.2.2.2.1
  refine ⟨⟨by omega,timely.2⟩,?_⟩
  have eq : t+wake+f+l = max t (completed jobs) + dispatch + (f+l) := by
    unfold wake waitFor
    omega
  constructor
  · rw [eq]
    exact .push hist next paid duration
  · intro j mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact new
    · exact grid j old

def offsets (handlers : List Handler) : Phases := handlers.map Handler.offset

def Indexed (handlers : List Handler) : Prop :=
  (handlers.map (fun h => h.flow.index)) = List.range handlers.length ∧
  none ∈ offsets handlers ∧ (offsets handlers).any Option.isSome = true ∧
  (∀ e ∈ handlers, phase (offsets handlers) e.flow = e.offset)

instance (handlers : List Handler) : Decidable (Indexed handlers) := by
  unfold Indexed
  infer_instance

def Layout (setup : Nat) (handlers : List Handler) : Prop :=
  Indexed handlers ∧ Admits (offsets handlers) setup (handlers.map Handler.flow)

instance (setup : Nat) (handlers : List Handler) : Decidable (Layout setup handlers) := by
  unfold Layout
  infer_instance

/-- The order and phases used by the interference calculation must be
    exactly those read from this deployment. -/
def Verified (raw : Bytes) (handlers : List Handler) : Prop :=
  ∃ (setup : Nat) (cfg : ClockwingSystem.Config),
    load raw = some (setup,cfg) ∧ cfg.tasks = handlers.map Handler.names ∧
    handlers.length * 65536 ≤ cfg.memory ∧ Layout setup handlers ∧
    ∀ e ∈ handlers, Ready cfg.target e ∧
      Handles (offsets handlers) setup cfg.target (handlers.map Handler.flow) e

theorem mixed (raw : Bytes) (setup : Nat) (cfg : ClockwingSystem.Config) (handlers : List Handler)
    (manifest : load raw = some (setup,cfg)) (order : cfg.tasks = handlers.map Handler.names)
    (pages : handlers.length * 65536 ≤ cfg.memory)
    (all : ∀ e ∈ handlers, Ready cfg.target e)
    (layout : Layout setup handlers) : Verified raw handlers :=
  ⟨setup,cfg,manifest,order,pages,layout,
    fun e mem => ⟨all e mem, handles _ _ _ _ e layout.2 (all e mem)⟩⟩

#print axioms ready
#print axioms handles
#print axioms mixed
end ClockwingMixed
