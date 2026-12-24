/- This supplement is concatenated after the generated System.lean for
   strict.cws. It does not import any timing measurement. -/
namespace Boundary
open ClockwingLower ClockwingTrace ClockwingLower.Transfer ClockwingDispatch
open ClockwingSupply
set_option maxHeartbeats 32000000
set_option maxRecDepth 50000
set_option Elab.async false

abbrev chip : ClockwingDispatch.Target := Deployment.settings.target
abbrev late : ClockwingDispatch.Target := {chip with exit := chip.exit+1}
abbrev cpu := floor chip.width chip.loss
abbrev program := Job0.Delivery.plan
abbrev deadlineNs := deadline program
abbrev gateTime := ceilingRead 10000 38000
abbrev moduleFile := Job0.Delivery.published
abbrev guest := normalize (lower program)
def stamp (age : Nat) : Stamp := ⟨0,0,1,BitVec.ofNat 32 age,10⟩

def inspectFinish (b : Module) (h g : Raw) (s : Stamp) : Option (Nat × Nat × Nat × Nat) := do
  let (k,.i v) ← invoke b g (.finish gateTime) | none
  return (v.toNat,(k 128).toNat,chargeBegin b h s,chargeFinish b g gateTime)

/-- An observation of the exact entry points. CPU and output values are
    obtained from the byte model. The output byte at offset 128 is fan. -/
def observation (b : Module) (age : Nat) : Option (Nat × Nat × Nat × Nat) := do
  let h := instantiate b
  let s := stamp age
  let (g,.i 0) ← invoke b h (.prepare s) | none
  inspectFinish b h g s

theorem normal : observation guest 0 = some (0,0,82,51) := by decide +kernel
theorem stale : observation guest 1 = some (8,1,82,52) := by decide +kernel

/-- Transfers over all 128 byte addresses preserve the zero input of
    this initial invocation. Reading all outputs preserves the state. -/
def Full (b : Module) : Prop :=
  ∀ (ins outs : List (Fin 128)) (k : Raw), ins.length = 128 → outs.length = 128 →
    let h := instantiate b
    transfer b true h (ins.map (refresh h)) = some (h,1536) ∧
    transfer b false k (outs.map fun i => (address i,0)) = some (k,768)

theorem full : Full guest := by
  intro ins outs k i o h
  rw [flat_io,flat_io,Transfer.inputs,Transfer.outputs,i,o]
  exact ⟨rfl,rfl⟩

theorem service : Provides cpu 5000 1000 := periodic 5000 1000 (by decide)

theorem stop (t c d : Nat) (positive : 0 < d)
    (earlier : cpu (t+d-1) < cpu t + c) (enough : cpu t+c ≤ cpu (t+d)) :
    Completes cpu t c d := by
  refine ⟨enough,?_⟩
  intro j hj
  exact Nat.lt_of_le_of_lt (service.rate (t+j) (t+d-1) (by omega)).1 earlier

/-- Full transfers, 10 us of wake delay and the two exact prices. The
    'late' comparison increases only the CPU cost after the gate read. -/
def Outcome (m : ClockwingDispatch.Target) (ops elapsed : Nat) : Prop :=
  Completes cpu 10000 (m.first (1536+82)) 38000 ∧
  Completes cpu 48000 (m.last (ops+768)) (elapsed-48000)

theorem boundary :
    ClockwingSystem.Verified Deployment.manifest Deployment.entries ∧
    Decode.read moduleFile = some guest ∧ Full guest ∧ Provides cpu chip.width chip.loss ∧
    jitter program = 10000 ∧ gateTime.toNat = 48 ∧ deadlineNs = 58000 ∧
    observation guest 0 = some (0,0,82,51) ∧
    observation guest 1 = some (8,1,82,52) ∧
    Outcome chip 51 57996 ∧ Outcome chip 52 deadlineNs ∧
    Outcome late 51 57997 ∧ Outcome late 52 (deadlineNs+1) := by
  refine ⟨Deployment.deadlines,Job0.Delivery.parsed,full,service,rfl,rfl,rfl,normal,stale,?_,?_,?_,?_⟩
  all_goals constructor <;> apply stop <;> decide +kernel

/-- Prices that exactly attain the upper bounds. -/
def worst (m : ClockwingDispatch.Target) : Work m where
  first := m.first
  last := fun _ => m.last
  first_bound := fun _ => Nat.le_refl _
  last_bound := fun _ _ => Nat.le_refl _

def writes (b : Module) := (List.finRange 128).map (refresh (instantiate b))
def reads := (List.finRange 128).map address

/-- This connects the counted instructions to the very same execution
    relation that occurs under the universal hard-deadline quantifier. -/
theorem counted (p : Plan) (b : Module) (c : Caps) (svc : Service p b c)
    (bytes : Full b) (age v w ops : Nat)
    (obs : observation b age = some (v,w,82,ops)) :
    ∃ verdict, verdict.toNat = v ∧
      Occurs p b [] (writes b) reads (stamp age) gateTime verdict (1536+82) (ops+768) := by
  obtain ⟨a,_,head⟩ := separate p b c svc [] (writes b) reads (stamp age) rfl
  obtain ⟨d,r,occ,_⟩ := head gateTime
  have data : observation b age = some (r.toNat,w,82,ops) ∧ a = 1536+82 ∧ d = ops+768 := by
    obtain ⟨old,h,g,out,i,o,prior,copy,begin,done,get,_,_,_,ha,hd⟩ := occ
    have same : instantiate b = old := congrArg Prod.fst (Option.some.inj prior)
    subst old
    have all := bytes (List.finRange 128) (List.finRange 128) (pack out p.table)
      (by simp) (by simp)
    have first : transfer b true (instantiate b) (writes b) = some (instantiate b,1536) := all.1
    have last : transfer b false (pack out p.table) (reads.map fun j => (j,0)) =
        some (pack out p.table,768) := by simpa only [reads,List.map_map,Function.comp_def] using all.2
    rw [first] at copy
    cases copy
    rw [last] at get
    cases get
    have measure : observation b age =
        some (r.toNat,((pack out p.table) 128).toNat,chargeBegin b (instantiate b) (stamp age),
          chargeFinish b g gateTime) := by
      unfold observation
      dsimp only
      rw [begin]
      change inspectFinish b (instantiate b) g (stamp age) = _
      unfold inspectFinish
      rw [done]
      rfl
    have eq := Option.some.inj (measure.symm.trans obs)
    simp only [Prod.mk.injEq] at eq
    rw [ha,hd,eq.2.2.1,eq.2.2.2,eq.1]
    exact ⟨obs,rfl,rfl⟩
  have result := congrArg Prod.fst (Option.some.inj (data.1.symm.trans obs))
  exact ⟨r,result,by rw [← data.2.1,← data.2.2]; exact occ⟩

theorem actual : Service program guest ⟨82,52,134⟩ := by
  obtain ⟨b,parsed,svc⟩ := Job0.Delivery.service
  rw [Job0.Delivery.parsed] at parsed
  cases parsed
  exact svc

def Visit (m : ClockwingDispatch.Target) (age v ops elapsed : Nat) : Prop :=
  ∃ r, r.toNat = v ∧ Round m program guest [] (writes guest) reads (stamp age) cpu (worst m)
    0 10000 (1536+82) (ops+768) 38000 (elapsed-48000) r

theorem visit (m : ClockwingDispatch.Target) (age v w ops elapsed : Nat)
    (obs : observation guest age = some (v,w,82,ops)) (endAt : Outcome m ops elapsed) :
    Visit m age v ops elapsed := by
  obtain ⟨r,status,run⟩ := counted _ _ _ actual full age v w ops obs
  exact ⟨r,status,run,endAt⟩

theorem refused :
    ClockwingSystem.load refusedManifest = some { Deployment.settings with target := late } := by
  decide +kernel

theorem miss (stopped : Visit late 1 8 52 58001) (r : Nat) :
    ¬ Reliable late program guest r := by
  intro guarantee
  obtain ⟨v,_,hit⟩ := stopped
  have check := guarantee [] (writes guest) reads (stamp 1) cpu (worst late) 0 10000
    rfl (by simp [writes]) (by simp [reads]) service (by decide +kernel) rfl
  have endAt : 58001 ≤ 58000 := (check.2 _ _ _ _ _ hit).2.1
  exact (by decide : ¬ 58001 ≤ 58000) endAt

/-- Merely changing the reservation cannot repair a missed deadline.
    The input bytes, program and clock profile are held fixed. -/
theorem rejected (stopped : Visit late 1 8 52 58001) :
    ¬ ClockwingSystem.Verified refusedManifest Deployment.entries := by
  intro ok
  obtain ⟨cfg,parse,_,_,ready,_⟩ := ok
  rw [refused] at parse
  cases parse
  obtain ⟨_,i,h,b,source,profile,file,_activation,_period,_phase,_end,_separation,_boundary,timely⟩ :=
    ready Deployment.entry0 (by simp [Deployment.entries])
  change ClockwingFront.read Job0.Origin.source = some i at source
  change ClockwingFront.Host.read Job0.Origin.profile = some h at profile
  change Decode.read moduleFile = some b at file
  rw [Job0.Origin.expansion] at source
  rw [Job0.Origin.configuration] at profile
  rw [Job0.Delivery.parsed] at file
  cases source
  cases profile
  cases file
  exact miss stopped 58000 timely

theorem overrun :
    ClockwingSystem.Verified Deployment.manifest Deployment.entries ∧
    ClockwingSystem.load refusedManifest = some { Deployment.settings with target := late } ∧
    Visit chip 0 0 51 57996 ∧ Visit chip 1 8 52 58000 ∧
    Visit late 0 0 51 57997 ∧ Visit late 1 8 52 58001 ∧
    (∀ r, ¬ Reliable late program guest r) ∧
    ¬ ClockwingSystem.Verified refusedManifest Deployment.entries := by
  obtain ⟨ok,_,_,_,_,_,_,_,_,a,b,c,d⟩ := boundary
  have failed := visit late 1 8 1 52 58001 stale d
  exact ⟨ok,refused,visit _ _ _ _ _ _ normal a,visit _ _ _ _ _ _ stale b,
    visit _ _ _ _ _ _ normal c,failed,miss failed,rejected failed⟩

#print axioms overrun
#print axioms normal
#print axioms stale
#print axioms boundary
end Boundary
