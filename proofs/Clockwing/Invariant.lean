/- The safety theorem quantifies over complete host histories. It gives
   bounds on every declared output and state cell. It also characterizes
   exactly which input, state and time combinations the guest accepts. -/
import Clockwing.Preserve
set_option autoImplicit false
namespace ClockwingLower
namespace Logic
open ClockwingTrace ClockwingIR

structure Verified (p : Plan) : Prop where
  plan : Checked p
  typed : Typed p
  fields : schema p = true
  contract : SafeProgram p

theorem field_checks (p : Plan) (ok : Verified p) (d : Range) (member : d ∈ fields p) :
    tracks p d = true := by
  have h := ok.fields
  simp only [schema,Bool.and_eq_true,List.all_eq_true] at h
  exact h.1.1 d member

theorem old_in_range (p : Plan) (ok : Verified p) (u : Snapshot) (prior : InRange p u.old) :
    ∀ op ∈ p.code, OldOk u op := by
  intro op mem
  have h := ok.fields
  simp only [schema,Bool.and_eq_true,List.all_eq_true] at h
  have which := h.1.2 op mem
  cases op <;> try exact True.intro
  case old k a b seed =>
    rw [declared,decide_eq_true_eq] at which
    exact prior ⟨.cell k,a,b⟩ which

theorem clock_present (p : Plan) (ok : Verified p) (active : p.limit.clocked = true) :
    p.code.any isClock = true := by
  have h := ok.fields
  simp [schema,active] at h
  exact List.any_eq_true.mpr h.2

theorem reset_range (p : Plan) (ok : Verified p) (c : Core) :
    InRange p (commit blank false c p.targets) := by
  intro d member
  have h := field_checks p ok d member
  simp only [tracks,Bool.and_eq_true] at h
  exact commit_range d blank false c _ h.1.1.1.1 h.1.1.2 (by intro bad; contradiction)
    (Or.inl h.1.1.1.2)

theorem normal_range (p : Plan) (ok : Verified p) (u : Snapshot) (post : Goals p u) :
    InRange p (commit (desired p u blank) true u.old p.targets) := by
  intro d member
  have h := field_checks p ok d member
  simp only [tracks,Bool.and_eq_true] at h
  refine commit_range d (desired p u blank) true u.old _ h.1.1.1.1 h.1.1.2 ?_
    (Or.inl h.1.1.1.2)
  intro _
  exact draft_range p u d (init blank u.stamp) 0 [] p.code h.1.1.1.1 h.2 post (Or.inl h.1.2)

def Good (p : Plan) (u : Snapshot) (e : Word) (out : Core) (v : Word) :=
  InRange p out ∧
  (v = 0 ↔ Healthy p u ∧ Domain p u ∧ Window p.limit u.stamp.start u.stamp.age e) ∧
  (v = 0 → Goals p u ∧ out = commit (desired p u blank) true u.old p.targets) ∧
  (v ≠ 0 → out = commit blank false u.old p.targets)

theorem transaction (p : Plan) (ok : Verified p) (u : Snapshot) (e : Word)
    (prior : InRange p u.old) :
    let s := prepare p blank u
    let v := verdict p.limit s e
    Good p u e (commit s (v == 0) u.old p.targets) v := by
  let s := prepare p blank u
  let v := verdict p.limit s e
  have accept : v = 0 ↔ Healthy p u ∧ Domain p u ∧
      Window p.limit u.stamp.start u.stamp.age e := by
    rw [show v = verdict p.limit (prepare p blank u) e from rfl,accept_iff]
    constructor
    · rintro ⟨clean,gate⟩
      obtain ⟨health,allowed⟩ := converse p u blank ok.plan ok.typed (clock_present p ok)
        (old_in_range p ok u prior) clean
      exact ⟨health,allowed,gate⟩
    · rintro ⟨health,allowed,gate⟩
      obtain ⟨_,result⟩ := arithmetic_source p u blank ok.contract ok.typed health allowed
      rw [result]
      exact ⟨(meta_run p u (init blank u.stamp) 0 [] p.code).2.2,gate⟩
  have pass : v = 0 → Goals p u ∧
      commit s (v == 0) u.old p.targets = commit (desired p u blank) true u.old p.targets := by
    intro yes
    obtain ⟨health,allowed,_⟩ := accept.mp yes
    obtain ⟨post,result⟩ := arithmetic_source p u blank ok.contract ok.typed health allowed
    exact ⟨post,by rw [yes,beq_self_eq_true,show s = desired p u blank from result]⟩
  have reject : v ≠ 0 → commit s (v == 0) u.old p.targets = commit blank false u.old p.targets := by
    intro no
    rw [beq_eq_false_iff_ne.mpr no,same_fallback]
  refine ⟨?_,accept,pass,reject⟩
  change InRange p (commit s (v == 0) u.old p.targets)
  by_cases value : v = 0
  · rw [(pass value).2]
    exact normal_range p ok u (pass value).1
  · rw [reject value]
    exact reset_range p ok _

theorem step_invariant (p : Plan) (ok : Verified p) (a : Abstract) (op : Call)
    (prior : InRange p a.core) :
    InRange p (ClockwingTrace.step (reference p) a op).1.core := by
  cases op with
  | access op => exact prior
  | prepare s =>
    rw [ClockwingTrace.step]
    cases a.saved <;> exact prior
  | finish e =>
    rw [ClockwingTrace.step]
    cases a.saved with
    | none => exact prior
    | some val =>
      obtain ⟨input,s⟩ := val
      exact (transaction p ok ⟨a.core,input,s⟩ e prior).1

theorem invariant (p : Plan) (ok : Verified p) (a : Abstract) (ops : List Call)
    (prior : InRange p a.core) : InRange p (runSpec (reference p) a ops).1.core := by
  induction ops generalizing a with
  | nil => exact prior
  | cons op ops ih => exact ih _ (step_invariant p ok a op prior)

/-- The caller sees the exact reply list. If the prefix ends with an
    unfinished job, even replacing the next input cannot change whether
    this job satisfies its contract or what it publishes. -/
def Enforced (p : Plan) (b : Module) : Prop :=
  ∀ ops : List Call,
    let trace := runSpec (reference p) (startSpec p) ops
    ∃ m : Memory, runRaw b (instantiate b) ops =
        some (pack m p.table, answers ops trace.2) ∧ trace.2.length = ops.length ∧
      m.core = trace.1.core ∧ m.input = trace.1.input ∧ InRange p m.core ∧
      (trace.1.saved = none → m.pending = false) ∧
      ∀ (input : Image) (st : Stamp), trace.1.saved = some (input,st) →
        m.pending = true ∧ ∀ (nextInput : Image) (e : Word), ∃ (out : Memory) (v : Word),
          invoke b (pack {m with input := nextInput} p.table) (.finish e) =
            some (pack out p.table,.i v) ∧ out.pending = false ∧ out.input = nextInput ∧
            Good p ⟨m.core,input,st⟩ e out.core v

theorem closing (p : Plan) (ok : Verified p) (m : Memory) (input : Image) (st : Stamp)
    (prior : InRange p m.core)
    (ready : Completes (reference p) (guest p) m input st)
    (nextInput : Image) (e : Word) :
    ∃ (out : Memory) (v : Word),
      invoke (lower p) (pack {m with input := nextInput} p.table) (.finish e) =
        some (pack out p.table,.i v) ∧ out.pending = false ∧ out.input = nextInput ∧
        Good p ⟨m.core,input,st⟩ e out.core v := by
  obtain ⟨out,h,core,img,idle,_⟩ := ready nextInput e
  let u : Snapshot := ⟨m.core,input,st⟩
  let v := verdict p.limit (prepare p blank u) e
  refine ⟨out,v,?_,idle,img,?_⟩
  · have step : eval p {m with input := nextInput} (.finish e) = (out, (v.toNat : Int)) :=
      Option.some.inj h
    rw [one_call _ ok.plan,step]
    simp [asValue,BitVec.ofInt_ofNat,BitVec.ofNat_toNat]
  · rw [core]
    exact transaction p ok u e prior

theorem enforced (p : Plan) (ok : Verified p) : Enforced p (lower p) := by
  intro ops
  obtain ⟨m,ran,len,hc,hi,rel⟩ := (correct p ok.plan).2 ops
  have inv : InRange p m.core := by
    rw [hc]
    exact invariant p ok _ _ (reset_range p ok ⟨fun _ => 0,fun _ => 0⟩)
  have link := rel.2.2.2
  refine ⟨m,ran,len,hc,hi,inv,?_,?_⟩
  · intro no
    rw [no] at link
    exact link
  · intro input st saved
    rw [saved] at link
    exact ⟨link.1,closing p ok m input st inv link.2⟩

#print axioms enforced

#print axioms transaction
#print axioms invariant

end Logic
end ClockwingLower
