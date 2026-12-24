/- Couple the exact calls to processor supply. The preparation price does
   not depend on the as-yet unread gate clock. The completion price can
   depend on that reading and on the path through finish. -/
import Clockwing.Service
import Supply
set_option autoImplicit false
namespace ClockwingDispatch
open ClockwingTrace ClockwingLower ClockwingLower.Transfer ClockwingSupply

abbrev Updates := List (Word × Word)

def snapshot (p : Plan) (ops : List Call) (ins : Updates) (s : Stamp) : Snapshot :=
  let tr := runSpec (reference p) (startSpec p) ops
  ⟨tr.1.core,feed tr.1.input ins,s⟩

def Occurs (p : Plan) (b : Module) (ops : List Call) (ins : Updates) (outs : List Word)
    (s : Stamp) (x v : Word) (front back : Nat) : Prop :=
  let tr := runSpec (reference p) (startSpec p) ops
  ∃ (old h g : Raw) (out : Memory) (i o : Nat),
    let k := pack out p.table
    runRaw b (instantiate b) ops = some (old,answers ops tr.2) ∧
    transfer b true old ins = some (h,i) ∧
    invoke b h (.prepare s) = some (g,.i 0) ∧
    invoke b g (.finish x) = some (k,.i v) ∧
    transfer b false k (outs.map fun j => (j,0)) = some (k,o) ∧
    out.pending = false ∧ out.input = feed tr.1.input ins ∧
    Logic.Good p (snapshot p ops ins s) x out.core v ∧
    front = i + chargeBegin b h s ∧ back = chargeFinish b g x + o

theorem single_head (p : Plan) (b : Module) (ops : List Call) (ins : Updates)
    (outs : List Word) (s : Stamp) (x y v w : Word) (a d a' d' : Nat)
    (one : Occurs p b ops ins outs s x v a d)
    (two : Occurs p b ops ins outs s y w a' d') : a = a' := by
  obtain ⟨old,h,_,_,i,_,ran,loaded,_,_,_,_,_,_,head,_⟩ := one
  obtain ⟨old',h',_,_,i',_,ran',loaded',_,_,_,_,_,_,head',_⟩ := two
  have same : old = old' := congrArg Prod.fst (Option.some.inj (ran.symm.trans ran'))
  subst old'
  have eq := Option.some.inj (loaded.symm.trans loaded')
  cases eq
  exact head.trans head'.symm

theorem separate (p : Plan) (b : Module) (c : Caps) (svc : Service p b c)
    (ops : List Call) (ins : Updates) (outs : List Word) (s : Stamp)
    (idle : (runSpec (reference p) (startSpec p) ops).1.saved = none) :
    ∃ a : Nat, a ≤ 12 * ins.length + c.head ∧ ∀ x : Word, ∃ d v,
      Occurs p b ops ins outs s x v a d ∧
      Within c ⟨ins.length,outs.length,0,0⟩ a d := by
  have all : ∀ x : Word, ∃ a d v, Occurs p b ops ins outs s x v a d ∧
      Within c ⟨ins.length,outs.length,0,0⟩ a d := by
    intro x
    obtain ⟨m,g,out,i,o,v,ran,get,prep,done,copy,idles,input,good,bounds,_⟩ :=
      svc ops ins outs s x idle
    exact ⟨_,_,v,⟨pack m p.table,_,g,out,i,o,ran,get,prep,done,copy,idles,input,good,rfl,rfl⟩,bounds⟩
  obtain ⟨a,d,v,one,limits⟩ := all 0
  refine ⟨a,limits.1,?_⟩
  intro x
  obtain ⟨a',d',v',two,cost⟩ := all x
  have same := single_head p b ops ins outs s _ _ _ _ _ _ _ _ one two
  subst a'
  exact ⟨d',v',two,cost⟩

structure Target where
  width : Nat
  loss : Nat
  opcode : Nat
  entry : Nat
  exit : Nat
deriving DecidableEq

def Target.first (m : Target) (a : Nat) := m.entry + m.opcode*a
def Target.last (m : Target) (d : Nat) := m.exit + m.opcode*d
def Target.both (m : Target) (c : Caps) :=
  m.entry + m.exit + m.opcode * (12*128 + c.pair + 6*128)

def jitter (p : Plan) := p.limit.jitter.toNat * 1000
def deadline (p : Plan) := p.limit.deadline.toNat * 1000
def before (p : Plan) := (p.limit.work.toNat-p.limit.tail.toNat) * 1000
def after (p : Plan) := p.limit.tail.toNat * 1000

def Accepts (m : Target) (p : Plan) (c : Caps) (r : Nat) : Prop :=
  m.loss < m.width ∧ 0 < m.opcode ∧
  p.limit.tail.toNat ≤ p.limit.work.toNat ∧
  p.limit.jitter.toNat + p.limit.work.toNat ≤ p.limit.deadline.toNat ∧
  jitter p ≤ r ∧ r ≤ deadline p ∧ deadline p ≤ p.period*1000 ∧
  m.first (12*128+c.head) ≤ floor m.width m.loss (before p) ∧
  m.last (c.tail+6*128) ≤ floor m.width m.loss (after p) ∧
  m.both c ≤ floor m.width m.loss (r-jitter p)

instance (m : Target) (p : Plan) (c : Caps) (r : Nat) : Decidable (Accepts m p c r) := by
  unfold Accepts
  infer_instance

/-- An adversary can independently choose any actual demand no larger
    than the charge. The price bound includes all work while scheduled.
    An interrupt that steals service is accounted for by Provides. -/
structure Work (m : Target) where
  first : Nat → Nat
  last : Word → Nat → Nat
  first_bound (a) : first a ≤ m.first a
  last_bound (x d) : last x d ≤ m.last d

def ceilingRead (wake a : Nat) : Word := BitVec.ofNat 32 (micro wake + micro a)

theorem truthful (p : Plan) (wake a : Nat)
    (budget : p.limit.jitter.toNat + p.limit.work.toNat ≤ p.limit.deadline.toNat)
    (start : wake ≤ jitter p) (head : a ≤ before p) :
    (ceilingRead wake a).toNat = micro wake + micro a := by
  have rd := (ceiling_micro wake).2
  have ra := (ceiling_micro a).2
  have bound := p.limit.deadline.isLt
  simp only [jitter,before] at start head
  exact Nat.mod_eq_of_lt (by omega)

/-- A real execution with the measured time read between its two stages.
    No deadline, availability bound, or success is assumed in this definition. -/
def Round (m : Target) (p : Plan) (b : Module) (ops : List Call) (ins : Updates)
    (outs : List Word) (s : Stamp) (supply : Curve) (work : Work m)
    (release wake a d firstNs lastNs : Nat) (v : Word) : Prop :=
  let x := ceilingRead wake firstNs
  Occurs p b ops ins outs s x v a d ∧
  Completes supply (release+wake) (work.first a) firstNs ∧
  Completes supply (release+wake+firstNs) (work.last x d) lastNs

def Timely (p : Plan) (r : Nat) (u : Snapshot) (release wake firstNs lastNs : Nat) (v : Word) : Prop :=
  let x := ceilingRead wake firstNs
  release+wake+firstNs+lastNs ≤ release+r ∧
  release+wake+firstNs+lastNs ≤ release+deadline p ∧
  x.toNat = u.stamp.start.toNat + micro firstNs ∧
  x.toNat + p.limit.tail.toNat ≤ p.limit.deadline.toNat ∧ lastNs ≤ after p ∧
  (v = 0 → u.stamp.age.toNat*1000 + firstNs + lastNs ≤ p.limit.fresh.toNat*1000) ∧
  (Logic.Healthy p u → Logic.Domain p u →
    u.stamp.age.toNat + p.limit.work.toNat ≤ p.limit.fresh.toNat → v = 0)

def Reliable (m : Target) (p : Plan) (b : Module) (r : Nat) : Prop :=
  ∀ (ops : List Call) (ins : Updates) (outs : List Word) (s : Stamp) (curve : Curve)
    (work : Work m) (release wake : Nat),
    (runSpec (reference p) (startSpec p) ops).1.saved = none →
    ins.length ≤ 128 → outs.length ≤ 128 →
    Provides curve m.width m.loss → wake ≤ jitter p → s.start.toNat = micro wake →
    (∃ a d f l v, Round m p b ops ins outs s curve work release wake a d f l v) ∧
    ∀ a d f l v, Round m p b ops ins outs s curve work release wake a d f l v →
      Timely p r (snapshot p ops ins s) release wake f l v

theorem charges (p : Plan) (b : Module) (c : Caps) (svc : Service p b c)
    (ops : List Call) (ins : Updates) (outs : List Word) (s : Stamp)
    (idle : (runSpec (reference p) (startSpec p) ops).1.saved = none)
    (x v : Word) (a d : Nat) (run : Occurs p b ops ins outs s x v a d) :
    Within c ⟨ins.length,outs.length,0,0⟩ a d := by
  obtain ⟨old,h,g,out,i,o,ran,loaded,stage,done,copy,_,_,_,head,back⟩ := run
  obtain ⟨m,g',out',i',o',v',ran',loaded',stage',done',copy',_,_,_,bounds,_⟩ :=
    svc ops ins outs s x idle
  have same : old = pack m p.table := congrArg Prod.fst (Option.some.inj (ran.symm.trans ran'))
  subst old
  have eq := Option.some.inj (loaded.symm.trans loaded')
  cases eq
  have eq := Option.some.inj (stage.symm.trans stage')
  cases eq
  have same : pack out p.table = pack out' p.table :=
    congrArg Prod.fst (Option.some.inj (done.symm.trans done'))
  rw [same] at copy
  have eq := Option.some.inj (copy.symm.trans copy')
  have same' : o = o' := congrArg Prod.snd eq
  subst o
  rw [head,back]
  exact bounds

theorem timed_stages (m : Target) (p : Plan) (c : Caps) (r : Nat)
    (h : Accepts m p c r) (curve : Curve) (hs : Provides curve m.width m.loss)
    (work : Work m) (x : Word) (i o a d t f l : Nat) (inputs : i ≤ 128) (outputs : o ≤ 128)
    (bound : Within c ⟨i,o,0,0⟩ a d)
    (head : Completes curve t (work.first a) f)
    (tail : Completes curve (t+f) (work.last x d) l) :
    f ≤ before p ∧ l ≤ after p ∧ f + l ≤ r-jitter p := by
  obtain ⟨pos,_,_,_,_,_,_,firstLimit,lastLimit,totalLimit⟩ := h
  obtain ⟨h1,h2,h3⟩ := bound
  simp only [Offer.front,Offer.back,Offer.all] at h1 h2 h3
  have top := work.first_bound a
  have bottom := work.last_bound x d
  have top' := Nat.mul_le_mul_left m.opcode (show a ≤ 12*128+c.head by omega)
  have bottom' := Nat.mul_le_mul_left m.opcode (show d ≤ c.tail+6*128 by omega)
  have both := Nat.mul_le_mul_left m.opcode (show a+d ≤ 12*128+c.pair+6*128 by omega)
  rw [Nat.mul_add m.opcode a d] at both
  simp only [Target.first,Target.last,Target.both] at top bottom firstLimit lastLimit totalLimit
  exact ⟨duration _ _ _ _ _ _ _ pos hs head (by omega),
    duration _ _ _ _ _ _ _ pos hs tail (by omega),
    duration _ _ _ _ _ _ _ pos hs (concatenate _ _ _ _ _ _ _ _ hs head tail) (by omega)⟩

theorem gate (p : Plan) (u : Snapshot) (out : Core) (v : Word) (r release wake f l : Nat)
    (budget : p.limit.jitter.toNat + p.limit.work.toNat ≤ p.limit.deadline.toNat)
    (legal : p.limit.tail.toNat ≤ p.limit.work.toNat)
    (starts : wake ≤ jitter p) (readable : u.stamp.start.toNat = micro wake)
    (lower : jitter p ≤ r) (upper : r ≤ deadline p)
    (paid : f ≤ before p ∧ l ≤ after p ∧ f+l ≤ r-jitter p)
    (good : Logic.Good p u (ceilingRead wake f) out v) :
    Timely p r u release wake f l v := by
  have x := truthful p wake f budget starts paid.1
  have pass := good.2.1
  have roundWake := (ceiling_micro wake).2
  obtain ⟨head,rounded⟩ := ceiling_micro f
  simp only [Timely,after]
  simp only [Logic.Window] at pass
  simp only [jitter,before,after] at paid starts lower
  refine ⟨by omega,by omega,by omega,by omega,by omega,?_,?_⟩
  · intro ok
    have := (pass.mp ok).2.2
    omega
  · intro health domain fresh
    exact pass.mpr ⟨health,domain,by omega⟩

/-- All legal processor supply traces and all bounded price choices admit a
    completion. Every such completion, including a rejected transaction,
    reaches handoff by the absolute deadline. -/
theorem reliable (m : Target) (p : Plan) (b : Module) (c : Caps) (r : Nat)
    (svc : Service p b c) (ok : Accepts m p c r) : Reliable m p b r := by
  intro ops ins outs s curve work release wake idle i o hs starts reading
  constructor
  · obtain ⟨a,_,head⟩ := separate p b c svc ops ins outs s idle
    obtain ⟨f,ready⟩ := progress curve _ _ (release+wake) (work.first a) ok.1 hs
    let x := ceilingRead wake f
    obtain ⟨d,v,accepted,_⟩ := head x
    obtain ⟨l,done⟩ := progress curve _ _ (release+wake+f) (work.last x d) ok.1 hs
    exact ⟨a,d,f,l,v,accepted,ready,done⟩
  · rintro a d f l v ⟨run,head,tail⟩
    have bounds := charges p b c svc ops ins outs s idle _ _ _ _ run
    have paid := timed_stages m p c r ok curve hs work _ _ _ _ _ _ _ _ i o bounds head tail
    obtain ⟨_,_,legal,budget,lower,upper,_⟩ := ok
    obtain ⟨_,_,_,out,_,_,_,_,_,_,_,_,_,good,_⟩ := run
    exact gate p _ out.core v r release wake f l budget legal starts reading lower upper paid good

#print axioms separate
#print axioms truthful
#print axioms reliable
end ClockwingDispatch
