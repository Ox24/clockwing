/- The statement below links a concrete binary to the time taken by
   an entire scan including the input and output calls. -/
import Clockwing.Admission
set_option autoImplicit false
namespace ClockwingLower
namespace Transfer
open ClockwingTrace

/-- Apply byte updates in order. A value or offset outside the API
    range leaves the corresponding input unchanged. The separate
    history theorem specifies the response to each such call. -/
def feed (img : Image) : List (Word × Word) → Image
  | [] => img
  | (k,v) :: rest =>
    let next : Image := if k.toNat < 128 ∧ v.toNat < 256 then
      fun i => if i.val = k.toNat then BitVec.ofNat 8 v.toNat else img i
    else img
    feed next rest

theorem feed_ok (p : Plan) (ok : Checked p) (m : Memory) (xs : List (Word × Word)) :
    ∃ cost, transfer (lower p) true (pack m p.table) xs =
      some (pack {m with input := feed m.input xs} p.table,cost) := by
  induction xs generalizing m with
  | nil => exact ⟨0,rfl⟩
  | cons pair xs ih =>
    obtain ⟨k,v⟩ := pair
    let m' := (eval p m (accessOp true k v)).1
    obtain ⟨a,step⟩ := ih m'
    refine ⟨accessCost (lower p) (pack m p.table) true k v + a,?_⟩
    simp only [transfer,one_call p ok]
    simp [m'] at step
    simp [step]
    simp only [accessOp,if_true,eval,access,feed]
    split <;> rfl

theorem get_ok (p : Plan) (ok : Checked p) (m : Memory) (xs : List Word) :
    ∃ cost, transfer (lower p) false (pack m p.table) (xs.map fun i => (i,0)) =
      some (pack m p.table,cost) := by
  induction xs with
  | nil => exact ⟨0,rfl⟩
  | cons k ks ih =>
    obtain ⟨a,step⟩ := ih
    refine ⟨accessCost (lower p) (pack m p.table) false k 0 + a,?_⟩
    have same : (eval p m (accessOp false k 0)).1 = m := by
      simp [accessOp,eval,access]
      split <;> rfl
    simp only [List.map_cons,transfer,one_call p ok,bind,Option.bind,same,step]
    rfl

theorem result_ok (p : Plan) (ok : Logic.Verified p) (m : Memory) (s : Stamp) (x : Word)
    (prior : Logic.InRange p m.core) :
    let wait := Begin.staged p m s
    Logic.Good p ⟨m.core,m.input,s⟩ x (Finish.completed p wait x).core
      (verdict p.limit wait.scratch x) := by
  let u : Snapshot := ⟨m.core,m.input,s⟩
  obtain ⟨v,pub⟩ := same_publication p.code _ _ _ _ p.targets m.core p.limit x
    ok.plan.writes (fresh_draft p u m.scratch)
  let a := prepare p m.scratch u
  change Logic.Good p u x (commit a (verdict p.limit a x == 0) m.core p.targets)
    (verdict p.limit a x)
  rw [show commit a (verdict p.limit a x == 0) m.core p.targets = _ from pub,
    show verdict p.limit a x = _ from v]
  exact Logic.transaction p ok u x prior

/-- Start at any idle prefix from the initialized file. The same execution
    supplies the return code, output, resource bounds, and the conditional
    deadline and freshness statements. The caller chooses all arguments. -/
def Service (p : Plan) (b : Module) (c : Caps) : Prop :=
  ∀ (ops : List Call) (ins : List (Word × Word)) (outs : List Word) (s : Stamp) (x : Word),
    let tr := runSpec (reference p) (startSpec p) ops
    let img := feed tr.1.input ins
    let u : Snapshot := ⟨tr.1.core,img,s⟩
    tr.1.saved = none →
    ∃ (m : Memory) (g : Raw) (out : Memory) (i o : Nat) (v : Word),
      let h := pack {m with input := img} p.table
      let k := pack out p.table
      let front := i + chargeBegin b h s
      let back := chargeFinish b g x + o
      runRaw b (instantiate b) ops = some (pack m p.table,answers ops tr.2) ∧
      transfer b true (pack m p.table) ins = some (h,i) ∧
      invoke b h (.prepare s) = some (g,.i 0) ∧
      invoke b g (.finish x) = some (k,.i v) ∧
      transfer b false k (outs.map fun j => (j,0)) = some (k,o) ∧
      out.pending = false ∧ out.input = img ∧ Logic.Good p u x out.core v ∧
      Within c ⟨ins.length,outs.length,0,0⟩ front back ∧
      OnTime p c u x v front back ins.length outs.length

theorem service (p : Plan) (ok : Logic.Verified p) (c : Caps)
    (coversAll : CoversWhen (Logic.InRange p) p (lower p) c)
    (budget : p.limit.jitter.toNat + p.limit.work.toNat ≤ p.limit.deadline.toNat) :
    Service p (lower p) c := by
  intro ops ins outs s x tr img u idle
  obtain ⟨m,ran,_,core,inputs,inv,ready,_⟩ := Logic.enforced p ok ops
  have input : m.input = tr.1.input := inputs
  have next : m.core = tr.1.core := core
  obtain ⟨h,g,k,last,i,o,v,copied,a,b,got,cost⟩ :=
    coversAll m ins outs s x (ready idle) inv
  let loaded := {m with input := img}
  let wait := Begin.staged p loaded s
  let out := Finish.completed p wait x
  obtain ⟨r,hIn⟩ := feed_ok p ok.plan m ins
  rw [input] at hIn
  change transfer (lower p) true (pack m p.table) ins = some (pack loaded p.table,r) at hIn
  rw [hIn] at copied
  cases copied
  have begin := Example.issue p ok.plan loaded s (ready idle)
  rw [begin] at a
  cases a
  have done := Example.endJob p ok.plan wait x rfl
  change invoke (lower p) (pack wait p.table) (.finish x) = _ at b
  rw [done] at b
  cases b
  obtain ⟨w,hOut⟩ := get_ok p ok.plan out outs
  change transfer (lower p) false (pack out p.table) _ = _ at got
  rw [hOut] at got
  cases got
  have good := result_ok p ok loaded s x inv
  have same : u = ⟨loaded.core, loaded.input,s⟩ := by dsimp only [u,loaded]; rw [next]
  rw [← same] at good
  refine ⟨m,pack wait p.table,out,i,o,verdict p.limit wait.scratch x,
    ran,hIn,begin,done,hOut,rfl,rfl,good,cost,?_⟩
  exact physical p c u x _ out.core _ _ _ _ good (schedulable p c budget) budget cost

def Runs (p : Plan) (bs : List Nat) (c : Caps) : Prop :=
  ∃ b, Decode.read bs = some b ∧ Service p b c

theorem run_file (p : Plan) (ok : Logic.Verified p) (bs : List Nat) (c : Caps)
    (read : Decode.read bs = some (normalize (lower p)))
    (coversAll : ∃ b, Decode.read bs = some b ∧ CoversWhen (Logic.InRange p) p b c)
    (budget : p.limit.jitter.toNat + p.limit.work.toNat ≤ p.limit.deadline.toNat) :
    Runs p bs c := by
  obtain ⟨b,actual,cover⟩ := coversAll
  rw [read] at actual
  cases actual
  refine ⟨_,read,?_⟩
  simp only [CoversWhen,flat_io,normalized_call,normalized_begin,normalized_finish] at cover
  simp only [Service,normalized_init,normalized_calls,flat_io,normalized_call,
    normalized_begin,normalized_finish]
  exact service p ok c cover budget

/-- A concrete host quote joins the bound on every transfer to the
    exact integer price threshold for the two admission inequalities. -/
def Quoted (p : Plan) (bs : List Nat) (c : Caps) (o : Offer)
    (front back pair price : Nat) : Prop :=
  Runs p bs c ∧ o.front c = front ∧ o.back c = back ∧ o.all c = pair ∧
  ∀ k : Nat, Fits (p.limit.work.toNat * 1000) (p.limit.tail.toNat * 1000) c o k ↔ k ≤ price

theorem quote_file (p : Plan) (bs : List Nat) (c : Caps) (o : Offer)
    (front back pair price : Nat) (ran : Runs p bs c)
    (room : Priceable (p.limit.work.toNat * 1000) (p.limit.tail.toNat * 1000) c o)
    (counts : o.front c = front ∧ o.back c = back ∧ o.all c = pair)
    (limit : ceiling (p.limit.work.toNat * 1000) (p.limit.tail.toNat * 1000) c o = price) :
    Quoted p bs c o front back pair price := by
  refine ⟨ran,counts.1,counts.2.1,counts.2.2,?_⟩
  intro k
  rw [← limit]
  exact frontier _ _ _ _ k room

#print axioms quote_file

#print axioms run_file

end Transfer
end ClockwingLower
