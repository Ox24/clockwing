/- A witnessed maximum has two parts. No successful begin and matching
   finish after any finite prefix cost more. Some such calls from the
   actual initial state cost exactly that much. Both count stack steps. -/
import Clockwing.Coupled
set_option autoImplicit false
namespace ClockwingLower
open ClockwingTrace

def chargeBegin (b : Module) (h : Raw) (s : Stamp) :=
  count ⟨h, localize ⟨5,b.slots⟩ ⟨Begin.args s,clear,0⟩, []⟩ b.beginFn

def chargeFinish (b : Module) (h : Raw) (x : Word) :=
  let a : Regs := fun i => if i = 0 then x else 0
  count ⟨h, localize ⟨1,0⟩ ⟨a,clear,0⟩, []⟩ b.finishFn

def Occurs (b : Module) (n : Int) : Prop :=
  ∃ (ops : List Call) (vs : List Value) (h g k : Raw) (s : Stamp) (x v : Word),
    runRaw b (instantiate b) ops = some (h,vs) ∧
    invoke b h (.prepare s) = some (g,.i 0) ∧
    invoke b g (.finish x) = some (k,.i v) ∧
    (chargeBegin b h s : Int) + (chargeFinish b g x : Int) = n

def Maximum (b : Module) (n : Int) : Prop :=
  Occurs b n ∧ ∀ a : Int, Occurs b a → a ≤ n

theorem upper (p : Plan) (ok : Checked p) (a : Int) (hit : Occurs (lower p) a) :
    a ≤ joint p := by
  obtain ⟨ops,vs,h,g,k,s,x,v,prefixOk,firstOk,_,rfl⟩ := hit
  obtain ⟨m,ran,_⟩ := (correct p ok).2 ops
  rw [ran] at prefixOk
  cases prefixOk
  have hh := Begin.begin_call p m s ok.ops ok.beginLocals
  change Tree.call (localize (Begin.shape p) (Begin.enter m s).bank) _ (Begin.code p) = _ at firstOk
  rw [hh] at firstOk
  cases idle : m.pending with
  | true =>
    simp [Begin.official,idle] at firstOk
  | false =>
    simp only [Begin.official,idle, Bool.false_eq_true, if_false] at firstOk
    cases firstOk
    rw [← Int.natCast_add]
    exact coupled p m s m.input x ok idle

namespace Example

/-- Try one priming scan and a second scan on the zero image. Choose a
    stale sample exactly when reset on stale costs more than acceptance.
    This is a sufficient test for sharpness, never a premise of upper. -/
def seed : Stamp := ⟨0,0,1,0,0⟩
def later (p : Plan) : Stamp :=
  ⟨1,1,1,if p.targets.length < 3 then p.limit.fresh else 0,0⟩

def prime (p : Plan) := Finish.completed p (Begin.staged p (start p) seed) 1

def tally (p : Plan) : Nat :=
  charge (Begin.body p) (.lit 0) (Begin.enter (prime p) (later p)) +
    Finish.price p (Begin.staged p (prime p) (later p)).scratch 1

theorem paid (p : Plan) (ok : Checked p) :
    pairTicks p (prime p) (later p) (prime p).input 1 = tally p := by
  rw [pairTicks, Finish.exact_ticks _ _ _ ok rfl, Begin.ticks, Begin.code,
    counted_function (Begin.shape p) p.table (Begin.enter (prime p) (later p))
      (Begin.body p) (.lit 0) ok.beginLocals rfl _ _ (Begin.begin_effect _ _ _ ok.ops)]
  rfl

theorem issue (p : Plan) (ok : Checked p) (m : Memory) (st : Stamp) (idle : m.pending = false) :
    invoke (lower p) (pack m p.table) (.prepare st) =
      some (pack (Begin.staged p m st) p.table,.i 0) := by
  have h := Begin.begin_call p m st ok.ops ok.beginLocals
  simp only [Begin.official,idle,Bool.false_eq_true,if_false] at h
  exact h

theorem endJob (p : Plan) (ok : Checked p) (m : Memory) (x : Word) (busy : m.pending = true) :
    invoke (lower p) (pack m p.table) (.finish x) =
      some (pack (Finish.completed p m x) p.table,.i (verdict p.limit m.scratch x)) := by
  have h := Finish.finish_call p m x ok.targets ok.finishLocals
  simp only [Finish.official,busy,if_true] at h
  exact h

theorem reachable (p : Plan) (ok : Checked p) : Occurs (lower p) (tally p) := by
  let v := verdict p.limit (Begin.staged p (start p) seed).scratch 1
  let g := Begin.staged p (prime p) (later p)
  refine ⟨[.prepare seed,.finish 1],[.i 0,.i v],pack (prime p) p.table,pack g p.table,
    pack (Finish.completed p g 1) p.table,later p,1,verdict p.limit g.scratch 1,
    ?_,issue p ok (prime p) (later p) rfl,endJob p ok g 1 rfl,?_⟩
  · rw [init_memory,runRaw, issue p ok (start p) seed rfl]
    simp [runRaw]
    rw [endJob p ok (Begin.staged p (start p) seed) 1#32 rfl]
    rfl
  · rw [← Int.natCast_add, ← paid _ ok]
    rfl

theorem sharp (p : Plan) (ok : Checked p) (w : (tally p : Int) = joint p) :
    Maximum (lower p) (joint p) := by
  refine ⟨?_,upper p ok⟩
  rw [← w]
  exact reachable p ok

#print axioms upper
#print axioms sharp

end Example
end ClockwingLower
