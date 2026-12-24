/- The delivered file is checked in both directions. The parser sees
   only the bytes. Its result has exactly the behavior and measured
   costs proved for the independently lowered controller. -/
import Clockwing.Normalize
import Clockwing.Decode
import Clockwing.Invariant
set_option autoImplicit false
namespace ClockwingLower
open ClockwingTrace

theorem normalized_init (b : Module) : instantiate (normalize b) = instantiate b := rfl

theorem normalized_begin (b : Module) (h : Raw) (s : Stamp) :
    chargeBegin (normalize b) h s = chargeBegin b h s := (same_flat _ _).2

theorem normalized_finish (b : Module) (h : Raw) (x : Word) :
    chargeFinish (normalize b) h x = chargeFinish b h x := (same_flat _ _).2

theorem normalized_occurs (b : Module) (n : Int) :
    Occurs (normalize b) n ↔ Occurs b n := by
  simp only [Occurs,normalized_init,normalized_calls,normalized_call,normalized_begin,normalized_finish]

theorem normalized_budget (p : Plan) (b : Module) (n : Int) (ok : Budget p b n) :
    Budget p (normalize b) n := by
  intro m st other e idle
  obtain ⟨wait,out,v,startOk,pending,endOk,done,limit⟩ := ok m st other e idle
  refine ⟨wait,out,v,?_,pending,?_,done,?_⟩
  · rw [normalized_call]
    exact startOk
  · rw [normalized_call]
    exact endOk
  · simp only [normalize,(same_flat b.beginFn _).2,(same_flat b.finishFn _).2]
    exact limit

/-- The semantics of the artifact quantified over all finite host
    histories. Neither a solver result nor the Rust compiler is a premise. -/
def Certified (p : Plan) (bs : List Nat) (n : Int) : Prop :=
  encode (lower p) = bs ∧
  ∃ b, Decode.read bs = some b ∧ Refines p b ∧ Logic.Enforced p b ∧
    Logic.Delivers p b ∧ Budget p b n ∧ (∀ a, Occurs b a → a ≤ n)

theorem certify (p : Plan) (ok : Logic.Verified p) (bs : List Nat)
    (serialized : encode (lower p) = bs)
    (decoded : Decode.read bs = some (normalize (lower p))) :
    Certified p bs (joint p) := by
  refine ⟨serialized,normalize (lower p),decoded,?_,?_,?_,
    normalized_budget p _ _ (budget p ok.plan),?_⟩
  · have h := correct p ok.plan
    refine ⟨h.1,?_⟩
    simp only [normalized_init,normalized_calls]
    exact h.2
  · simp only [Logic.Enforced,normalized_init,normalized_calls,normalized_call]
    exact Logic.enforced p ok
  · simp only [Logic.Delivers,normalized_call]
    exact Logic.delivers _ ok.plan ok.typed ok.contract
  · intro a hit
    exact upper p ok.plan a ((normalized_occurs _ _).mp hit)

/-- A separate conclusion about the bytes alone, justified only if
    two actual scans from zero-filled input attain the reported bound. -/
def Exact (bs : List Nat) (n : Int) : Prop :=
  ∃ b, Decode.read bs = some b ∧ Maximum b n

theorem exact_maximum (p : Plan) (ok : Checked p) (bs : List Nat)
    (decoded : Decode.read bs = some (normalize (lower p)))
    (witness : (Example.tally p : Int) = joint p) : Exact bs (joint p) := by
  refine ⟨normalize (lower p),decoded,?_⟩
  simp only [Maximum,normalized_occurs]
  exact Example.sharp p ok witness

#print axioms certify
#print axioms exact_maximum

end ClockwingLower
