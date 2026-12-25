/- Source-only contract review. Input arrives through #clockwing_contract
   as lists of numbers. The proof driver selects a fixed scope and conclusion. -/
import Projection
import ReviewInput
import Intervals
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 50000
set_option Elab.async false
namespace ReviewContract
open ClockwingFront ClockwingContract ClockwingIR ClockwingLower.Logic
#clockwing_contract

theorem code : ClockwingFront.read source = some image := by decide +kernel
theorem layout : validLayout image.inputs image.outputs image.states image.code = true := by
  decide +kernel
theorem listed : image.code = listing := by decide +kernel
theorem tags : image.payloads = payloads := by decide +kernel

theorem safe (ports state : Values) : Safe listing ports state := by
  first
  | apply ClockwingBounds.automatic <;> decide +kernel
  | unfold listing; clockwing_remaining
  | apply ClockwingBounds.safe
    · decide +kernel
    · first
      | exact fun _ => ClockwingBounds.plain _ _ _ _ _ (by decide +kernel)
      | dsimp only [listing,ClockwingBounds.Checks,ClockwingBounds.explicit,ClockwingLower.Logic.domain,
          ClockwingLower.Logic.value,ClockwingLower.Logic.readReg,ClockwingLower.Logic.asks,
          calculate,List.getD,List.getElem?_cons_zero,List.getElem?_cons_succ,
          Option.getD,Nat.reduceAdd,Nat.sub_zero,Nat.reduceSub]
        try simp only [true_and,and_true]
        all_goals first | clockwing_comparisons | clockwing_scalar | clockwing_predicates
  | simp only [listing,Safe,ClockwingIR.walk,List.getD,List.getElem?_cons_zero,List.getElem?_cons_succ,
      Option.getD, ClockwingIR.calculate,Nat.sub_zero,Nat.reduceSub]
    first | simp [truncDiv, fits] <;> omega | simp only [truncDiv,fits,true_and] <;> omega

/-- Field order is declaration order. Addresses can differ from positions. -/
def lookup (fields : List Field) (values : List Int) : Values :=
  fun i => ((fields.zip values).find? fun pair => pair.1.addr == i).map Prod.snd |>.getD 0

noncomputable def timed : Bool := match listing with
  | .clock _ :: _ => true
  | _ => false

noncomputable def ports (xs : List Int) : Values :=
  fun k => if timed && k == 128 then xs.headD 0
           else lookup image.inputs (if timed then xs.drop 1 else xs) k

noncomputable def initial : Values := lookup image.states (image.states.map Field.seed)

theorem feasible : seeded initial listing ∧ domain (ports sample) initial 0 [] listing := by
  decide +kernel

theorem valid : Valid source image := by
  refine ⟨code,isolation image (by decide +kernel),layout,?_,?_⟩
  · rw [listed]
    exact safe
  · rw [listed]
    exact ⟨ports sample,initial,feasible⟩

#print axioms code
#print axioms listed
#print axioms layout
#print axioms safe
#print axioms feasible
#print axioms valid
