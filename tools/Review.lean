/- Standalone recheck of source, assumptions and executable. This fixed proof
   script receives three files as data through the ReviewInput module. -/
import ReviewInput
import Intervals
import FirstScan
import Clockwing.GuestState
import Clockwing.GuestSharing
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 50000
set_option Elab.async false
namespace Review
open ClockwingFront ClockwingIR ClockwingLower
#clockwing_input

theorem code : ClockwingFront.read source = some image := by decide +kernel
theorem config : Host.read profile = some host := by decide +kernel
theorem budget : Host.passes host image = true := by decide +kernel
theorem ownership : owned image = true := by decide +kernel
theorem layout : validLayout image.inputs image.outputs image.states image.code = true := by decide +kernel
theorem listed : image.code = listing := by decide +kernel
noncomputable def plan := build image host
theorem safe (ports state : Nat → Int) : Safe listing ports state := by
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

#print axioms safe
theorem verified : Logic.Verified plan := by
  constructor
  · constructor <;> decide +kernel
  · unfold Logic.Typed; decide +kernel
  · decide +kernel
  · intro ports state
    change ClockwingIR.Safe image.code ports state
    rw [listed]
    exact safe ports state

theorem encoded : ClockwingLower.encode (lower plan) = binary := by decide +kernel
theorem decoded : Decode.read binary = some (normalize (lower plan)) := by rfl
theorem cut : Cut.Screen plan boundary := by constructor <;> decide +kernel
noncomputable def limits : Transfer.Caps := ⟨front,back,total⟩
theorem counts : Transfer.validCaps plan boundary = limits := by rfl
theorem artifact : Certified plan binary limits.pair := by
  have pair : (limits.pair : Int) = joint plan := by decide +kernel
  rw [pair]
  exact certify plan verified binary encoded decoded
theorem service : Transfer.Runs plan binary limits := by
  rw [← counts]
  exact Transfer.run_file plan verified binary _ decoded
    (Transfer.protected_transfer plan boundary verified cut binary decoded) (by decide +kernel)

theorem feasible : FirstScan.Possible source profile binary := by
  refine ⟨image,host,stampOffset,sampleBytes,code,config,?_,?_⟩
  · decide +kernel
  · apply FirstScan.succeeds_of_reference plan binary limits.pair _ artifact
    decide +kernel

theorem result : Delivered source profile binary limits ∧ FirstScan.Possible source profile binary :=
  ⟨delivered _ _ _ _ image host plan code config ownership budget layout rfl verified artifact service,
   feasible⟩

theorem invariants : ClockwingState.Guest.Protected source profile binary :=
  ClockwingState.Guest.protected_file code config rfl verified artifact (by decide +kernel)

theorem sharing : ClockwingSharing.Guest.Preserved source profile binary limits :=
  ClockwingSharing.Guest.preserved code (by decide +kernel) result.1

#print axioms sharing
#print axioms invariants
#print axioms code
#print axioms config
#print axioms verified
#print axioms encoded
#print axioms decoded
#print axioms feasible
#print axioms result
end Review
