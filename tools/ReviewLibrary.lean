/- This fixed proof consumes only source bytes and optional initial
   arguments. It checks every definition, including each family member. -/
import ReviewInput
import LibraryReview
import Retention
import Invariants
import Sharing
import Intervals
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 50000
set_option Elab.async false
namespace ReviewLibrary
open ClockwingFront ClockwingIR ClockwingReview.Library
#clockwing_library

theorem parsed : Functions.units source = some images := by decide +kernel
theorem nonempty : images ≠ [] := by decide +kernel
theorem prepared : Prepared images examples := by decide +kernel
theorem listed : images.map Image.code = listings := by decide +kernel

theorem safe : AllSafe listings := by
  simp only [listings,AllSafe,and_true]
  repeat' apply And.intro
  all_goals
    intro ports state
    first
    | apply ClockwingBounds.automatic <;> decide +kernel
    | clockwing_remaining
    | apply ClockwingBounds.safe
      · decide +kernel
      · first
        | exact fun _ => ClockwingBounds.plain _ _ _ _ _ (by decide +kernel)
        | dsimp only [ClockwingBounds.Checks,ClockwingBounds.explicit,ClockwingLower.Logic.domain,
            ClockwingLower.Logic.value,ClockwingLower.Logic.readReg,ClockwingLower.Logic.asks,
            calculate,List.getD,List.getElem?_cons_zero,List.getElem?_cons_succ,
            Option.getD,Nat.reduceAdd,Nat.sub_zero,Nat.reduceSub]
          try simp only [true_and,and_true]
          all_goals first | clockwing_comparisons | clockwing_scalar | clockwing_predicates
    | simp only [Safe,ClockwingIR.walk,List.getD,List.getElem?_cons_zero,List.getElem?_cons_succ,
        Option.getD, ClockwingIR.calculate,Nat.sub_zero,Nat.reduceSub]
      first | simp [truncDiv, fits] <;> omega | simp only [truncDiv,fits,true_and] <;> omega

theorem verified : Functions.Checked source :=
  checked parsed nonempty prepared listed safe

theorem retained : ClockwingHorizon.Certified source := ClockwingHorizon.certified verified

theorem invariants : ClockwingState.Certified source :=
  ClockwingState.certified parsed (by decide +kernel) verified

theorem sharing : ClockwingSharing.Certified source :=
  ClockwingSharing.certified parsed (by decide +kernel) verified

theorem slots : (Functions.expandedUnits source).map (fun ps => ps.map Functions.Expansion.numbers) =
    some assignments := by decide +kernel

#print axioms slots
#print axioms sharing
#print axioms parsed
#print axioms nonempty
#print axioms prepared
#print axioms listed
#print axioms safe
#print axioms verified
#print axioms retained
#print axioms invariants
end ReviewLibrary
