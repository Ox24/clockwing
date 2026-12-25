/- Check the proof plan as data. The only proof code is this fixed file
   and the local checker modules. Untrusted files are never imported. -/
import ReviewInput
import Intervals
set_option autoImplicit false
set_option maxHeartbeats 96000000
set_option maxRecDepth 100000
set_option Elab.async false
namespace ReviewGroup
open ClockwingFront ClockwingIR ClockwingReview.Library ClockwingReview.Group
#clockwing_group

theorem parsed : agrees [] documents = true := by decide +kernel
theorem assigned : work documents = proposed := by decide +kernel
theorem prepared : Prepared proposed examples := by decide +kernel
theorem listed : proposed.map Image.code = listings := by decide +kernel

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

theorem verified : Verified [] documents :=
  ClockwingReview.Group.checked parsed assigned prepared listed safe

#print axioms parsed
#print axioms assigned
#print axioms prepared
#print axioms listed
#print axioms safe
#print axioms verified
end ReviewGroup
