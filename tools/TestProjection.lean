/- Deliberately wrong observation trees must fail coverage even when
   both compared assignments happen to store zero in every field. -/
import Projection
set_option autoImplicit false
namespace TestProjection
open ClockwingIR ClockwingContract

-- A state update followed by an optional pair and a sibling flag.
def code : List Instr := [
  .literal 0, .next 0 0 0 1, .next 1 0 0 1, .write 0 0 0 1 true 0,
  .write 1 0 0 1 true 0, .write 2 0 0 3 false 0, .write 6 0 0 1 true 0]
def tags : ClockwingFront.Payloads := [(2,[(1,1)]),(4,[(3,1)]),(5,[(3,1)])]
def body := View.pair (.scalar 4) (.scalar 5)
def result := View.pair (.optional 3 body) (.scalar 6)
def both := View.pair (.optional 1 (.scalar 2)) result

example : result.covers false tags code = true := by decide +kernel
example : result.covers true tags code = false := by decide +kernel
example : both.covers true tags code = true := by decide +kernel
example : both.covers false tags code = false := by decide +kernel
example : result.covers false [] code = false := by decide +kernel
example : (View.proposal true tags code).covers true tags code = true := by decide +kernel

-- Omit, hide, reorder, duplicate or introduce a guard on a sibling.
example : (View.optional 3 body).covers false tags code = false := by decide +kernel
example : (View.optional 3 (.pair body (.scalar 6))).covers false tags code = false := by decide +kernel
example : (View.pair (.scalar 6) (.optional 3 body)).covers false tags code = false := by decide +kernel
example : (View.pair result (.scalar 6)).covers false tags code = false := by decide +kernel
example : result.covers false ((6,[(1,1)]) :: tags) code = false := by decide +kernel

-- Three nested tags. Omitting either outer guard is unsound.
def nested := View.optional 3 (.optional 4 (.optional 5 (.scalar 6)))
def chains : ClockwingFront.Payloads := [(4,[(3,1)]),(5,[(3,1),(4,1)]),(6,[(3,1),(4,1),(5,1)])]
example : nested.covers false chains code = true := by decide +kernel
example : nested.covers false ((6,[(4,1),(5,1)]) :: chains) code = false := by decide +kernel
example : nested.covers false ((6,[(3,1),(5,1)]) :: chains) code = false := by decide +kernel

example : ∀ a b, agree false (project chains a) (project chains b) 0 code ↔
    View.Same a b nested :=
  View.faithful nested false chains code (by decide +kernel)

-- A case numbered zero is active at zero. Its sibling uses the same tag
-- and a different value. Reusing the first condition for both is invalid.
def sumTags : ClockwingFront.Payloads := [(4,[(3,0)]),(5,[(3,1)])]
def cases (a b : Int) := View.pair (.scalar 3) (.pair (.arm 3 a (.scalar 4))
  (.pair (.arm 3 b (.scalar 5)) (.scalar 6)))
example : (cases 0 1).covers false sumTags code = true := by decide +kernel
example : (View.proposal false sumTags code).covers false sumTags code = true := by decide +kernel
example : (cases 1 0).covers false sumTags code = false := by decide +kernel
example : (cases 0 0).covers false sumTags code = false := by decide +kernel
example : ∀ a b, agree false (project sumTags a) (project sumTags b) 0 code ↔
    View.Same a b (cases 0 1) :=
  View.faithful _ _ _ _ (by decide +kernel)
-- Never introduce a test of a tag outside the observed writer set.
example : (View.proposal false [(4,[(1,0)])] code).covers false [(4,[(1,0)])] code = false :=
  by decide +kernel

end TestProjection
