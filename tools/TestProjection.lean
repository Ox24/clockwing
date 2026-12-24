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
def tags : ClockwingFront.Payloads := [(2,[1]),(4,[3]),(5,[3])]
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
example : result.covers false ((6,[1]) :: tags) code = false := by decide +kernel

-- Three nested tags. Omitting either outer guard is unsound.
def nested := View.optional 3 (.optional 4 (.optional 5 (.scalar 6)))
def chains : ClockwingFront.Payloads := [(4,[3]),(5,[3,4]),(6,[3,4,5])]
example : nested.covers false chains code = true := by decide +kernel
example : nested.covers false ((6,[4,5]) :: chains) code = false := by decide +kernel
example : nested.covers false ((6,[3,5]) :: chains) code = false := by decide +kernel

example : ∀ a b, agree false (project chains a) (project chains b) 0 code ↔
    View.Same a b nested :=
  View.faithful nested false chains code (by decide +kernel)

end TestProjection
