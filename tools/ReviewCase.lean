/- The complete fixed proof for one source unit. It contains no compiler
   output, supplied theorem or solver model. -/
import ReviewInput
import Counterexample

set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 50000
set_option Elab.async false
namespace ReviewCase
open ClockwingFront ClockwingCase
#clockwing_case

theorem reproduced : Reproduces source suite target slot := sound (by decide +kernel)
theorem refuted : ¬ Functions.Checked source := refutes reproduced
#print axioms reproduced
#print axioms refuted
end ReviewCase
