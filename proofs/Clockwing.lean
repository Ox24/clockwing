/- Kernel-checked refinement for the closed direct WebAssembly backend.
   Build this module with lake build. The CLI assembles the same modules
   with the selected task, host bounds and file into one portable proof. -/
import Clockwing.Peak
import Clockwing.Rank
import Domain
import Latch
import Reading
import Register
import Labels
import Observation

#print axioms ClockwingLower.certify
#print axioms ClockwingLower.exact_maximum
#print axioms ClockwingLower.Transfer.decoded_transfer
#print axioms ClockwingLower.Transfer.schedulable
#print axioms ClockwingLower.Transfer.sharp_split
#print axioms ClockwingLower.Transfer.run_file
#print axioms ClockwingLower.Transfer.quote_file
#print axioms ClockwingLower.Transfer.full_cost
