/- Small positive and negative checks of the certificate relation.
   The compiler is not invoked. None of these examples uses native_decide. -/
import Sharing
import Intervals
set_option autoImplicit false
namespace SharingChecks
open ClockwingIR ClockwingSharing ClockwingBounds ClockwingLower.Logic ClockwingCase

private def test (ops : List Instr) (ids : List Nat) (code : List Instr) :=
  validate 0 0 [] [] ops ids code

private def source : List Instr :=
  [.input 0 (-2) 2 false, .literal 2, .binary .sub 0 1, .binary .sub 0 1,
    .binary .eq 2 3, .check 4, .write 0 3 (-4) 0 false 0, .next 0 2 (-4) 0]
private def code : List Instr :=
  [.input 0 (-2) 2 false, .literal 2, .binary .sub 0 1, .binary .eq 2 2,
    .check 3, .write 0 2 (-4) 0 false 0, .next 0 2 (-4) 0]
private def ids := [0,1,2,2,3,4,5,6]

theorem agrees : test source ids code = true := by decide +kernel
theorem different_operand : test source [0,1,2,1,3,4,5,6] code = false := by decide +kernel
theorem noncommutative : test (source.set 3 (.binary .sub 1 0)) ids code = false := by decide +kernel
theorem stale_slot : test source ids (code.set 3 (.binary .eq 2 3)) = false := by decide +kernel
theorem missing_write : test source ids code.dropLast = false := by decide +kernel
theorem wrong_write : test source ids (code.set 5 (.write 4 2 (-4) 0 false 0)) = false := by decide +kernel
theorem extra : test source ids (code ++ [.check 3]) = false := by decide +kernel
theorem truncated : test source ids.dropLast code = false := by decide +kernel
theorem bad_source : test [.inv 0] [0] [.inv 0] = false := by decide +kernel
theorem dropped_pre : test [.literal 1,.require 0,.require 0] [0,1,1]
    [.literal 1,.require 0] = false := by decide +kernel
theorem dropped_check : test [.literal 1,.check 0,.check 0] [0,1,1]
    [.literal 1,.check 0] = false := by decide +kernel
theorem dropped_post : test [.literal 1,.ensure 0,.ensure 0] [0,1,1]
    [.literal 1,.ensure 0] = false := by decide +kernel
theorem dropped_initial : test [.old 0 0 1 0,.old 0 0 1 0] [0,0]
    [.old 0 0 1 0] = false := by decide +kernel
theorem dropped_next : test [.literal 1,.next 0 0 0 1,.next 0 0 0 1] [0,1,1]
    [.literal 1,.next 0 0 0 1] = false := by decide +kernel
theorem dropped_store : test [.literal 1,.write 0 0 0 1 true 0,.write 0 0 0 1 true 0] [0,1,1]
    [.literal 1,.write 0 0 0 1 true 0] = false := by decide +kernel

-- Even if the mathematical division has a value, a zero divisor must
-- trigger the original failure at slot two.
private def divs : List Instr := [.literal 3,.literal 0,.binary .div 0 1,.binary .div 0 1]
theorem division : test divs [0,1,2,2] divs.dropLast = true ∧
    first (fun _ => 0) (fun _ => 0) 0 [] divs = some 2 ∧
    first (fun _ => 0) (fun _ => 0) 0 [] divs.dropLast = some 2 := by decide +kernel

private def product (r : Nat) : List Instr :=
  [.input 0 (-128) 127 false, .input 4 (-128) 127 false, .binary .mul 0 r,
   .literal 0, .binary .ge 2 3, .check 4]
theorem diagonal : Always 0 [] (product 0) = true := by decide +kernel
theorem equal_ranges : Always 0 [] (product 1) = false := by decide +kernel
theorem negative : first (fun i => if i = 0 then -1 else 1) (fun _ => 0)
    0 [] (product 1) = some 5 := by decide +kernel
theorem too_wide : Valid 0 [] [.input 0 (-46341) 46341 false,.binary .mul 0 0] = false := by decide +kernel
theorem fits : Valid 0 [] [.input 0 (-46340) 46340 false,.binary .mul 0 0] = true := by decide +kernel
end SharingChecks
