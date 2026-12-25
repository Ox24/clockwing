/- The first violated instruction promise is shared by the independent
   counterexample reader and the register reuse proof. -/
import Clockwing.Semantics
set_option autoImplicit false
namespace ClockwingCase
open ClockwingIR ClockwingLower.Logic

private def obligation (r : Values) (x : Int) (op : Instr) :
    Decidable (promises r x op) := by
  cases op with
  | binary b i j => cases b <;> simp only [promises,ClockwingIR.fits] <;> infer_instance
  | _ => simp only [promises,ClockwingIR.fits] <;> infer_instance

/-- First violated promise, including individual copies of an inlined
    operation. A false precondition is handled separately by domain. -/
def first (a old : Values) (n : Nat) (rs : List Int) : List Instr → Option Nat
  | [] => none
  | op :: os =>
    let r := readReg n rs
    let x := value a old r op
    letI := obligation r x op
    if promises r x op then first a old (n+1) (x :: rs) os else some n

theorem all_promises (a old : Values) (n : Nat) (rs : List Int) (ops : List Instr) :
    first a old n rs ops = none ↔ goals a old n rs ops := by
  induction ops generalizing n rs with
  | nil => simp [first, goals]
  | cons op os ih =>
    simp only [first,goals]
    split <;> simp_all only [false_iff, true_and, false_and, reduceCtorEq, not_false_eq_true]

end ClockwingCase
