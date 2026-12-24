/- Each projection in the independent expander is the identity on the
   arm that observes its value. This lemma covers mathematical integers,
   including comparisons at both endpoints of the machine range. -/
import FunctionRanges
set_option autoImplicit false
namespace ClockwingFront.Functions
open ClockwingIR

def compareOp : Binary → Bool
  | .eq | .ne | .lt | .le | .gt | .ge => true
  | _ => false

theorem reverseComparison (k : Binary) (x v : Int) (ok : compareOp k) :
    calculate k x v = calculate (reverseOp k) v x := by
  cases k <;> simp [compareOp,calculate,reverseOp] at * <;> omega

theorem selected (k : Binary) (yes : Bool) (x lo hi v : Int)
    (before : lo ≤ x ∧ x ≤ hi)
    (active : calculate k x v = if yes then 1 else 0) :
    let r := interval (if yes then k else complement k) lo hi v
    lo ≤ r.1 ∧ r.1 ≤ x ∧ x ≤ r.2 ∧ r.2 ≤ hi := by
  cases k <;> cases yes <;> simp [calculate,interval,complement] at active ⊢ <;>
    omega

def projection (x lo hi l h : Int) : Int :=
  if l > h || (l == lo && h == hi) then x
  else if l == h then l
  else
    let a := if l > lo then max x l else x
    if h < hi then min a h else a

theorem narrowing_identity (k : Binary) (yes : Bool) (x lo hi v : Int)
    (before : lo ≤ x ∧ x ≤ hi)
    (active : calculate k x v = if yes then 1 else 0) :
    let r := interval (if yes then k else complement k) lo hi v
    projection x lo hi r.1 r.2 = x := by
  have tight := selected k yes x lo hi v before active
  suffices ∀ l h : Int, lo ≤ l ∧ l ≤ x ∧ x ≤ h ∧ h ≤ hi → projection x lo hi l h = x from
    this _ _ tight
  intro l h guard
  simp only [projection, beq_iff_eq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  omega

#print axioms narrowing_identity
#print axioms reverseComparison
end ClockwingFront.Functions
