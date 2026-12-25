/- The annotations must refer to the entry and staged copies of the *same*
   predicate. These changes do not modify the declared source. -/
namespace RejectState
open ClockwingFront.Functions ClockwingState
def original := LibraryProof.Definition0.expected

theorem correct : matchesAll original = true := by decide +kernel
theorem not_postcondition :
    matchesAll {original with invariants := [(4,12)]} = false := by decide +kernel
theorem not_value :
    matchesAll {original with invariants := [(3,10)]} = false := by decide +kernel
theorem not_backwards :
    matchesAll {original with invariants := [(10,4)]} = false := by decide +kernel
theorem not_missing :
    matchesAll {original with invariants := [(4,999)]} = false := by decide +kernel
theorem not_duplicate :
    matchesAll {original with code := original.code ++ [.next 0 0 0 1]} = false := by decide +kernel
theorem not_an_input :
    matchesAll {original with code := original.code.set 1 (.input 0 0 1 true)} = false :=
  by decide +kernel
theorem not_equal :
    matchesAll {original with code := original.code.set 9 (.binary .eq 7 8)} = false :=
  by decide +kernel

#print axioms correct
#print axioms not_postcondition
#print axioms not_value
#print axioms not_backwards
#print axioms not_missing
#print axioms not_duplicate
#print axioms not_an_input
#print axioms not_equal
end RejectState
