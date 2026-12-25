/- Check the association between each nested requirement and its owner.
   All mutations keep the instructions and cell ownership unchanged. -/
namespace NestedChecks
open ClockwingFront ClockwingState
def program := LibraryProof.Definition1.expected

theorem owns_both : owned program = true := by decide +kernel
theorem unmarked : owned {program with invariants := [(16,21),(3,23)]} = false :=
  by decide +kernel
theorem sibling : owned {program with invariants := [(7,21),(16,12),(3,23)]} = false :=
  by decide +kernel
theorem parent : owned {program with invariants := [(7,23),(16,21),(3,23)]} = false :=
  by decide +kernel
theorem value : owned {program with invariants := [(7,11),(16,21),(3,23)]} = false :=
  by decide +kernel
theorem same_shape : matchesAll {program with invariants := [(7,21),(16,12),(3,23)]} = false :=
  by decide +kernel

#print axioms owns_both
#print axioms unmarked
#print axioms sibling
#print axioms parent
#print axioms value
#print axioms same_shape
end NestedChecks
