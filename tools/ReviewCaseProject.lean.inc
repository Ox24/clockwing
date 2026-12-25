/- A refutation on linked text also applies to the exact constituent files. -/
namespace ReviewCase
open ClockwingFront ClockwingCase
set_option maxRecDepth 100000
#clockwing_files

theorem linked : ClockwingProject.assemble manifest files = some source := by decide +kernel
theorem project : ∃ src, ClockwingProject.assemble manifest files = some src ∧
    Reproduces src suite target slot ∧ ¬ Functions.Checked src :=
  ⟨source,linked,reproduced,refuted⟩
#print axioms linked
#print axioms project
end ReviewCase
