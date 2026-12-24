/- An input manifest and frozen files are bound to the same checked text. -/
namespace ReviewLibrary
open ClockwingFront
set_option maxRecDepth 100000
#clockwing_files

theorem linked : ClockwingProject.assemble manifest files = some source := by decide +kernel
theorem project : ∃ src, ClockwingProject.assemble manifest files = some src ∧
    Functions.Checked src := ⟨source,linked,verified⟩
#print axioms linked
#print axioms project
end ReviewLibrary
