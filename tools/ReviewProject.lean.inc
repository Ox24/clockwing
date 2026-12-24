/- Fixed extension to Review.lean for a source project. -/
namespace Review
open ClockwingFront
set_option maxRecDepth 100000
#clockwing_files

theorem linked : ClockwingProject.assemble manifest files = some source := by decide +kernel
theorem structured : Functions.read source = some image := by decide +kernel
theorem project : ∃ src, ClockwingProject.assemble manifest files = some src ∧
    Functions.read src = some image ∧
    Delivered src profile binary limits ∧ FirstScan.Possible src profile binary :=
  ⟨source,linked,structured,result⟩
#print axioms linked
#print axioms structured
#print axioms project
end Review
