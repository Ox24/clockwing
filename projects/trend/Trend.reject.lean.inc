/- Append after the shared definitions in Trend.lean.inc.
   The altered classifier accepts 12 as a rise. The external requirement
   calls for a stable trend at both endpoints of the neutral interval. -/
open LibraryProof

def edge : Values := fun i => if i = 0 then 12 else 0
def initial : Values := fun _ => 0

theorem different_threshold :
    Checked source ∧
    returned Definition0.Scan.program edge initial = [(0,3)] ∧
    classify (edge 0) = 1 ∧ ¬ computesTrend source := by
  refine ⟨verified,by decide +kernel,rfl,?_⟩
  rintro ⟨_,images,f,read,mem,_,ok⟩
  rw [expanded] at read
  cases read
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  subst f
  have wrong := ((ok edge initial).2 (by unfold edge; decide +kernel)).2.1
  have distinct : returned Definition0.Scan.program edge initial ≠ [(0,classify (edge 0))] :=
    by decide +kernel
  exact distinct wrong

#print axioms different_threshold
end SamplePath
