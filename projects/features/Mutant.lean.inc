/- The client treats equal initial samples as evidence the rest of the
   block is constant. The range requirements and nine original checks
   miss a change in the third sample. -/
def counter : Values := fun i => if i = 8 then 2 else 1
def initial : Values := fun _ => 0

theorem missed_change :
    Checked source ∧ ¬ Refines source "summarize[3]" (legal 3) (specification 3) := by
  refine ⟨verified,?_⟩
  rintro ⟨_,images,f,read,mem,named,ok⟩
  rw [expanded] at read
  cases read
  have found : f = Definition9.expected := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | rfl | (exact absurd named (by decide +kernel))
  subst f
  have valid : legal 3 counter initial := by
    change bounded counter [0,1,2]
    simp only [bounded]
    decide +kernel
  have wrong := ((ok counter initial).2 valid).2.1
  have diff : returned Definition9.Scan.program counter initial ≠
      [(0,peak (sample counter) 3),(4,travel (sample counter) 3)] := by decide +kernel
  exact diff wrong

#print axioms missed_change
end Features
