/- Transposing twice returns the original matrix. The identity function
   has the same property. Evaluate it at an asymmetric off-diagonal entry. -/
def counter : Values := fun i => if i = 4 then -1 else 0
def initial : Values := fun _ => 0

theorem wrong_permutation :
    Checked source ∧ ¬ Refines source "transpose[2]" (legal 2) (specification 2) := by
  refine ⟨verified,?_⟩
  rintro ⟨_,images,f,read,mem,named,ok⟩
  rw [expanded] at read
  cases read
  have found : f = Definition1.expected := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | rfl | (exact absurd named (by decide +kernel))
  subst f
  have allowedExample : legal 2 counter initial := by
    change allowed counter [0,1,2,3]
    simp only [allowed]
    decide +kernel
  have wrong := ((ok counter initial).2 allowedExample).2.1
  have diff : returned Definition1.Scan.program counter initial ≠
      (List.range (2*2)).map (fun i => (4*i,counter (4 * sourceIndex 2 i))) :=
    by decide +kernel
  exact diff wrong

#print axioms wrong_permutation
end Transpose
