/-- A constant answer on unequal inputs meets both source postconditions,
    but the pair [1,1,1] and [2,2,2] needs three edits. -/
def exampleInput : Values := fun i => if i < 12 then 1 else 2
def initial : Values := fun _ => 0
theorem wrong_distance : Functions.Checked source ∧
    ¬ Functions.Refines source "edit" legal specification := by
  refine ⟨verified,?_⟩
  rintro ⟨_,images,f,read,mem,_,ok⟩
  rw [expanded] at read
  cases read
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  subst f
  have answer := ((ok exampleInput initial).2
    (by unfold legal byteValue exampleInput; decide +kernel)).2
  obtain ⟨_,n,write,aligned,_⟩ := answer
  have one : Functions.returned Definition0.Scan.program exampleInput initial =
      [(0,1)] := by decide +kernel
  change Functions.returned Definition0.Scan.program exampleInput initial = [(0,n)] at write
  rw [one] at write
  have h : n = 1 := by simpa using write.symm
  have lowerBound := lower aligned
  rw [h] at lowerBound
  have cost : price (first exampleInput).reverse (second exampleInput).reverse = 3 :=
    by decide +kernel
  rw [cost] at lowerBound
  omega

#print axioms wrong_distance
end Edit
