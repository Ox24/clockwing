/- The edited dx child receives p.y. Both children still obey their
   source contracts and the parent still returns both child results.
   The same external specification is refuted at (1,0) from zero. -/
def point : Values := fun i => if i = 0 then 1 else 0
def initial : Values := fun _ => 0

theorem wrong_axis : Checked source ∧
    ¬ Refines source "motion" legal specification := by
  refine ⟨verified,?_⟩
  rintro ⟨_,images,f,read,mem,named,ok⟩
  rw [expanded] at read
  cases read
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with e | e
  · subst f
    have wrongName : Definition0.expected.header.name ≠ key "motion" :=
      by decide +kernel
    exact wrongName named
  · subst f
    have answer := (ok point initial).2
      (by unfold legal valid stable axis point initial; decide +kernel)
    have wrong : returned Definition1.Scan.program point initial ≠
        [(0,point 0 - initial 0),(4,point 4 - initial 1)] := by decide +kernel
    exact wrong answer.2.1

#print axioms wrong_axis
end Motion
