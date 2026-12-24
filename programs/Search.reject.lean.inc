/- In the edited program the extra requirement excludes key 7. The
   implementation satisfies its own source contract on the smaller
   domain. The unmodified external specification requires this call. -/
def omitted : Values := fun i => if i = 16 then 7 else 0

theorem excluded_key : Functions.Checked source ∧
    ¬ Functions.Refines source "find" legal specification := by
  refine ⟨verified,?_⟩
  rintro ⟨_,images,f,read,mem,_,ok⟩
  rw [expanded] at read
  cases read
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  subst f
  have required := (ok omitted (fun _ => 0)).1.mpr
    (by unfold legal symbol omitted; decide +kernel)
  have impossible : ¬domain omitted (fun _ => 0) 0 [] Definition0.Scan.program :=
    by decide +kernel
  exact impossible required

#print axioms excluded_key
end Search
