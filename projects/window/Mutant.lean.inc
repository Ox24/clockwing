/- The mutant always resets the older bit. It still satisfies the
   single-call output postcondition. Show the difference at the first
   reachable run of three ones. -/
def one : Values := fun _ => 1
def shift (s : Values) := commit s (updates body one s)
def misses : List Assignments := [[(0,0)],[(0,0)],[(0,0)]]

theorem lost_sample : Checked source ∧
    seeded empty body ∧
    Completed body empty [one,one,one] misses (shift (shift (shift empty))) ∧
    misses ≠ answers 0 0 [one,one,one] := by
  have v : valid one := by unfold valid one bit; decide +kernel
  obtain ⟨p0,g0⟩ := step one empty v (by unfold stable bit empty; decide +kernel)
  obtain ⟨p1,g1⟩ := step one (shift empty) v (by unfold stable bit; decide +kernel)
  obtain ⟨p2,g2⟩ := step one (shift (shift empty)) v (by unfold stable bit; decide +kernel)
  exact ⟨verified,by decide +kernel,
    .call p0 g0 (.call p1 g1 (.call p2 g2 (.done _))),by decide +kernel⟩

#print axioms lost_sample
end Window
