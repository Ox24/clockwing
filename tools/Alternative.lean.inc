noncomputable def inputCount := image.inputs.length + if timed then 1 else 0
theorem lengths : context.length = inputCount + image.states.length ∧
    assignment.length = image.outputs.length + image.states.length := by decide +kernel

noncomputable def previous := lookup image.states (context.drop inputCount)
noncomputable def chosen := actual (ports context) previous 0 [] listing
noncomputable def other : Values := fun pc =>
  match listing[pc]? with
  | some (.write k ..) => lookup image.outputs assignment k
  | some (.next k ..) => lookup image.states (assignment.drop image.outputs.length) k
  | _ => 0

theorem witness : Open source incl rawView (ports context) previous chosen other := by
  refine ⟨image,valid,?_⟩
  rw [listed,tags]
  decide +kernel

theorem alternatives : ¬ Decided source incl rawView :=
  no_agreement source incl rawView _ _ _ _ witness
#print axioms lengths
#print axioms witness
#print axioms alternatives
theorem values : ¬ View.Determines source shape :=
  fun h => alternatives ((View.corresponds interpretation).mpr h)
#print axioms values
end ReviewContract
