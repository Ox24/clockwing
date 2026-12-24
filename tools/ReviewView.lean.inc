/- Build an untrusted tree, check its writer set and every enclosing tag
   against the original source, then apply structural equality. -/
noncomputable def shape : View := View.proposal incl (if rawView then [] else payloads) listing
theorem interpretation : View.Represents source incl rawView shape := by
  apply View.represents source incl rawView image shape code
  rw [listed,tags]
  decide +kernel
#print axioms interpretation
