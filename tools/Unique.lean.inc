theorem unique : Unique incl (if rawView then [] else payloads) listing := by
  first
  | apply sufficient
    intro image old a b
    simp only [incl,rawView,payloads,project,Nat.reduceBEq,listing,constraints,explicitRequirement,domain,agree,observed,
      writer,value,readReg,asks,promises,calculate,List.getD,
      List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD,
      Nat.reduceAdd,Nat.sub_zero,Nat.reduceSub,true_and,and_true,if_true,Bool.false_eq_true,if_false]
    all_goals first | (simp only [masked]; first | clockwing_choices | clockwing_boolean) | clockwing_boolean
  | intro image old a b
    simp only [incl,rawView,payloads,project,masked,Nat.reduceBEq,listing, seeded, domain, ClockwingContract.permits, computed, Different, agree, observed,
      writer, value, readReg, asks, promises, calculate, List.getD,
      List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD,
      Nat.reduceAdd,Nat.sub_zero,Nat.reduceSub,true_and,and_true,if_true,Bool.false_eq_true,if_false]
    all_goals first | simp [truncDiv,fits] <;> omega | simp only [truncDiv,fits] <;> omega

theorem determined : Decided source incl rawView :=
  decided source incl rawView image valid (by rw [listed,tags]; exact unique)
#print axioms unique
#print axioms determined
theorem values : View.Determines source shape :=
  (View.corresponds interpretation).mp determined
#print axioms values
end ReviewContract
