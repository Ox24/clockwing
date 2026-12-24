theorem unique : Unique incl listing := by
  first
  | apply sufficient
    intro image old a b
    simp only [incl,listing,constraints,explicitRequirement,domain,agree,observed,
      writer,value,readReg,asks,promises,calculate,List.getD,
      List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD,
      Nat.reduceAdd,Nat.sub_zero,Nat.reduceSub,true_and,and_true,if_true,Bool.false_eq_true,if_false]
    all_goals clockwing_boolean
  | intro image old a b
    simp only [incl, listing, seeded, domain, ClockwingContract.permits, computed, Different, agree, observed,
      writer, value, readReg, asks, promises, calculate, List.getD,
      List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD,
      Nat.reduceAdd,Nat.sub_zero,Nat.reduceSub,true_and,and_true,if_true,Bool.false_eq_true,if_false]
    all_goals first | simp [truncDiv,fits] <;> omega | simp only [truncDiv,fits] <;> omega

theorem determined : Decided source incl :=
  decided source incl image valid (by rw [listed]; exact unique)
#print axioms unique
#print axioms determined
end ReviewContract
