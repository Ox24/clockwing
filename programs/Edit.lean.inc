namespace Edit
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

/-- An alignment consumes the two words in order. A gap on either side costs one.
    Matching symbols cost zero. Unequal symbols paired in a column cost one. -/
inductive Alignment : List Int → List Int → Int → Prop
  | empty : Alignment [] [] 0
  | left {a b n} (x : Int) : Alignment a b n → Alignment (a ++ [x]) b (1 + n)
  | right {a b n} (y : Int) : Alignment a b n → Alignment a (b ++ [y]) (1 + n)
  | pair {a b n} (x y : Int) : Alignment a b n →
      Alignment (a ++ [x]) (b ++ [y]) (n + if x = y then 0 else 1)

/-- This specification quantifies over complete alignments. It mentions no table,
    row, iteration count, register or choice of tie breaker. -/
def Optimal (a b : List Int) (n : Int) : Prop :=
  Alignment a b n ∧ ∀ k, Alignment a b k → n ≤ k

def charge (x y : Int) : Int :=
  if (if x = y then 1 else 0 : Int) = 1 then 0 else 1

theorem charge_spec (x y : Int) : charge x y = if x = y then 0 else 1 := by
  by_cases e : x = y <;> simp [charge, e]

/- Store lists in reverse while reasoning about the last column. A row is
   indexed by the second prefix. The previous row is supplied as a function. -/
def row (x start : Int) (above : List Int → Int) : List Int → Int
  | [] => start
  | y :: ys => min (above ys + charge x y)
      (1 + min (above (y :: ys)) (row x start above ys))

def price : List Int → List Int → Int
  | [] => fun ys => ↑ys.length
  | x :: xs => row x (1 + ↑xs.length) (price xs)

theorem no_left (ys : List Int) : price [] ys = ↑ys.length := by rfl
theorem no_right (xs : List Int) : price xs [] = ↑xs.length := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    change 1 + (xs.length : Int) = (↑(xs.length + 1) : Int)
    omega

theorem cell (x y : Int) (xs ys : List Int) :
    price (x::xs) (y::ys) =
      min (price xs ys + charge x y)
        (1 + min (price xs (y::ys)) (price (x::xs) ys)) := by rfl

theorem gap_left (x : Int) (xs ys : List Int) :
    price (x :: xs) ys ≤ 1 + price xs ys := by
  cases ys with
  | nil => rw [no_right, no_right, List.length_cons]; omega
  | cons y ys =>
    rw [cell]
    exact Int.le_trans (Int.min_le_right _ _) (Int.add_le_add_left (Int.min_le_left _ _) 1)

theorem gap_right (y : Int) (xs ys : List Int) :
    price xs (y :: ys) ≤ 1 + price xs ys := by
  cases xs with
  | nil => rw [no_left, no_left, List.length_cons]; omega
  | cons x xs =>
    rw [cell]
    exact Int.le_trans (Int.min_le_right _ _) (Int.add_le_add_left (Int.min_le_right _ _) 1)

theorem reverse_one (x : Int) : [x].reverse = [x] := by rfl

/-- Every possible alignment costs at least the table entry. -/
theorem lower {a b : List Int} {n : Int} (h : Alignment a b n) :
    price a.reverse b.reverse ≤ n := by
  induction h with
  | empty => exact Int.le_refl _
  | left x _ ih =>
    rw [List.reverse_append, reverse_one, List.singleton_append]
    exact Int.le_trans (gap_left x _ _) (Int.add_le_add_left ih 1)
  | right y _ ih =>
    rw [List.reverse_append, reverse_one, List.singleton_append]
    exact Int.le_trans (gap_right y _ _) (Int.add_le_add_left ih 1)
  | pair x y _ ih =>
    simp only [List.reverse_append, reverse_one, List.singleton_append, cell, charge_spec]
    exact Int.le_trans (Int.min_le_left _ _) (Int.add_le_add_right ih _)

/-- The table entry is itself the cost of a valid alignment. -/
theorem attained (xs ys : List Int) :
    Alignment xs.reverse ys.reverse (price xs ys) := by
  induction xs generalizing ys with
  | nil =>
    induction ys with
    | nil => exact Alignment.empty
    | cons y ys ih =>
      rw [List.reverse_cons, no_left, List.length_cons, Int.natCast_succ, Int.add_comm]
      exact Alignment.right y ih
  | cons x xs ih =>
    induction ys with
    | nil =>
      rw [List.reverse_cons, no_right, List.length_cons, Int.natCast_succ, Int.add_comm]
      specialize ih []
      rw [no_right] at ih
      exact Alignment.left x ih
    | cons y ys inner =>
      rw [cell]
      rcases Int.le_total (price xs ys + charge x y)
          (1 + min (price xs (y :: ys)) (price (x :: xs) ys)) with h | h
      · rw [Int.min_eq_left h, List.reverse_cons, List.reverse_cons, charge_spec]
        exact Alignment.pair x y (ih ys)
      · rw [Int.min_eq_right h]
        rcases Int.le_total (price xs (y :: ys)) (price (x :: xs) ys) with m | m
        · rw [Int.min_eq_left m, List.reverse_cons]
          exact Alignment.left x (ih (y :: ys))
        · rw [Int.min_eq_right m, List.reverse_cons (a := y)]
          exact Alignment.right y inner

theorem optimal (a b : List Int) : Optimal a b (price a.reverse b.reverse) := by
  refine ⟨?_, fun _ h => lower h⟩
  simpa only [List.reverse_reverse] using attained a.reverse b.reverse

#print axioms optimal
end Edit

namespace Edit
open ClockwingFront ClockwingContract ClockwingIR ClockwingLower.Logic LibraryProof
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def byteValue (x : Int) : Prop := 0 ≤ x ∧ x ≤ 255
def legal (a _old : Values) : Prop :=
  byteValue (a 0) ∧ byteValue (a 4) ∧ byteValue (a 8) ∧
  byteValue (a 12) ∧ byteValue (a 16) ∧ byteValue (a 20)

def first (a : Values) : List Int := [a 0, a 4, a 8]
def second (a : Values) : List Int := [a 12, a 16, a 20]

def specification (a _old : Values) (out next : Functions.Assignments) : Prop :=
  next = [] ∧ ∃ n, out = [(0,n)] ∧ Optimal (first a) (second a) n

-- End of shared specification.
def byOffset (image old : Values) (pc : Nat) (rs : List Int) : List Instr → Nat → Int
  | [], _ => 0
  | op :: _, 0 => value image old (readReg pc rs) op
  | op :: os, k+1 =>
      byOffset image old (pc+1) (value image old (readReg pc rs) op :: rs) os k

theorem byOffset_spec (a old : Values) (pc : Nat) (rs : List Int) (code : List Instr) (k : Nat) :
    ClockwingContract.actual a old pc rs code (pc+k) = byOffset a old pc rs code k := by
  induction code generalizing pc rs k with
  | nil => cases k <;> rfl
  | cons op os ih =>
    cases k with
    | zero => simp [ClockwingContract.actual, byOffset]
    | succ k =>
      have ne : pc + (k+1) ≠ pc := by omega
      simp only [ClockwingContract.actual, byOffset, if_neg ne]
      rw [show pc+(k+1) = pc+1+k by omega]
      exact ih _ _ _

theorem implementation (a old : Values) :
    Functions.returned Definition0.Scan.program a old =
      [(0, price (first a).reverse (second a).reverse)] := by
  change [(0, ClockwingContract.actual a old 0 [] Definition0.Scan.program (0+71))] =
    [(0, price [a 8, a 4, a 0] [a 20, a 16, a 12])]
  rw [byOffset_spec]
  dsimp only [Definition0.Scan.program,byOffset,value,readReg,calculate,List.getD,
    List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD,Nat.reduceAdd,Nat.sub_zero,
    Nat.reduceSub,price,row,charge,List.length_cons,List.length_nil,
    Int.natCast_succ,Int.natCast_zero,Int.reduceAdd]
  rfl

theorem exact_source : Functions.Refines source "edit" legal specification := by
  apply Functions.refines verified expanded Definition0.expected (by simp) (by decide +kernel)
  · intro a old
    change domain a old 0 [] Definition0.Scan.program ↔ _
    simp only [Definition0.Scan.program,domain,asks,and_true,true_and,legal,byteValue]
  · intro a old _
    exact ⟨rfl, _, implementation a old, optimal (first a) (second a)⟩

#print axioms implementation
#print axioms exact_source
end Edit
