/- External proof for a family of square matrices. The formula below
   indexes one flat argument image and observes every output byte offset.
   It does not evaluate the nested expressions of the source program. -/
namespace Transpose
open ClockwingFront ClockwingContract ClockwingIR ClockwingLower.Logic LibraryProof
open ClockwingFront.Functions
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

/-- At position k the new row index selects a column of the input. -/
def sourceIndex (n k : Nat) : Nat := k / n + n * (k % n)

theorem inside (n k : Nat) (pos : 0 < n) (lt : k < n * n) :
    sourceIndex n k < n * n := by
  have div := Nat.div_lt_of_lt_mul lt
  have next := Nat.mul_le_mul_left n (Nat.mod_lt k pos)
  rw [Nat.mul_succ] at next
  unfold sourceIndex
  omega

theorem undo (n k : Nat) (pos : 0 < n) (lt : k < n * n) :
    sourceIndex n (sourceIndex n k) = k := by
  have div := Nat.div_lt_of_lt_mul lt
  unfold sourceIndex
  rw [Nat.add_mul_div_left _ _ pos, Nat.add_mul_mod_self_left, Nat.div_eq_of_lt div,
      Nat.mod_eq_of_lt div, Nat.zero_add, Nat.mod_add_div]

theorem distinct (n i j : Nat) (pos : 0 < n) (hi : i < n * n) (hj : j < n * n)
    (same : sourceIndex n i = sourceIndex n j) : i = j := by
  have h := congrArg (sourceIndex n) same
  rw [undo n i pos hi,undo n j pos hj] at h
  exact h

def allowed (a : Values) : List Nat → Prop
  | [] => True
  | i :: is => (-128 ≤ a (4*i) ∧ a (4*i) ≤ 127) ∧ allowed a is

def legal (n : Nat) (a _old : Values) : Prop := allowed a (List.range (n*n))

def specification (n : Nat) (a _old : Values) (out next : Assignments) : Prop :=
  out = (List.range (n*n)).map (fun i => (4*i,a (4 * sourceIndex n i))) ∧ next = []

-- End of shared specification.

theorem exact_source (n : Nat) (lo : 1 ≤ n) (hi : n ≤ 4) :
    Refines source ("transpose[" ++ toString n ++ "]") (legal n) (specification n) := by
  have sizes : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases sizes with rfl | rfl | rfl | rfl
  · apply refines verified expanded Definition0.expected (by simp) (by decide +kernel)
    · intro a old
      change domain a old 0 [] Definition0.Scan.program ↔ allowed a [0]
      simp only [Definition0.Scan.program,domain,asks,and_true,true_and,allowed]
    · intro a old _
      exact ⟨rfl,rfl⟩
  · apply refines verified expanded Definition1.expected (by simp) (by decide +kernel)
    · intro a old
      change domain a old 0 [] Definition1.Scan.program ↔ allowed a [0,1,2,3]
      simp only [Definition1.Scan.program,domain,asks,and_true,true_and,allowed]
    · intro a old _
      exact ⟨rfl,rfl⟩
  · apply refines verified expanded Definition2.expected (by simp) (by decide +kernel)
    · intro a old
      change domain a old 0 [] Definition2.Scan.program ↔ allowed a [0,1,2,3,4,5,6,7,8]
      simp only [Definition2.Scan.program,domain,asks,and_true,true_and,allowed]
    · intro a old _
      exact ⟨rfl,rfl⟩
  · apply refines verified expanded Definition3.expected (by simp) (by decide +kernel)
    · intro a old
      change domain a old 0 [] Definition3.Scan.program ↔ allowed a [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
      simp only [Definition3.Scan.program,domain,asks,and_true,true_and,allowed]
    · intro a old _
      exact ⟨rfl,rfl⟩

#print axioms inside
#print axioms undo
#print axioms distinct
#print axioms exact_source
end Transpose
