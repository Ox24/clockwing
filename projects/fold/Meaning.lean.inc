/- Append to the grouped verification of decimal.cw and advance.cw.
   The predicates below describe the values of the original ordered arguments.
   The proof uses the register semantics of the two independently parsed texts. -/
namespace FoldMeaning
open ClockwingFront ClockwingContract ClockwingIR ClockwingLower.Logic
open ClockwingFront.Functions
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 50000
set_option Elab.async false

def digits (a _ : Values) : Prop :=
  (0 ≤ a 0 ∧ a 0 ≤ 9) ∧ (0 ≤ a 4 ∧ a 4 ≤ 9) ∧
  (0 ≤ a 8 ∧ a 8 ≤ 9) ∧ (0 ≤ a 12 ∧ a 12 ≤ 9)

def number (a : Values) : Int :=
  [a 0,a 4,a 8,a 12].foldl (fun x d => 10*x+d) 0

def decoder (a _ : Values) (out next : Assignments) : Prop :=
  out = [(0,number a)] ∧ next = [] ∧ 0 ≤ number a ∧ number a ≤ 9999 ∧
    number a / 1000 = a 0 ∧ number a / 100 % 10 = a 4 ∧
    number a / 10 % 10 = a 8 ∧ number a % 10 = a 12

theorem digits_back (a old : Values) (ok : digits a old) :
    0 ≤ number a ∧ number a ≤ 9999 ∧
    number a / 1000 = a 0 ∧ number a / 100 % 10 = a 4 ∧
    number a / 10 % 10 = a 8 ∧ number a % 10 = a 12 := by
  unfold digits at ok
  simp only [number,List.foldl_cons,List.foldl_nil]
  omega

section
open GroupProof.Document1.LibraryProof
theorem decimal : Refines source "decimal" digits decoder := by
  apply refines verified expanded Definition0.expected (by simp) (by decide +kernel)
  · intro a old
    change domain a old 0 [] Definition0.Scan.program ↔ digits a old
    simp only [digits,Definition0.Scan.program,domain,asks,and_true,true_and,and_assoc]
  · intro a old legal
    exact ⟨rfl,rfl,digits_back a old legal⟩
end

def byte (a _ : Values) : Prop := 0 ≤ a 0 ∧ a 0 ≤ 255

def shift (a _ : Values) (out next : Assignments) : Prop :=
  out = [(0,a 0 + 128)] ∧ next = []

theorem count (is : List Nat) (x : Int) :
    is.foldl (fun s _ => s + 1) x = x + (is.length : Int) := by
  induction is generalizing x with
  | nil => simp
  | cons i is ih =>
    rw [List.foldl_cons,ih,List.length_cons]
    omega

section
open GroupProof.Document2.LibraryProof
theorem advance : Refines source "advance" byte shift := by
  apply refines verified expanded Definition0.expected (by simp) (by decide +kernel)
  · intro a old
    change domain a old 0 [] Definition0.Scan.program ↔ byte a old
    simp only [byte,Definition0.Scan.program,domain,asks,and_true,true_and]
  · intro a old _
    refine ⟨?_,rfl⟩
    change [(0,(List.range 128).foldl (fun s _ => s+1) (a 0))] = _
    rw [count,List.length_range]
    rfl
end

#print axioms digits_back
#print axioms decimal
#print axioms count
#print axioms advance
end FoldMeaning
