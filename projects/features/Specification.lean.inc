/- The client contains only range postconditions. This separate requirement
   specifies *which* values it must return for every signed-byte input.
   Append to "clockwing verify projects/features/app.cwp --lean". -/
namespace Features
open ClockwingFront ClockwingContract ClockwingIR ClockwingLower.Logic LibraryProof
open ClockwingFront.Functions
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

abbrev Signal := Nat → Int

def sample (a : Values) (i : Nat) := a (4*i)
def magnitude (z : Int) := max 0 (max z (0-z))

theorem absolute (z : Int) : magnitude z = (z.natAbs : Int) := by
  simp only [magnitude,Int.max_def]
  split <;> split <;> omega

/-- Largest absolute value in the first n positions. -/
def peak (x : Signal) : Nat → Int
  | 0 => 0
  | 1 => magnitude (x 0)
  | n+2 => max (peak x (n+1)) (magnitude (x (n+1)))

/-- Total variation on an ordered finite interval. -/
def travel (x : Signal) : Nat → Int
  | 0 | 1 => 0
  | 2 => magnitude (x 1 - x 0)
  | n+3 => travel x (n+2) + magnitude (x (n+2) - x (n+1))

theorem translate (x : Signal) (b : Int) (n : Nat) :
    travel (fun i => x i + b) n = travel x n := by
  have cancel (u v : Int) : u+b-(v+b) = u-v := by omega
  induction n with
  | zero => rfl
  | succ n ih =>
    match n with
    | 0 => rfl
    | 1 => simp [travel,cancel]
    | k+2 =>
      change _ + magnitude (x (k+2) + b - (x (k+1) + b)) =
        travel x (k+2) + magnitude (x (k+2) - x (k+1))
      rw [ih,cancel]

def bounded (a : Values) : List Nat → Prop
  | [] => True
  | i :: is => (-128 ≤ sample a i ∧ sample a i ≤ 127) ∧ bounded a is

def legal (n : Nat) (a _old : Values) : Prop := bounded a (List.range n)

def specification (n : Nat) (a _old : Values) (out next : Assignments) : Prop :=
  out = [(0,peak (sample a) n),(4,travel (sample a) n)] ∧ next = []

-- End of shared specification.

/-- Includes every return write, its byte offset, the absence of state
    writes and equality of the source and mathematical input domains. -/
theorem exact_source (n : Nat) (lo : 2 ≤ n) (hi : n ≤ 4) :
    Refines source ("summarize[" ++ toString n ++ "]") (legal n) (specification n) := by
  have sizes : n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases sizes with rfl | rfl | rfl
  · apply refines verified expanded Definition8.expected (by simp) (by decide +kernel)
    · intro a old
      change domain a old 0 [] Definition8.Scan.program ↔ bounded a [0,1]
      simp only [Definition8.Scan.program,domain,asks,and_true,true_and,bounded,sample]
    · intro a old _
      unfold specification
      rw [← translate (sample a) 128 2]
      exact ⟨rfl,rfl⟩
  · apply refines verified expanded Definition9.expected (by simp) (by decide +kernel)
    · intro a old
      change domain a old 0 [] Definition9.Scan.program ↔ bounded a [0,1,2]
      simp only [Definition9.Scan.program,domain,asks,and_true,true_and,bounded,sample]
    · intro a old _
      unfold specification
      rw [← translate (sample a) 128 3]
      exact ⟨rfl,rfl⟩
  · apply refines verified expanded Definition10.expected (by simp) (by decide +kernel)
    · intro a old
      change domain a old 0 [] Definition10.Scan.program ↔ bounded a [0,1,2,3]
      simp only [Definition10.Scan.program,domain,asks,and_true,true_and,bounded,sample]
    · intro a old _
      unfold specification
      rw [← translate (sample a) 128 4]
      exact ⟨rfl,rfl⟩

#print axioms absolute
#print axioms translate
#print axioms exact_source
end Features
