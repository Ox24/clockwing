/- A single external specification for every member of center.cw.
   Append to "clockwing verify programs/center.cw --lean". -/
namespace Center
open ClockwingFront ClockwingContract ClockwingIR ClockwingLower.Logic LibraryProof
open ClockwingFront.Functions
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

abbrev Signal := Nat → Int

def accumulate (is : List Nat) (x : Signal) (start : Int) : Int :=
  is.foldl (fun s i => s + x i) start

def total (n : Nat) (x : Signal) : Int := accumulate (List.range n) x 0

def bias (n : Nat) (x : Signal) : Int := (total n x).tdiv (n : Int)

/-- An induction over arbitrary ordered sample positions. -/
theorem translate (is : List Nat) (x y : Signal) (b p q : Int)
    (all : ∀ i ∈ is, y i = x i - b) :
    accumulate is y q = accumulate is x p - (is.length : Int) * b + (q - p) := by
  induction is generalizing p q with
  | nil => simp [accumulate]; omega
  | cons i is ih =>
    change accumulate is y (q + y i) =
      accumulate is x (p + x i) - ((is.length+1 : Nat) : Int) * b + (q - p)
    rw [ih (p + x i) (q + y i) (fun j h => all j (List.mem_cons_of_mem _ h)),
        Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    have := all i List.mem_cons_self
    omega

/-- Mathematical content of both postconditions, for any positive length.
    The second uses signed remainder for division truncated toward zero. -/
theorem determined (n : Nat) (positive : 0 < n) (x y : Signal)
    (diff : ∀ i < n, y i - y 0 = x i - x 0)
    (sum : total n y = (total n x).tmod (n : Int)) :
    ∀ i < n, y i = x i - bias n x := by
  have shift : ∀ i ∈ List.range n, y i = x i - (x 0 - y 0) := by
    intro i hi
    have := diff i (List.mem_range.mp hi)
    omega
  have count := translate (List.range n) x y (x 0 - y 0) 0 0 shift
  rw [List.length_range, Int.sub_self, Int.add_zero] at count
  change total n y = total n x - (n : Int) * (x 0 - y 0) at count
  have eq : x 0 - y 0 = bias n x := by
    apply Int.eq_of_mul_eq_mul_left (show (n : Int) ≠ 0 by omega)
    have identity := Int.tmod_add_tdiv (total n x) (n : Int)
    unfold bias
    omega
  intro i hi
  rw [← eq]
  exact shift i (List.mem_range.mpr hi)

def sample (a : Values) (i : Nat) := a (4*i)

def bounded (a : Values) : List Nat → Prop
  | [] => True
  | i :: is => (-32768 ≤ sample a i ∧ sample a i ≤ 32767) ∧ bounded a is

def legal (n : Nat) (a _old : Values) : Prop := bounded a (List.range n)

def writes (n : Nat) (x : Signal) (offset : Int) : Assignments :=
  (List.range n).map fun i => (4*i,x i - offset)

def specification (n : Nat) (a _old : Values) (out next : Assignments) : Prop :=
  out = writes n (sample a) (bias n (sample a)) ∧ next = []

/-- Coverage of the original source domain and equality of the complete
    sequence of output and state writes, including their offsets. -/
theorem exact_source (n : Nat) (lo : 1 ≤ n) (hi : n ≤ 4) :
    Refines source ("center[" ++ toString n ++ "]") (legal n) (specification n) := by
  have sizes : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases sizes with rfl | rfl | rfl | rfl
  · apply refines verified expanded Definition4.expected (by simp) (by decide +kernel)
    · intro a old
      change domain a old 0 [] Definition4.Scan.program ↔ bounded a [0]
      simp only [Definition4.Scan.program,domain,asks,and_true,true_and,bounded,sample]
    · intro a old _
      unfold specification bias
      rw [← ClockwingBounds.quotient_eq]
      exact ⟨rfl,rfl⟩
  · apply refines verified expanded Definition5.expected (by simp) (by decide +kernel)
    · intro a old
      change domain a old 0 [] Definition5.Scan.program ↔ bounded a [0,1]
      simp only [Definition5.Scan.program,domain,asks,and_true,true_and,bounded,sample]
    · intro a old _
      unfold specification bias
      rw [← ClockwingBounds.quotient_eq]
      exact ⟨rfl,rfl⟩
  · apply refines verified expanded Definition6.expected (by simp) (by decide +kernel)
    · intro a old
      change domain a old 0 [] Definition6.Scan.program ↔ bounded a [0,1,2]
      simp only [Definition6.Scan.program,domain,asks,and_true,true_and,bounded,sample]
    · intro a old _
      unfold specification bias
      rw [← ClockwingBounds.quotient_eq]
      exact ⟨rfl,rfl⟩
  · apply refines verified expanded Definition7.expected (by simp) (by decide +kernel)
    · intro a old
      change domain a old 0 [] Definition7.Scan.program ↔ bounded a [0,1,2,3]
      simp only [Definition7.Scan.program,domain,asks,and_true,true_and,bounded,sample]
    · intro a old _
      unfold specification bias
      rw [← ClockwingBounds.quotient_eq]
      exact ⟨rfl,rfl⟩

#print axioms translate
#print axioms determined
#print axioms exact_source
end Center
