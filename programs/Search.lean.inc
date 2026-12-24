/- Append to the output of "clockwing verify programs/search.cw --lean".
   The handwritten specification uses Lean's own List.idxOf?. The claim
   also fixes the otherwise invisible payload of a miss to zero. -/
namespace Search
open ClockwingFront ClockwingContract ClockwingIR ClockwingLower.Logic LibraryProof
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def encode (atIndex : Nat) : Option Nat → Functions.Assignments
  | none => [(0,0),(1,0)]
  | some i => [(0,1),(1,Int.ofNat (atIndex+i))]

def symbol (x : Int) : Prop := 0 ≤ x ∧ x ≤ 7
def legal (a _old : Values) : Prop :=
  symbol (a 0) ∧ symbol (a 4) ∧ symbol (a 8) ∧ symbol (a 12) ∧ symbol (a 16)

def specification (a _old : Values) (out next : Functions.Assignments) : Prop :=
  out = encode 0 ([a 0,a 4,a 8,a 12].idxOf? (a 16)) ∧ next = []

-- End of shared specification.

/- The straight-line computation represents early return with control
   value 3. Its other two fields are the tag and the index. -/
structure Cursor where
  control : Int
  tag : Int
  index : Int

def eqFlag (x y : Int) : Int := if x = y then 1 else 0
def choose (c x y : Int) : Int := if c = 1 then x else y

def visit (c : Cursor) (i : Nat) (x needle : Int) : Cursor :=
  let active := eqFlag c.control 0
  let hit := eqFlag x needle
  ⟨choose active (choose hit 3 0) (max c.control 1),
   choose active (choose hit 1 c.tag) c.tag,
   choose active (choose hit (Int.ofNat i) c.index) c.index⟩

def walk (needle : Int) (c : Cursor) (i : Nat) : List Int → Functions.Assignments
  | [] =>
    let active := eqFlag c.control 0
    [(0,choose active 0 c.tag),(1,choose active 0 c.index)]
  | x :: tail => walk needle (visit c i x needle) (i+1) tail

/-- After a match the remaining instructions leave the answer intact,
    including in the presence of later duplicates. -/
theorem frozen (needle : Int) (atIndex i : Nat) (xs : List Int) :
    walk needle ⟨3,1,Int.ofNat atIndex⟩ i xs = encode atIndex (some 0) := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rw [walk]
    exact ih (i+1)

/-- This argument is independent of the four-element specialization. -/
theorem first_index (needle : Int) (i : Nat) (xs : List Int) :
    walk needle ⟨0,0,0⟩ i xs = encode i (xs.idxOf? needle) := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rw [walk, List.idxOf?, List.findIdx?_cons]
    by_cases h : x = needle
    · subst x
      simp only [beq_self_eq_true, if_true]
      have hit : visit ⟨0,0,0⟩ i needle needle = ⟨3,1,Int.ofNat i⟩ := by
        simp [visit,choose,eqFlag]
      rw [hit]
      exact frozen needle i (i+1) xs
    · have miss : visit ⟨0,0,0⟩ i x needle = ⟨0,0,0⟩ := by
        simp [visit,choose,eqFlag,h]
      rw [miss,ih,List.idxOf?]
      simp only [beq_iff_eq, h, if_false]
      cases xs.findIdx? (fun x => x == needle) with
      | none => rfl
      | some n => simp [encode,Nat.add_assoc,Nat.add_comm, Nat.add_left_comm]

/-- Check the complete list of output writes by definitional equality.
    The compiler has simplified the first iteration, in particular both
    arms of its index selection are literal zero. -/
def start (x needle : Int) : Cursor :=
  ⟨choose (eqFlag x needle) 3 0, choose (eqFlag x needle) 1 0,0⟩

theorem implementation (a old : Values) :
    Functions.returned Definition0.Scan.program a old =
      encode 0 ([a 0,a 4,a 8,a 12].idxOf? (a 16)) := by
  change walk (a 16) (start (a 0) (a 16)) 1 [a 4,a 8,a 12] = _
  have init : start (a 0) (a 16) = visit ⟨0,0,0⟩ 0 (a 0) (a 16) := by
    simp [start,visit,choose,eqFlag]
  rw [init]
  exact first_index (a 16) 0 [a 0,a 4,a 8,a 12]

theorem exact_source : Functions.Refines source "find" legal specification := by
  apply Functions.refines verified expanded Definition0.expected (by simp) (by decide +kernel)
  · intro a old
    change domain a old 0 [] Definition0.Scan.program ↔ _
    simp only [Definition0.Scan.program,domain,asks,and_true, true_and,legal,symbol]
  · intro a old _
    exact ⟨implementation a old, rfl⟩

#print axioms first_index
#print axioms implementation
#print axioms exact_source
end Search
