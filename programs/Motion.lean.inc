/- Append to the output of "clockwing verify programs/motion.cw --lean".
   The source postcondition states what happens to each child result.
   This independent specification checks which argument reaches each
   child, both cell updates and a property of entire call histories. -/
namespace Motion
open ClockwingFront ClockwingContract ClockwingIR ClockwingLower.Logic LibraryProof
open ClockwingFront.Functions
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def axis (x : Int) : Prop := -32768 ≤ x ∧ x ≤ 32767
def valid (a : Values) : Prop := axis (a 0) ∧ axis (a 4)
def stable (old : Values) : Prop := axis (old 0) ∧ axis (old 1)
def legal (a old : Values) : Prop := valid a ∧ stable old

def specification (a old : Values) (out next : Assignments) : Prop :=
  out = [(0,a 0 - old 0),(4,a 4 - old 1)] ∧ next = [(0,a 0),(1,a 4)]

-- End of shared specification.

abbrev body := Definition1.Scan.program

theorem admissible (a old : Values) : domain a old 0 [] body ↔ legal a old := by
  simp only [body,Definition1.Scan.program,domain,asks,true_and,and_true,legal,
    valid,stable,axis,and_assoc]

theorem implementation (a old : Values) :
    specification a old (returned body a old) (updates body a old) := ⟨rfl,rfl⟩

theorem exact_source : Refines source "motion" legal specification := by
  apply refines verified expanded Definition1.expected (by simp) (by decide +kernel)
  · exact admissible
  · exact fun a old _ => implementation a old

/-- Sum each coordinate separately. Missing or extra fields in a
    returned record would already contradict implementation. -/
def totals : List Assignments → Int × Int
  | [] => (0,0)
  | [(0,x),(4,y)] :: tail => (x + (totals tail).1,y + (totals tail).2)
  | _ :: _ => (0,0)

def endpoint (initial : Int × Int) : List Values → Int × Int
  | [] => initial
  | a :: xs => endpoint (a 0,a 4) xs

private theorem next (a old : Values) :
    let s := commit old (updates body a old)
    s 0 = a 0 ∧ s 1 = a 4 := ⟨rfl,rfl⟩

private theorem step (a old : Values) (input : valid a) (inv : stable old) :
    domain a old 0 [] body ∧ goals a old 0 [] body ∧
        stable (commit old (updates body a old)) := by
  have pre := (admissible a old).mpr ⟨input,inv⟩
  have safe := included source verified _ expanded Definition1.expected (by simp) a old pre
  exact ⟨pre,safe,input⟩

/-- Telescoping starts from the actual old cells. No bound on history
    length, periodic release assumption or time measurement occurs here. -/
theorem accumulated {s last : Values} {xs : List Values} {ys : List Assignments}
    (calls : Completed body s xs ys last) :
    (last 0,last 1) = endpoint (s 0,s 1) xs ∧
    totals ys = (last 0 - s 0,last 1 - s 1) := by
  induction calls with
  | done => simp [endpoint,totals]
  | @call a old last xs ys _ _ _ ih =>
    obtain ⟨endEq,sumEq⟩ := ih
    obtain ⟨x,y⟩ := next a old
    rw [x,y] at endEq sumEq
    constructor
    · exact endEq
    · rw [(implementation a old).1,totals,sumEq]
      apply Prod.ext <;> simp only <;> omega

/-- For every finite list of valid points, an execution from initialized
    cells exists. Its accumulated output is exactly the last point, or
    the origin for the empty list. Completed.deterministic fixes every
    intermediate reply as well as the final state. -/
theorem reconstruction :
    Checked source ∧
    ∃ (images : List Image) (f : Image), units source = some images ∧
      f ∈ images ∧ f.header.name = key "motion" ∧
      seeded (fun _ => 0) f.code ∧
      ∀ xs : List Values, (∀ a ∈ xs, valid a) →
        ∃ ys last, Completed f.code (fun _ => 0) xs ys last ∧
          stable last ∧ totals ys = endpoint (0,0) xs := by
  refine ⟨verified,_,Definition1.expected,expanded,by simp,by decide +kernel,
    by decide +kernel,?_⟩
  intro xs h
  obtain ⟨ys,s,run,ok⟩ := histories valid stable step xs h (fun _ => 0)
    (by unfold stable axis; decide +kernel)
  obtain ⟨hEnd,hSum⟩ := accumulated run
  exact ⟨ys,s,run,ok,by rw [hSum,Int.sub_zero,Int.sub_zero,hEnd]⟩

#print axioms exact_source
#print axioms accumulated
#print axioms reconstruction
end Motion
