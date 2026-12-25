/- Append only to the function proof for fixed.cw or specified.cw from the same
   checkout. All starting cells, returned fields and staged writes are
   part of the mathematical statement. -/
namespace Window
open ClockwingFront ClockwingContract ClockwingIR ClockwingLower.Logic LibraryProof
open ClockwingFront.Functions
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def bit (x : Int) : Prop := 0 ≤ x ∧ x ≤ 1
def stable (s : Values) : Prop := bit (s 0) ∧ bit (s 1)
def valid (a : Values) := bit (a 0)
def legal (a s : Values) := valid a ∧ stable s

def detect (x y z : Int) : Int := if x = 1 ∧ y = 1 ∧ z = 1 then 1 else 0
def specification (a s : Values) (out next : Assignments) : Prop :=
  out = [(0,detect (s 0) (s 1) (a 0))] ∧ next = [(0,s 1),(1,a 0)]

def answers (x y : Int) : List Values → List Assignments
  | [] => []
  | a :: xs => [(0,detect x y (a 0))] :: answers y (a 0) xs

abbrev body := Definition0.Scan.program
def empty : Values := fun _ => 0

theorem admissible (a s : Values) : domain a s 0 [] body ↔ legal a s := by
  simp only [body,Definition0.Scan.program,domain,asks,true_and,and_true,legal,
    valid,stable,bit,and_assoc]

private theorem step (a s : Values) (input : valid a) (inv : stable s) :
    domain a s 0 [] body ∧ goals a s 0 [] body := by
  have pre := (admissible a s).mpr ⟨input,inv⟩
  exact ⟨pre,included source verified _ expanded Definition0.expected (by simp) a s pre⟩

-- End of shared specification.

theorem implementation (a s : Values) (ok : legal a s) :
    specification a s (returned body a s) (updates body a s) := by
  have value : min (min (s 0) (s 1)) (a 0) = detect (s 0) (s 1) (a 0) := by
    unfold legal valid stable bit at ok
    unfold detect
    split <;> omega
  exact ⟨congrArg (fun v => [(0,v)]) value, rfl⟩

theorem exact_source : Refines source "push" legal specification := by
  apply refines verified expanded Definition0.expected (by simp) (by decide +kernel)
  · exact admissible
  · exact implementation

theorem history {s last : Values} {xs : List Values} {ys : List Assignments}
    (run : Completed body s xs ys last) :
    ys = answers (s 0) (s 1) xs := by
  induction run with
  | done => rfl
  | @call a old _ _ _ allowed _ _ ih =>
    rw [(implementation a old ((admissible a old).mp allowed)).1, ih]
    rfl

/-- This covers every output of every finite input history, starting
    with two zero bits. Each input must itself be a bit. -/
theorem every_history :
    Checked source ∧
    ∃ (images : List Image) (f : Image), units source = some images ∧ f ∈ images ∧
      f.header.name = key "push" ∧ seeded empty f.code ∧
      ∀ xs : List Values, (∀ a ∈ xs, valid a) →
        ∃ last, Completed f.code empty xs (answers 0 0 xs) last ∧ stable last := by
  refine ⟨verified,_,Definition0.expected,expanded,by simp,by decide +kernel,
    by decide +kernel,?_⟩
  intro xs h
  have safe : ∀ a old, valid a → stable old →
      domain a old 0 [] body ∧ goals a old 0 [] body ∧
        stable (commit old (updates body a old)) := by
    intro a old v inv
    obtain ⟨pre,sound⟩ := step a old v inv
    exact ⟨pre,sound,inv.2,v⟩
  obtain ⟨ys,s,run,ok⟩ := histories valid stable safe xs h empty
    (by unfold stable bit empty; decide +kernel)
  have eq : ys = answers 0 0 xs := history run
  subst ys
  exact ⟨s,run,ok⟩

#print axioms exact_source
#print axioms history
#print axioms every_history
end Window
