/- The declared-state claim can be false while a seeded program has
   no failing test. The fixed reader supplies data only. -/
import ReviewInput
import Counterexample

set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 50000
set_option Elab.async false
open ClockwingFront ClockwingContract ClockwingIR ClockwingLower.Logic
open ClockwingFront.Functions ClockwingCase ClockwingReview.Library

namespace Rails
#clockwing_library

noncomputable def unit : Image := images[0]'(by decide)
noncomputable abbrev body := unit.code

theorem parsed : units source = some [unit] := by decide +kernel
theorem ready : Prepared [unit] examples := by decide +kernel
theorem named : unit.header.name = key "rails" := by decide +kernel

-- Arbitrary cells (0,0) meet the input and state ranges, but violate the postcondition.
def zero : Values := fun _ => 0
theorem declared_fails : ¬ Checked source := by
  intro ok
  have bad : first zero zero 0 [] body = some 8 := by decide +kernel
  exact (failed bad).invalid (included source ok _ parsed unit (by simp)
    zero zero (by decide +kernel))

def bit (x : Int) := 0 ≤ x ∧ x ≤ 1
def valid (a : Values) := bit (a 0)
def inv (s : Values) := bit (s 0) ∧ bit (s 1) ∧ s 0 + s 1 = 1

theorem seed : inv (initial unit) := by
  unfold inv bit
  decide +kernel

theorem admitted (a s : Values) :
    domain a s 0 [] body ↔ valid a ∧ bit (s 0) ∧ bit (s 1) := by
  change (bit (a 0) ∧ bit (s 0) ∧ bit (s 1) ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True) ↔ _
  simp [valid]

theorem preserves (a s : Values) (v : valid a) (ok : inv s) :
    domain a s 0 [] body ∧ goals a s 0 [] body ∧
      inv (commit s (updates body a s)) := by
  refine ⟨(admitted a s).mpr ⟨v,ok.1,ok.2.1⟩,?_,?_⟩
  · have ne : s 0 ≠ s 1 := by unfold inv at ok; omega
    let x := if s 0 ≠ s 1 then (1:Int) else 0
    change True ∧ True ∧ True ∧ ClockwingIR.fits x ∧ ClockwingIR.fits (1 - a 0) ∧ bit (a 0) ∧
      bit (1 - a 0) ∧ bit x ∧ x = 1 ∧ True
    unfold valid bit at v
    simp [x, ne, ClockwingIR.fits, bit] <;> omega
  · change bit (a 0) ∧ bit (1 - a 0) ∧ a 0 + (1 - a 0) = 1
    unfold valid bit at v
    unfold bit
    omega

/-- All Boolean sequences have successful runs. -/
theorem every_history (xs : List Values) (accepted : ∀ a ∈ xs, valid a) :
    ∃ ys last, Completed body (initial unit) xs ys last ∧ inv last :=
  histories valid inv preserves xs accepted _ seed

theorem invariant {s last : Values} {xs : List Values} {ys : List Assignments}
    (run : Completed body s xs ys last) (h : inv s) : inv last := by
  induction run with
  | done => exact h
  | @call a old _ _ _ dom _ _ ih =>
    exact ih (preserves a old ((admitted a old).mp dom).1 h).2.2

/-- No sequence in a test can reproduce any violation of these bytes. -/
theorem no_case (test : List Nat) (id slot : Nat) :
    ¬ Reproduces source test id slot := by
  rintro ⟨items,i,xs,row,old,ys,read,mem,_,_,_,_,run,pre,bad⟩
  rw [parsed] at read
  cases read
  simp only [List.mem_singleton] at mem
  subst i
  exact bad.invalid (preserves _ old ((admitted _ _).mp pre).1 (invariant run seed)).2.1

#print axioms parsed
#print axioms ready
#print axioms named
#print axioms declared_fails
#print axioms every_history
#print axioms no_case
end Rails
