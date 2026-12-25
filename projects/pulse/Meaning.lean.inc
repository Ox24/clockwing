/- Append to the ordinary library proof of pulse.cw. The source contract
   relates the three returned fields. The external requirement derives
   all three from the eight actual input bytes. -/
namespace Pulse
open ClockwingFront ClockwingContract ClockwingIR ClockwingLower.Logic LibraryProof
open ClockwingFront.Functions
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

def power (a : Values) (k : Nat) :=
  let i := a (4*k)
  let q := a (16+4*k)
  i*i + q*q

def total (p : Nat → Int) : Int := p 0 + p 1 + p 2 + p 3
def peak (p : Nat → Int) : Int := max (max (max (p 0) (p 1)) (p 2)) (p 3)

theorem nonnegative (a : Values) (k : Nat) : 0 ≤ power a k := by
  have sq (v : Int) : 0 ≤ v * v := by
    by_cases h : 0 ≤ v
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  exact Int.add_nonneg (sq _) (sq _)

/-- A strict majority of the energy must lie in one complex sample.
    Two equal peaks containing half the energy each do not count. -/
theorem burst (a : Values) :
    2 * peak (power a) > total (power a) ↔
      ∃ k, k < 4 ∧ 2 * power a k > total (power a) := by
  let p := power a
  change 2 * peak p > total p ↔ ∃ k, k < 4 ∧ 2 * p k > total p
  unfold peak
  constructor
  · intro h
    by_cases a0 : 2*p 0 > total p
    · exact ⟨0,by decide,a0⟩
    by_cases a1 : 2*p 1 > total p
    · exact ⟨1,by decide,a1⟩
    by_cases a2 : 2*p 2 > total p
    · exact ⟨2,by decide,a2⟩
    exact ⟨3,by decide,by omega⟩
  · rintro ⟨k,lt,big⟩
    have : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> omega

theorem unique (a : Values) (j k : Nat) (hj : j < 4) (hk : k < 4)
    (bj : 2 * power a j > total (power a))
    (bk : 2 * power a k > total (power a)) : j = k := by
  have j4 : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  have k4 : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
  have p0 := nonnegative a 0
  have p1 := nonnegative a 1
  have p2 := nonnegative a 2
  have p3 := nonnegative a 3
  unfold total at bj bk
  rcases j4 with rfl | rfl | rfl | rfl <;>
    rcases k4 with rfl | rfl | rfl | rfl <;> omega

def bounded (a : Values) : List Nat → Prop
  | [] => True
  | i::is => (-128 ≤ a i ∧ a i ≤ 127) ∧ bounded a is

def legal (a _old : Values) : Prop := bounded a [0,4,8,12,16,20,24,28]
def report (e p : Int) : Assignments :=
  [(0,e),(4,p),(8,if 2*p > e then 1 else 0)]

def specification (a _old : Values) (out next : Assignments) : Prop :=
  out = report (total (power a)) (peak (power a)) ∧ next = []

private def computed (a : Values) : Assignments :=
  let u := fun k => max (power a k) 0
  report (total u) (max (max (max (max 0 (u 0)) (u 1)) (u 2)) (u 3))

theorem exact_source : Refines source "detect" legal specification := by
  apply refines verified expanded Definition3.expected (by simp) (by decide +kernel)
  · intro a old
    change domain a old 0 [] Definition3.Scan.program ↔ legal a old
    simp only [Definition3.Scan.program,domain,asks,and_true,true_and,bounded,legal]
  · intro a old _
    unfold specification
    have eq : computed a = report (total (power a)) (peak (power a)) := by
      have right (k : Nat) : max (power a k) 0 = power a k := by
        have := nonnegative a k
        omega
      have left : max 0 (power a 0) = power a 0 := by
        have := nonnegative a 0
        omega
      simp only [computed,total,peak,right,left]
    rw [← eq]
    exact ⟨rfl,rfl⟩

#print axioms nonnegative
#print axioms burst
#print axioms unique
#print axioms exact_source
end Pulse
