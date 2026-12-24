/- Periodic non-preemptive reservations. Times are integer nanoseconds.
   The decidable test never unfolds the hyperperiod. -/
import Std
set_option autoImplicit false
namespace ClockwingLane

structure Slot where
  period : Nat
  phase : Nat
  length : Nat
deriving DecidableEq

def release (a : Slot) (k : Nat) := a.phase + a.period*k
def Clear (a b : Slot) : Prop :=
  ∀ i j, release a i + a.length ≤ release b j ∨ release b j + b.length ≤ release a i

def InOrder (a b : Slot) (g : Nat) : Prop :=
  a.phase%g + a.length ≤ b.phase%g ∧
  b.phase%g + b.length ≤ g + a.phase%g

def Disjoint (a b : Slot) : Prop :=
  let g := a.period.gcd b.period
  0 < g ∧ (InOrder a b g ∨ InOrder b a g)

instance (a b : Slot) : Decidable (Disjoint a b) := by
  unfold Disjoint InOrder
  infer_instance

theorem residue (a : Slot) (g k : Nat) (divides : g ∣ a.period) :
    release a k % g = a.phase%g := by
  obtain ⟨q,h⟩ := divides
  unfold release
  rw [h,Nat.mul_assoc,Nat.add_mul_mod_self_left]

theorem same (a : Slot) (h : a.length ≤ a.period) (i j : Nat) (order : i < j) :
    release a i + a.length ≤ release a j := by
  have n := Nat.mul_le_mul_left a.period (show i+1 ≤ j from order)
  rw [Nat.mul_succ] at n
  unfold release
  omega

theorem forward (a b : Slot) (g : Nat) (left : g ∣ a.period) (right : g ∣ b.period)
    (test : InOrder a b g) : Clear a b := by
  intro i j
  have ra := Nat.div_add_mod (release a i) g
  have rb := Nat.div_add_mod (release b j) g
  rw [residue a g i left] at ra
  rw [residue b g j right] at rb
  obtain ⟨early,late⟩ := test
  by_cases order : release a i / g ≤ release b j / g
  · have := Nat.mul_le_mul_left g order
    left
    omega
  · have diff := Nat.mul_le_mul_left g (show release b j/g+1 ≤ release a i/g by omega)
    rw [Nat.mul_succ] at diff
    right
    omega

theorem clear (a b : Slot) (test : Disjoint a b) : Clear a b := by
  have l := Nat.gcd_dvd_left a.period b.period
  have r := Nat.gcd_dvd_right a.period b.period
  rcases test.2 with ab | ba
  · exact forward a b _ l r ab
  · intro i j
    exact (forward b a _ r l ba j i).symm

def ordinary (a : Slot) := decide (0 < a.length ∧ a.length ≤ a.period ∧ a.phase < a.period)

def separated : List Slot → Bool
  | [] => true
  | a::rest => ordinary a && rest.all (fun b => decide (Disjoint a b)) && separated rest

def Exclusive (lanes : List Slot) : Prop :=
  (∀ a ∈ lanes, ∀ i j, i < j → release a i + a.length ≤ release a j) ∧
  List.Pairwise Clear lanes

theorem exclusive (xs : List Slot) (test : separated xs = true) : Exclusive xs := by
  induction xs with
  | nil => simp [Exclusive]
  | cons a rest ih =>
    simp only [separated,ordinary,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at test
    obtain ⟨⟨⟨_,own,_⟩,others⟩,left⟩ := test
    obtain ⟨self,pairs⟩ := ih left
    constructor
    · intro b mem
      rcases List.mem_cons.mp mem with eq | inside
      · subst b
        exact same a own
      · exact self b inside
    · exact List.pairwise_cons.mpr ⟨fun b hb => clear a b (others b hb),pairs⟩

#print axioms exclusive
end ClockwingLane
