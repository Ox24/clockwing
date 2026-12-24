/- Physical fields for a stable process image. The model numbers bits
   from the low bit of each little-endian word. -/
import IR

namespace ClockwingDomain
open ClockwingIR

structure Lane where
  logical : Nat
  offset : Nat
  shift : Nat
  size : Nat
  source : Nat
  deriving DecidableEq, Repr

def Lane.start (a : Lane) := 8 * a.offset + a.shift
def Lane.stop (a : Lane) := a.start + a.size
def Own (a : Lane) (i : Nat) : Prop := a.start ≤ i ∧ i < a.stop
instance (a : Lane) (i : Nat) : Decidable (Own a i) := by unfold Own; infer_instance

def Separate (a b : Lane) : Prop := a.stop ≤ b.start ∨ b.stop ≤ a.start
instance (a b : Lane) : Decidable (Separate a b) := by unfold Separate; infer_instance

structure Port where
  addr : Nat
  lo : Int
  hi : Int
  bit : Bool

def readPort : Instr → Option Port
  | .input k x y b => some ⟨k,x,y,b⟩
  | _ => none

def writePort : Instr → Option Port
  | .write k _ x y b _ => some ⟨k,x,y,b⟩
  | _ => none

def fits (width sources : Nat) (p : Port) (a : Lane) : Bool :=
  p.addr == a.logical && decide (a.stop ≤ 8*width ∧ a.source < sources) &&
    if p.bit then a.size == 1 && a.shift < 8
    else a.shift == 0 && (a.size == 32 ||
         (a.size == 16 && decide (-32768 ≤ p.lo ∧ p.hi ≤ 32767)))

def Covered (width links : Nat) (code : List Instr) (ins outs : List Lane) : Bool :=
  let inputs := code.filterMap readPort
  let outputs := code.filterMap writePort
  decide (0 < width ∧ width ≤ 4096 ∧ links ≤ 32) &&
  inputs.length == ins.length && outputs.length == outs.length &&
  ((inputs.zip ins).all fun (p,a) => fits width (max 1 links) p a) &&
  ((outputs.zip outs).all fun (p,a) => fits width 1 p a) &&
  ((List.range links).all fun k => ins.any fun a => a.source == k)

/-- The logical backend stores even Boolean values at a byte address. -/
def patch (outs : List Lane) (base logical : Nat → Bool) (i : Nat) : Bool :=
  match outs with
  | [] => base i
  | a :: xs => if Own a i then logical (8 * a.logical + (i-a.start))
               else patch xs base logical i

theorem untouched (xs : List Lane) (base logical : Nat → Bool) (i : Nat)
    (h : ∀ a ∈ xs, ¬ Own a i) : patch xs base logical i = base i := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [patch, if_neg h.1]
    exact ih h.2

theorem mapped (xs : List Lane) (base logical : Nat → Bool) (i : Nat)
    (h : xs.Pairwise Separate) (a : Lane) (ha : a ∈ xs) (hi : Own a i) :
    patch xs base logical i = logical (8*a.logical + (i-a.start)) := by
  induction xs with
  | nil => simp at ha
  | cons b xs ih =>
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with e | mem
    · subst b
      simp only [patch, if_pos hi]
    · have hba := h.1 a mem
      have outside : ¬ Own b i := by
        unfold Separate at hba
        unfold Own at *
        omega
      simp only [patch, if_neg outside]
      exact ih h.2 mem

theorem inputs_preserved (ins outs : List Lane) (base logical : Nat → Bool) (i : Nat)
    (h : (ins ++ outs).Pairwise Separate) (a : Lane) (ha : a ∈ ins) (hi : Own a i) :
    patch outs base logical i = base i := by
  apply untouched
  intro b hb
  have sep := (List.pairwise_append.mp h).2.2 a ha b hb
  unfold Separate at sep
  unfold Own at *
  omega

#print axioms untouched
#print axioms mapped
#print axioms inputs_preserved
end ClockwingDomain
