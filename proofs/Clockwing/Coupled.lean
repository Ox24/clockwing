/- The two exported calls share state. The longest early rejection of
   begin cannot be followed by the longest successful finish. -/
import Clockwing.Aborts
set_option autoImplicit false
namespace ClockwingLower
open ClockwingTrace ClockwingWasm

def normal (p : Plan) := cost (flow (Begin.code p)) false
def first (p : Plan) := longest (flow (Begin.code p))
def second (p : Plan) := longest (flow (Finish.code p))

def joint (p : Plan) : Int :=
  max (normal p + (Finish.liveBound p : Int)) (first p + (Finish.resetBound p : Int))

/-- Charge only begin and its matching finish. Writes to the next image
    may occur in between. The host must charge these separately. -/
def pairTicks (p : Plan) (m : Memory) (st : Stamp) (other : Image) (e : Word) : Nat :=
  Begin.ticks p m st + Finish.ticks p {Begin.staged p m st with input := other} e

theorem coupled (p : Plan) (m : Memory) (st : Stamp) (other : Image) (e : Word)
    (ok : Checked p) (idle : m.pending = false) :
    (pairTicks p m st other e : Int) ≤ joint p := by
  let s := (Begin.staged p m st).scratch
  have reached := measured_path _ _ (Begin.live_path p m st ok)
  rw [pairTicks, Finish.exact_ticks _ _ _ ok rfl, Int.natCast_add]
  change (Begin.ticks p m st : Int) + (Finish.price p s e : Int) ≤ _
  by_cases clean : s.fault = 0
  · have costA := bound reached
    rw [Begin.fallthrough p m st ok idle clean] at costA
    exact Int.le_trans (Int.add_le_add costA (Int.ofNat_le.mpr (Finish.live_price p s e clean)))
      (Int.le_max_left _ _)
  · rw [Finish.reset_price p s e clean]
    exact Int.le_trans (Int.add_le_add (any_path reached) (Int.le_refl _)) (Int.le_max_right _ _)

/-- The bound refers to the same packed memory the guest calls consume.
    Any sequence of completed input writes is represented by 'other'. -/
def Budget (p : Plan) (b : Module) (limit : Int) : Prop :=
  ∀ (m : Memory) (st : Stamp) (other : Image) (e : Word), m.pending = false →
    ∃ (wait out : Memory) (v : Word),
      invoke b (pack m p.table) (.prepare st) = some (pack wait p.table,.i 0) ∧
      wait.pending = true ∧
      invoke b (pack {wait with input := other} p.table) (.finish e) =
        some (pack out p.table,.i v) ∧ out.pending = false ∧
      (count (frame (Begin.shape p) p.table (Begin.enter m st) []) b.beginFn : Int) +
        (count (frame Finish.shape p.table (Finish.enter {wait with input := other} e) [])
          b.finishFn : Int) ≤ limit

theorem budget (p : Plan) (ok : Checked p) : Budget p (lower p) (joint p) := by
  intro m st other e idle
  let wait := Begin.staged p m st
  let out := Finish.completed p {wait with input := other} e
  refine ⟨wait,out,verdict p.limit wait.scratch e,?_,rfl,?_,rfl,?_⟩
  · have h := Begin.begin_call p m st ok.ops ok.beginLocals
    simp only [Begin.official, idle, Bool.false_eq_true, if_false] at h
    exact h
  · have h := Finish.finish_call p {wait with input := other} e ok.targets ok.finishLocals
    simp only [Finish.official,wait,Begin.staged,Begin.mem,if_true] at h
    exact h
  · rw [← Int.natCast_add]
    exact coupled p m st other e ok idle

#print axioms budget

end ClockwingLower
