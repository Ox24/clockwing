/- Lifting one-step translation obligations to arbitrary finite host histories.
   Clockwing.Refinement supplies the obligations for the direct backend.
   The independent Python/Z3 checks are not imported as Lean axioms. -/
import Std

set_option autoImplicit false
namespace ClockwingTrace

abbrev Word := BitVec 32
abbrev Image := Fin 128 → BitVec 8

structure Core where
  state : Fin 16 → Word
  output : Image

structure Stamp where
  expected : Word
  received : Word
  valid : Word
  age : Word
  start : Word

inductive Access where
  | put (index value : Word)
  | get (index : Word)
  | word (index : Word)

inductive Call where
  | access (op : Access)
  | prepare (stamp : Stamp)
  | finish (elapsed : Word)

structure Spec where
  invariant : Core → Prop
  table : List Word
  scan : Core → Image → Stamp → Word → Core × Int

/-- Only put may change the next input. Reads observe committed output. -/
def access (s : Spec) (core : Core) (input : Image) : Access → Image × Int
  | .put k v =>
    if k.toNat < 128 ∧ v.toNat < 256 then
      ((fun i => if i.val = k.toNat then BitVec.ofNat 8 v.toNat else input i), 0)
    else (input, -1)
  | .get k =>
    if h : k.toNat < 128 then (input, (core.output ⟨k.toNat, h⟩).toNat) else (input, -1)
  | .word k =>
    match s.table[k.toNat]? with
    | none => (input, -1)
    | some w => (input, w.toNat)

structure Abstract where
  core : Core
  input : Image
  saved : Option (Image × Stamp)

/-- The reference retains the entire snapshot until finish. -/
def step (s : Spec) (a : Abstract) : Call → Abstract × Int
  | .access op =>
    let r := access s a.core a.input op
    ({ a with input := r.1 }, r.2)
  | .prepare stamp =>
    match a.saved with
    | none => ({ a with saved := some (a.input, stamp) }, 0)
    | some _ => (a, -1)
  | .finish elapsed =>
    match a.saved with
    | none => (a, -1)
    | some (snapshot, stamp) =>
      let r := s.scan a.core snapshot stamp elapsed
      (⟨r.1, a.input, none⟩, r.2)

/-- 128 staging bytes, 64 next-state bytes and three metadata words. -/
structure Scratch where
  staged : Image
  next : Fin 16 → Word
  fault : Word
  age : Word
  start : Word

structure Memory where
  core : Core
  input : Image
  pending : Bool
  scratch : Scratch

/-- A missing result represents a trap. The table is fixed per module. -/
abbrev Guest := Memory → Call → Option (Memory × Int)

/-- This condition is stable under every intervening replacement of the input.
    It need not expose or constrain the layout of temporary staging data. -/
def Completes (s : Spec) (g : Guest) (m : Memory) (snapshot : Image)
    (stamp : Stamp) : Prop :=
  ∀ input elapsed,
    let r := s.scan m.core snapshot stamp elapsed
    ∃ out, g { m with input := input } (.finish elapsed) = some (out, r.2) ∧
      out.core = r.1 ∧ out.input = input ∧ out.pending = false ∧ s.invariant out.core

structure Obligations (s : Spec) (g : Guest) : Prop where
  io : ∀ m op,
    let r := access s m.core m.input op
    g m (.access op) = some ({ m with input := r.1 }, r.2)
  busy : ∀ m stamp, m.pending = true → g m (.prepare stamp) = some (m, -1)
  idle : ∀ m elapsed, m.pending = false → g m (.finish elapsed) = some (m, -1)
  transaction : ∀ m stamp, m.pending = false → s.invariant m.core →
    ∃ staged, g m (.prepare stamp) = some (staged, 0) ∧
      staged.core = m.core ∧ staged.input = m.input ∧ staged.pending = true ∧
      Completes s g staged m.input stamp

def Related (s : Spec) (g : Guest) (a : Abstract) (m : Memory) : Prop :=
  m.core = a.core ∧ m.input = a.input ∧ s.invariant m.core ∧
    match a.saved with
    | none => m.pending = false
    | some (snapshot, stamp) => m.pending = true ∧ Completes s g m snapshot stamp

theorem simulate (s : Spec) (g : Guest) (h : Obligations s g)
    (a : Abstract) (m : Memory) (c : Call) (ok : Related s g a m) :
    ∃ n, g m c = some (n, (step s a c).2) ∧ Related s g (step s a c).1 n := by
  obtain ⟨core, input, saved⟩ := a
  obtain ⟨hc, hi, inv, rest⟩ := ok
  dsimp only at hc hi rest
  subst core
  subst input
  cases c with
  | access op =>
    refine ⟨_, h.io m op, ?_⟩
    exact ⟨rfl, rfl, inv, by cases saved <;> exact rest⟩
  | prepare stamp =>
    cases saved with
    | none =>
      obtain ⟨n, advance, c, i, p, k⟩ := h.transaction m stamp rest inv
      exact ⟨n, advance, c, i, c.symm ▸ inv, p, k⟩
    | some x =>
      obtain ⟨snap, earlier⟩ := x
      exact ⟨m, h.busy m stamp rest.1, rfl, rfl, inv, rest⟩
  | finish elapsed =>
    cases saved with
    | none => exact ⟨m, h.idle m elapsed rest, rfl, rfl, inv, rest⟩
    | some x =>
      obtain ⟨snap, stamp⟩ := x
      obtain ⟨out, result, c, i, p, valid⟩ := rest.2 m.input elapsed
      exact ⟨out, result, c, i, valid, p⟩

def runSpec (s : Spec) (a : Abstract) : List Call → Abstract × List Int
  | [] => (a, [])
  | op :: ops =>
    let r := step s a op
    let tail := runSpec s r.1 ops
    (tail.1, r.2 :: tail.2)

def runGuest (g : Guest) (m : Memory) : List Call → Option (Memory × List Int)
  | [] => some (m, [])
  | op :: ops => do
    let r ← g m op
    let tail ← runGuest g r.1 ops
    return (tail.1, r.2 :: tail.2)

/-- Every finite call sequence has the same replies and visible values,
    including prefixes that end between prepare and finish. -/
theorem history (s : Spec) (g : Guest) (h : Obligations s g)
    (a : Abstract) (m : Memory) (ops : List Call) (ok : Related s g a m) :
    ∃ n, runGuest g m ops = some (n, (runSpec s a ops).2) ∧
          Related s g (runSpec s a ops).1 n := by
  induction ops generalizing a m with
  | nil => exact ⟨m, rfl, ok⟩
  | cons c cs ih =>
    obtain ⟨next, callEq, rel⟩ := simulate s g h a m c ok
    obtain ⟨out, tailEq, done⟩ := ih _ _ rel
    refine ⟨out, ?_, done⟩
    simp [runGuest, callEq, tailEq, runSpec]

#print axioms history
end ClockwingTrace
