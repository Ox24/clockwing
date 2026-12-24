/- The two branches copy all selected fields or all fallback fields.
   The final load returns the first fault, never a partial success. -/
import Clockwing.Finish
set_option autoImplicit false
namespace ClockwingLower
open ClockwingTrace

def Target.source : Target → Place
  | .out k b _ => .staged k b
  | .cell k _ => .next k

def Target.dest : Target → Place
  | .out k b _ => .output k b
  | .cell k _ => .state k

def Target.valid (a : Target) := a.dest.valid

namespace Finish

def single (yes : Bool) (a : Target) : Cmd :=
  .save a.dest (if yes then .load a.source else .lit a.fallback)

def publish (yes : Bool) : List Target → Cmd
  | [] => .skip
  | a :: as => .seq (single yes a) (publish yes as)

def choose (ts : List Target) : Cmd :=
  .branch (.zero (.load .fault)) (publish true ts) (publish false ts) true

def body (p : Plan) : Cmd :=
  .series [Begin.refuse (.zero (.load .pending)), .save .pending (.lit 0),
    gate p.limit, choose p.targets]

def shape : Shape := ⟨1,0⟩
def code (p : Plan) := function shape (body p) (.load .fault)

theorem one_effect (a : Target) (e : Env) (yes : Bool) (ok : a.valid = true) :
    Cmd.run e (single yes a) =
      let x := if yes then a.candidate e.mem.scratch else a.fallback
      .live {e with mem.core := a.place e.mem.core x} := by
  have src : a.source.valid = true := by cases a <;> exact ok
  have can : ∀ v, Cmd.canSave a.dest v = true := by
    intro v
    unfold Target.valid at ok
    cases a <;> simp [Cmd.canSave, ok, Target.dest] at *
    all_goals exact ok
  cases yes <;> simp only [single, Cmd.run, Bool.false_eq_true, if_false, if_true,
    E.safe, can, src, Bool.and_self, E.val]
  all_goals cases a <;> rfl

theorem publish_effect (ts : List Target) (e : Env) (yes : Bool)
    (ok : ts.all Target.valid = true) :
    Cmd.run e (publish yes ts) =
      .live { e with mem.core := commit e.mem.scratch yes e.mem.core ts } := by
  induction ts generalizing e with
  | nil => rfl
  | cons a as ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    rw [publish, Cmd.run, one_effect a e yes ok.1]
    simp only
    rw [ih _ ok.2]
    rfl

theorem choose_effect (ts : List Target) (e : Env) (ok : ts.all Target.valid = true) :
    Cmd.run e (choose ts) = .live {e with
      mem.core := commit e.mem.scratch (e.mem.scratch.fault == 0) e.mem.core ts} := by
  rw [choose, Cmd.run, if_pos (by rfl)]
  change (if flag (e.mem.scratch.fault == 0) = 0 then _ else _) = _
  rw [publish_effect _ _ _ ok, publish_effect _ _ _ ok]
  cases e.mem.scratch.fault == 0 <;> rfl

def enter (m : Memory) (elapsed : Word) : Env :=
  ⟨⟨fun i => if i = 0 then elapsed else 0, clear, 0⟩,m⟩

def completed (p : Plan) (m : Memory) (x : Word) : Memory :=
  let v := verdict p.limit m.scratch x
  { m with core := commit m.scratch (v == 0) m.core p.targets, pending := false, scratch.fault := v }

def official (p : Plan) (m : Memory) (x : Word) : Memory × Word :=
  if m.pending then (completed p m x, verdict p.limit m.scratch x)
  else (m,-1)

theorem unchanged (s : Scratch) (v : Word) (c : Core) (ts : List Target) (yes : Bool) :
    commit { s with fault := v } yes c ts = commit s yes c ts := by
  induction ts generalizing c with
  | nil => rfl
  | cons a as ih =>
    have h : a.candidate { s with fault := v } = a.candidate s := by cases a <;> rfl
    rw [commit, commit, h]
    exact ih _

theorem finish_effect (p : Plan) (m : Memory) (x : Word) (ok : p.targets.all Target.valid = true) :
    answer (body p) (.load .fault) (enter m x) = some (official p m x) := by
  rw [answer, body, Cmd.series, Cmd.run, official]
  have pending : Cmd.run (enter m x) (Begin.refuse (.zero (.load .pending))) =
      if m.pending then .live (enter m x) else .done m (-1) := by
    simp only [Begin.refuse, Cmd.guard, Cmd.run, E.safe, E.val, Place.valid, if_true,
      Place.read, enter]
    cases m.pending <;> rfl
  rw [pending]
  cases h : m.pending with
  | false => rfl
  | true =>
    have clearFlag : Cmd.run (enter m x) (.save .pending (.lit 0)) =
        .live (enter {m with pending := false} x) := by rfl
    simp only [if_true]
    rw [Cmd.series, Cmd.run, clearFlag]
    simp only
    obtain ⟨tmp,price⟩ := gate_effect p.limit (enter {m with pending := false} x)
    rw [Cmd.series, Cmd.run, price]
    simp only
    rw [Cmd.series, Cmd.run, choose_effect _ _ ok]
    simp only [Cmd.series, Cmd.run, checked, enter, if_true, unchanged]
    rfl

theorem finish_call (p : Plan) (m : Memory) (x : Word)
    (ok : p.targets.all Target.valid = true)
    (scope : (body p).locals 1 0 = true) :
    Tree.call (localize shape (enter m x).bank) (pack m p.table) (code p) =
      some (pack (official p m x).1 p.table, .i (official p m x).2) := by
  exact emit_function shape p.table (enter m x) (body p) (.load .fault)
    scope rfl _ _ (finish_effect p m x ok)

#print axioms finish_call
end Finish
end ClockwingLower
