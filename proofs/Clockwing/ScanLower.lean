/- The complete scan pass. The induction includes aborts, initializes
   unused local registers and executes the successful prefix exactly once. -/
import Clockwing.Continuity
set_option autoImplicit false
namespace ClockwingLower
open ClockwingTrace ClockwingIR
namespace Begin

theorem save_stage (k : Nat) (bit : Bool) (x : Word)
    (ok : (Place.staged k bit).valid = true) :
    Cmd.canSave (.staged k bit) x = true := by
  simp [Cmd.canSave, ok]

theorem save_next (k : Nat) (x : Word) (ok : (Place.next k).valid = true) :
    Cmd.canSave (.next k) x = true := by
  simp [Cmd.canSave, ok]

theorem slot_effect (l : Limits) (u : Snapshot) (s : Scratch) (r : Regs) (t : Wide)
    (n : Nat) (op : Instr) (ok : validOp l op = true) (unwritten : Fresh r n) :
    ∃ tmp, Cmd.run (job u s r t) (slot l n op) =
      expected u s (stage u r s op) r n tmp (evalSlot l u r op) := by
  cases op with
  | old k a b seed =>
    refine ⟨t,?_⟩
    rw [validOp] at ok
    rw [slot, Cmd.run, if_pos (by exact ok)]
    rfl
  | literal | inv | select => exact ⟨t,rfl⟩
  | binary op i j => exact arithmetic_effect u s r t n i j op
  | input k a b bit =>
    simp only [validOp, Bool.and_eq_true] at ok
    exact ⟨t,input_effect u s r t n k a b bit ok.1 ok.2 l⟩
  | require i => exact ⟨t,must_effect u s r t n i .requires unwritten⟩
  | ensure i => exact ⟨t,must_effect u s r t n i .ensures unwritten⟩
  | check i => exact ⟨t,must_effect u s r t n i .assertion unwritten⟩
  | clock j => exact ⟨t,clock_effect u s r t n j l⟩
  | next k i a b =>
    refine ⟨t,?_⟩
    rw [validOp] at ok
    simp only [slot, Cmd.run, E.safe, save_next k _ ok, Bool.and_self, if_true]
    rfl
  | write k i a b bit seed =>
    refine ⟨t,?_⟩
    rw [validOp] at ok
    have bound : k + width bit ≤ 128 := of_decide_eq_true ok
    simp only [slot, Cmd.run, E.safe, ok, save_stage k _ _ ok, Bool.and_self, if_true,
      E.val, job, mem, Place.save, Place.read, read_after_update _ _ _ _ bound]
    rfl

theorem program_effect (l : Limits) (u : Snapshot) (s : Scratch) (r : Regs) (t : Wide)
    (n : Nat) (ops : List Instr) (ok : ops.all (validOp l) = true) (unwritten : Fresh r n) :
    answer (program l n ops) (.lit 0) (job u s r t) =
      some (mem u (ClockwingLower.walk l u s r n ops),0) := by
  induction ops generalizing s r n t with
  | nil => rfl
  | cons op os ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    obtain ⟨tmp,step⟩ := slot_effect l u s r t n op ok.1 unwritten
    rw [answer, program, Cmd.run, step, ClockwingLower.walk]
    cases evalSlot l u r op with
    | refuse => rfl
    | accept v =>
      exact ih (stage u r s op) (bump r n v) tmp (n+1) ok.2 (next_fresh _ _ _ unwritten)

def enter (m : Memory) (s : Stamp) : Env := ⟨⟨args s, clear, 0⟩,m⟩

theorem metadata (m : Memory) (s : Stamp) :
    Cmd.run (enter m s) preamble =
    let u : Snapshot := ⟨m.core,m.input,s⟩
    let a := init m.scratch s
    if m.pending then .done m (-1)
    else if s.valid ≠ 1 then .done (mem u {a with fault := Cause.invalid.id}) 0
    else if s.expected ≠ s.received then .done (mem u {a with fault := Cause.sequence.id}) 0
    else .live (job u a clear 0) := by
  simp only [preamble, Cmd.series, Cmd.run, refuse, Cmd.guard, E.safe,
    E.val, enter, Place.read]
  cases h : m.pending with
  | true => rfl
  | false =>
    have invalid : (s.valid != 1) = true ↔ s.valid ≠ 1 := bne_iff_ne
    have old : (s.expected != s.received) = true ↔ s.expected ≠ s.received := bne_iff_ne
    simp only [flag, Bool.false_eq_true, if_false, if_true, Place.valid, Cmd.canSave,
      Place.save, E.val, init]
    simp [reject, Cmd.guard, fault, Cmd.run, Place.save, Place.read, Place.valid, E.safe,
      E.val, Pair32.run, args, flag, Cmd.canSave, mem, job, invalid, old]
    by_cases v : s.valid = 1#32 <;> by_cases q : s.expected = s.received <;>
      simp [v, q, args]

def official (p : Plan) (m : Memory) (s : Stamp) : Memory × Word :=
  if m.pending then (m,-1)
  else
    let u : Snapshot := ⟨m.core,m.input,s⟩
    (mem u (prepare p m.scratch u),0)

theorem begin_effect (p : Plan) (m : Memory) (s : Stamp)
    (ok : p.code.all (validOp p.limit) = true) :
    answer (body p) (.lit 0) (enter m s) = some (official p m s) := by
  rw [body, answer, Cmd.run, metadata, official]
  cases h : m.pending with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, if_false, prepare]
    by_cases bad : s.valid ≠ 1
    · rw [if_pos bad, if_pos bad]
    rw [if_neg bad, if_neg bad]
    by_cases old : s.expected ≠ s.received
    · rw [if_pos old, if_pos old]
    rw [if_neg old, if_neg old]
    exact program_effect p.limit ⟨m.core,m.input,s⟩ (init m.scratch s) clear 0 0
      p.code ok (fun _ _ => rfl)

theorem begin_call (p : Plan) (m : Memory) (s : Stamp)
    (ok : p.code.all (validOp p.limit) = true)
    (scope : (body p).locals 5 p.code.length = true) :
    Tree.call (localize (shape p) (enter m s).bank) (pack m p.table) (code p) =
      some (pack (official p m s).1 p.table, .i (official p m s).2) := by
  exact emit_function (shape p) p.table (enter m s) (body p) (.lit 0)
    scope rfl _ _ (begin_effect p m s ok)

#print axioms slot_effect
#print axioms begin_call

end Begin
end ClockwingLower
