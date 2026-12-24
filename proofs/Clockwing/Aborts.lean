/- In begin, every explicit return either rejects the call or records a
   nonzero status. A clean pending transaction therefore used a path
   that fell through to the final result expression. -/
import Clockwing.FinishCost
set_option autoImplicit false
namespace ClockwingLower
open ClockwingTrace ClockwingIR

namespace Begin

def Reports (c : Cmd) := ∀ e m v, c.run e = .done m v → v ≠ 0 ∨ m.scratch.fault ≠ 0

theorem report_skip : Reports .skip := by
  intro e m v h
  contradiction

theorem report_set (i : Nat) (x : E 32) : Reports (.reg i x) := by
  intro e m v h
  rw [Cmd.run] at h
  split at h <;> contradiction

theorem report_tmp (x : E 64) : Reports (.temp x) := by
  intro e m v h
  rw [Cmd.run] at h
  split at h <;> contradiction

theorem report_save (p : Place) (x : E 32) : Reports (.save p x) := by
  intro e m v h
  rw [Cmd.run] at h
  split at h <;> contradiction

theorem report_reject (x : E 32) (c : Cause) : Reports (reject x c) := by
  intro e m v h
  cases valid : x.safe e with
  | false => simp [reject,Cmd.guard,Cmd.run,valid] at h
  | true =>
    rw [reject_effect _ _ _ valid] at h
    split at h
    · contradiction
    · cases h
      exact Or.inr (cause_nonzero c)

theorem report_refuse (x : E 32) : Reports (refuse x) := by
  intro e m v h
  rw [refuse, Cmd.guard, Cmd.run] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  exact Or.inl (by change (-1 : Word) ≠ 0; decide)

theorem report_seq (p q : Cmd) (a : Reports p) (b : Reports q) : Reports (.seq p q) := by
  intro e m v h
  rw [Cmd.run] at h
  cases f : p.run e with
  | trap => simp [f] at h
  | live g =>
    rw [f] at h
    exact b g m v h
  | done m' v' =>
    rw [f] at h
    cases h
    exact a e _ _ f

theorem report_guard (x : E 32) (p : Cmd) (h : Reports p) : Reports (.guard x p) := by
  intro e m v test
  rw [Cmd.guard, Cmd.run] at test
  split at test <;> try contradiction
  split at test <;> try contradiction
  exact h _ _ _ test

theorem report_slot (l : Limits) (n : Nat) (op : Instr) : Reports (slot l n op) := by
  cases op <;> try exact report_skip
  case binary b i j =>
    cases b <;> simp only [slot,arithmetic,math,checkZero,Cmd.series]
    all_goals repeat' first | apply report_set | apply report_reject | apply report_skip | apply report_tmp | apply report_seq
  all_goals simp only [slot,clock,readInput,Cmd.series]
  all_goals repeat' first | apply report_set | apply report_reject | apply report_guard | apply report_save | apply report_skip | apply report_seq

theorem report_program (l : Limits) (n : Nat) (xs : List Instr) : Reports (program l n xs) := by
  induction xs generalizing n with
  | nil => exact report_skip
  | cons x xs ih => exact report_seq _ _ (report_slot _ _ _) (ih _)

theorem report_body (p : Plan) : Reports (body p) := by
  apply report_seq _ _ _ (report_program _ _ _)
  simp only [preamble,Cmd.series]
  repeat' first | apply report_reject | apply report_refuse | apply report_save | apply report_seq | apply report_skip

def ticks (p : Plan) (m : Memory) (st : Stamp) :=
  count (frame (shape p) p.table (enter m st) []) (code p)

def staged (p : Plan) (m : Memory) (st : Stamp) :=
  mem ⟨m.core,m.input,st⟩ (prepare p m.scratch ⟨m.core,m.input,st⟩)

theorem fallthrough (p : Plan) (m : Memory) (st : Stamp) (ok : Checked p)
    (idle : m.pending = false) (clean : (staged p m st).scratch.fault = 0) :
    early (Tree.run (frame (shape p) p.table (enter m st) []) (code p)) = false := by
  have a : answer (body p) (.lit 0) (enter m st) = some (staged p m st,0) := by
    have r := begin_effect p m st ok.ops
    rw [official, if_neg (by simp [idle])] at r
    exact r
  cases h : (body p).run (enter m st) with
  | trap => simp [answer,h] at a
  | done out v =>
    simp only [answer,h,Option.some.injEq,Prod.mk.injEq] at a
    have r := report_body p _ _ _ h
    rw [a.1, a.2,clean] at r
    simp at r
  | live g =>
    have step := emit_command (shape p) p.table (enter m st) (body p) ok.beginLocals (by simp [h])
    rw [h] at step
    rw [code,function,Tree.run,step]
    rfl

theorem live_path (p : Plan) (m : Memory) (st : Stamp) (ok : Checked p) :
    Tree.run (frame (shape p) p.table (enter m st) []) (code p) ≠ .trap := by
  intro trap
  have h := begin_call p m st ok.ops ok.beginLocals
  change Tree.close (Tree.run (frame (shape p) p.table (enter m st) []) (code p)) = _ at h
  rw [trap] at h
  contradiction

#print axioms fallthrough
end Begin
end ClockwingLower
