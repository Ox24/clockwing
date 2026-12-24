/- The statement pass. A nontrapping source computation cannot trap
   in the stack program, and the final packed heap is exactly specified. -/
import Clockwing.Expressions
set_option autoImplicit false
namespace ClockwingLower
open ClockwingTrace

def Cmd.emit (s : Shape) : Cmd → Tree
  | .skip => .skip
  | .reg k x => .seq (x.emit s) (.one (.set (s.args+k)))
  | .temp x => .seq (x.emit s) (.one (.set s.tmp))
  | .save p x => .seq (.one (.int (ptr p))) (.seq (x.emit s) (.one (.store p.byte)))
  | .branch c p q e => .seq (c.emit s) (.branch e (emit s p) (emit s q))
  | .seq p q => .seq (emit s p) (emit s q)
  | .leave x => .seq (x.emit s) .stop

def reflect (s : Shape) (t : List Word) : Answer → Result
  | .trap => .trap
  | .done m v => .exit (pack m t) (.i v)
  | .live f => .go (frame s t f [])

theorem do_store (s : Shape) (t : List Word) (e : Env) (p : Place)
    (x : Word) (ok : Cmd.canSave p x = true) :
    Tree.run (frame s t e [.i x,.i (ptr p)]) (.one (.store p.byte)) =
      .go (frame s t { e with mem := p.save e.mem x } []) := by
  simp [Cmd.canSave] at ok
  have canon : p = .pending → x = 0 ∨ x = 1 := by
    intro h
    subst p
    simpa using ok.2
  obtain ⟨conv,bound⟩ := ptr_bound p ok.1
  simp [frame, Tree.run, Tree.prim, conv, bound, store_packed _ _ _ _ ok.1 canon]

theorem do_branch (s : Shape) (t : List Word) (e : Env) (c : Word) (a b : Tree) (hasElse : Bool) :
    Tree.run (frame s t e [.i c]) (.branch hasElse a b) =
    (if c = 0 then Tree.run (frame s t e []) b else Tree.run (frame s t e []) a) := by
  rfl

theorem emit_command (s : Shape) (t : List Word) (e : Env) (c : Cmd)
    (scope : c.locals s.args s.size = true)
    (ok : c.run e ≠ .trap) :
    Tree.run (frame s t e []) (c.emit s) = reflect s t (c.run e) := by
  induction c generalizing e with
  | skip => rfl
  | reg k x =>
    simp [Cmd.locals] at scope
    have safe : x.safe e = true := by
      cases h : x.safe e <;> simp [Cmd.run, h] at *
    rw [Cmd.emit, Tree.after (emit_expression s t e x scope.2 safe [])]
    simp [Cmd.run, safe, reflect, frame, Tree.run, Tree.prim, set_correct _ _ _ scope.1]
  | temp x =>
    rw [Cmd.locals] at scope
    have safe : x.safe e = true := by
      cases h : x.safe e <;> simp [Cmd.run, h] at *
    rw [Cmd.emit, Tree.after (emit_expression s t e x scope safe [])]
    simp [Cmd.run, safe, reflect, frame, Tree.run, Tree.prim, tmp_set]
  | save p x =>
    rw [Cmd.locals] at scope
    have checks : (x.safe e && Cmd.canSave p (x.val e)) = true := by
      cases h : x.safe e && Cmd.canSave p (x.val e) <;> simp only [Cmd.run, h] at * <;> simp_all
    have h := Bool.and_eq_true _ _ |>.mp checks
    have atAddr : Tree.run (frame s t e []) (.one (.int (ptr p))) =
        .go (frame s t e [.i (ptr p)]) := by rfl
    rw [Cmd.emit, Tree.after atAddr, Tree.after (emit_expression s t e x scope h.1 _),
        box32, do_store s t e p (x.val e) h.2, Cmd.run, if_pos checks]
    rfl
  | leave x =>
    rw [Cmd.locals] at scope
    have safe : x.safe e = true := by
      cases h : x.safe e <;> simp [Cmd.run, h] at *
    rw [Cmd.emit, Tree.after (emit_expression s t e x scope safe []), Cmd.run, if_pos safe]
    rfl
  | branch x p q alt ip iq =>
    simp only [Cmd.locals, Bool.and_eq_true] at scope
    have safe : x.safe e = true := by
      cases h : x.safe e <;> simp [Cmd.run, h] at *
    rw [Cmd.emit, Tree.after (emit_expression s t e x scope.1.1.1 safe []), box32, do_branch]
    rw [Cmd.run, if_pos safe] at ok ⊢
    by_cases h : x.val e = 0
    · rw [if_pos h] at ok
      rw [if_pos h, if_pos h]
      exact iq e scope.1.2 ok
    · rw [if_neg h] at ok
      rw [if_neg h, if_neg h]
      exact ip e scope.1.1.2 ok
  | seq p q ip iq =>
    simp only [Cmd.locals, Bool.and_eq_true] at scope
    rw [Cmd.run] at ok ⊢
    cases h : p.run e with
    | trap => simp [h] at ok
    | live g =>
      simp only [h] at ok
      have hp := ip e scope.1 (by simp [h])
      rw [h] at hp
      rw [Cmd.emit, Tree.after (show Tree.run (frame s t e []) (p.emit s) = .go (frame s t g []) from hp)]
      exact iq g scope.2 ok
    | done m v =>
      have hp := ip e scope.1 (by simp [h])
      rw [h] at hp
      rw [Cmd.emit, Tree.run, hp]
      rfl

#print axioms emit_command
def function (s : Shape) (body : Cmd) (last : E 32) :=
  Tree.seq (body.emit s) (last.emit s)

def answer (body : Cmd) (last : E 32) (e : Env) : Option (Memory × Word) :=
  match body.run e with
  | .trap => none
  | .done m v => some (m, v)
  | .live g => if last.safe g then some (g.mem, last.val g) else none

/-- All exits, both implicit and explicit, preserve the entire packed page. -/
theorem emit_function (s : Shape) (t : List Word) (e : Env) (body : Cmd) (last : E 32)
    (scope : body.locals s.args s.size = true)
    (resultScope : last.locals s.args s.size = true)
    (m : Memory) (v : Word) (ok : answer body last e = some (m, v)) :
    Tree.call (localize s e.bank) (pack e.mem t) (function s body last) =
      some (pack m t, .i v) := by
  change Tree.close (Tree.run (frame s t e []) (.seq (body.emit s) (last.emit s))) = _
  unfold answer at ok
  cases h : body.run e with
  | trap => simp [h] at ok
  | done b r =>
    have hp := emit_command s t e body scope (by simp [h])
    rw [h] at hp
    simp [h] at ok
    obtain ⟨rfl,rfl⟩ := ok
    rw [Tree.run, hp]
    rfl
  | live g =>
    have hp := emit_command s t e body scope (by simp [h])
    rw [h] at hp
    cases safe : last.safe g with
    | false => simp [h,safe] at ok
    | true =>
      simp [h,safe] at ok
      obtain ⟨rfl,rfl⟩ := ok
      rw [Tree.after (show Tree.run (frame s t e []) (body.emit s) = .go (frame s t g []) from hp),
          emit_expression _ _ _ _ resultScope safe]
      rfl

#print axioms emit_function

end ClockwingLower
