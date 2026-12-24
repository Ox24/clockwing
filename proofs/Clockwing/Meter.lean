/- The cost meter counts each executed opcode with unit price. Delimiters
   else/end are free, as in the original path checker. It makes no claim
   about engine time or the relative latency of any two instructions. -/
import Clockwing.Source
set_option autoImplicit false
namespace ClockwingLower
open ClockwingTrace

def E.price : {n : Nat} → E n → Nat
  | _, .lit _ | _, .big _ | _, .reg _ | _, .arg _ | _, .tmp => 1
  | _, .load _ => 2
  | _, .zero x | _, .wrap x | _, .ext _ x => price x + 1
  | _, .bin _ x y | _, .wide _ x y | _, .test _ x y => price x + (price y + 1)
  | _, .choose x y c => price x + (price y + (price c + 1))

def Cmd.price (e : Env) : Cmd → Nat
  | .skip => 0
  | .reg _ x | .temp x | .leave x => x.price + 1
  | .save _ x => 1 + (x.price + 1)
  | .branch c p q _ => c.price + (1 + if c.val e = 0 then price e q else price e p)
  | .seq p q => price e p + match p.run e with
    | .live g => price g q
    | _ => 0

def charge (body : Cmd) (last : E 32) (e : Env) :=
  body.price e + match body.run e with
    | .live _ => last.price
    | _ => 0

theorem count_next (f g : Frame) (p q : Tree) (h : p.run f = .go g) :
    count f (.seq p q) = count f p + count g q := by rw [count,h]

theorem counted_expr (s : Shape) (t : List Word) (e : Env) {n : Nat} (x : E n)
    (scope : x.locals s.args s.size = true) (safe : x.safe e = true) (xs : List Value) :
    count (frame s t e xs) (x.emit s) = x.price := by
  induction x generalizing xs with
  | lit | big | arg | reg | tmp | load => rfl
  | zero x ix | wrap x ix | ext _ x ix =>
    rw [E.safe] at safe
    rw [E.locals] at scope
    rw [E.emit, count_next _ _ _ _ (emit_expression s t e x scope safe xs), ix scope safe]
    rfl
  | bin op x y ix iy | test op x y ix iy =>
    simp only [E.locals, E.safe, Bool.and_eq_true] at scope safe
    rw [E.emit,count_next _ _ _ _ (emit_expression s t e x scope.1 safe.1 xs),
      ix scope.1 safe.1, count_next _ _ _ _ (emit_expression s t e y scope.2 safe.2 _),
      iy scope.2 safe.2]
    rfl
  | wide op x y ix iy =>
    simp only [E.locals, E.safe, Bool.and_eq_true] at scope safe
    rw [E.emit,count_next _ _ _ _ (emit_expression s t e x scope.1 safe.1.1 xs),
      ix scope.1 safe.1.1, count_next _ _ _ _ (emit_expression s t e y scope.2 safe.1.2 _),
      iy scope.2 safe.1.2]
    rfl
  | choose x y c ix iy ic =>
    simp only [E.locals, E.safe, Bool.and_eq_true] at scope safe
    rw [E.emit,count_next _ _ _ _ (emit_expression s t e x scope.1.1 safe.1.1 xs),
      ix scope.1.1 safe.1.1, count_next _ _ _ _ (emit_expression s t e y scope.1.2 safe.1.2 _),
      iy scope.1.2 safe.1.2, count_next _ _ _ _ (emit_expression s t e c scope.2 safe.2 _),
      ic scope.2 safe.2]
    rfl

theorem counted_cmd (s : Shape) (t : List Word) (e : Env) (c : Cmd)
    (scope : c.locals s.args s.size = true) (ok : c.run e ≠ .trap) :
    count (frame s t e []) (c.emit s) = c.price e := by
  induction c generalizing e with
  | skip => rfl
  | reg k x =>
    simp [Cmd.locals] at scope
    have safe : x.safe e = true := by cases h : x.safe e <;> simp [Cmd.run,h] at *
    rw [Cmd.emit,count_next _ _ _ _ (emit_expression s t e x scope.2 safe []),
      counted_expr _ _ _ x scope.2 safe]
    rfl
  | temp x | leave x =>
    rw [Cmd.locals] at scope
    have safe : x.safe e = true := by cases h : x.safe e <;> simp [Cmd.run,h] at *
    rw [Cmd.emit,count_next _ _ _ _ (emit_expression s t e x scope safe []),
      counted_expr _ _ _ x scope safe]
    rfl
  | save p x =>
    rw [Cmd.locals] at scope
    have safe : x.safe e = true := by cases h : x.safe e <;> simp [Cmd.run,h] at *
    have atAddr : Tree.run (frame s t e []) (.one (.int (ptr p))) =
        .go (frame s t e [.i (ptr p)]) := by rfl
    rw [Cmd.emit, count_next _ _ _ _ atAddr,
        count_next _ _ _ _ (emit_expression s t e x scope safe _),
        counted_expr _ _ _ x scope safe]
    rfl
  | branch x p q alt ip iq =>
    simp only [Cmd.locals, Bool.and_eq_true] at scope
    have safe : x.safe e = true := by cases h : x.safe e <;> simp [Cmd.run,h] at *
    rw [Cmd.emit, count_next _ _ _ _ (emit_expression s t e x scope.1.1.1 safe []),
      counted_expr _ _ _ x scope.1.1.1 safe, box32, count, Cmd.price]
    rw [Cmd.run, if_pos safe] at ok
    simp only [frame]
    by_cases h : x.val e = 0
    · rw [if_pos h] at ok
      rw [if_pos h, if_pos h]
      exact congrArg (fun a => x.price + (1+a)) (iq e scope.1.2 ok)
    · rw [if_neg h] at ok
      rw [if_neg h, if_neg h]
      exact congrArg (fun a => x.price + (1+a)) (ip e scope.1.1.2 ok)
  | seq p q ip iq =>
    simp only [Cmd.locals, Bool.and_eq_true] at scope
    rw [Cmd.run] at ok
    cases h : p.run e with
    | trap => simp [h] at ok
    | live g =>
      have valid : p.run e ≠ .trap := by simp [h]
      have hp := emit_command s t e p scope.1 valid
      rw [h] at hp
      simp only [h] at ok
      rw [Cmd.emit, Cmd.price, count, hp, ip e scope.1 valid, h]
      exact congrArg (fun a => p.price e+a) (iq g scope.2 ok)
    | done m v =>
      have valid : p.run e ≠ .trap := by simp [h]
      have hp := emit_command s t e p scope.1 valid
      rw [h] at hp
      rw [Cmd.emit, Cmd.price, count, hp, ip e scope.1 valid, h]
      rfl

theorem counted_function (s : Shape) (t : List Word) (e : Env) (body : Cmd) (last : E 32)
    (scope : body.locals s.args s.size = true)
    (resultScope : last.locals s.args s.size = true)
    (m : Memory) (v : Word) (ok : answer body last e = some (m, v)) :
    count (frame s t e []) (function s body last) = charge body last e := by
  have valid : body.run e ≠ .trap := by
    intro bad
    simp [answer,bad] at ok
  have h := emit_command s t e body scope valid
  rw [function,count, counted_cmd _ _ _ _ scope valid, h, charge]
  cases step : body.run e with
  | trap => contradiction
  | done => rfl
  | live g =>
    have safe : last.safe g = true := by
      cases test : last.safe g <;> simp [answer,step,test] at *
    exact congrArg (fun k => body.price e+k) (counted_expr s t g last resultScope safe [])

#print axioms counted_function

end ClockwingLower
