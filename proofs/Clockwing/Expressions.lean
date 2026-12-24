/- Lower an expression to stack operations. Preservation holds on top
   of arbitrary previous values, including the address of a pending store. -/
import Clockwing.Stack
import Clockwing.Stores
set_option autoImplicit false
namespace ClockwingLower
open ClockwingTrace

def box {n : Nat} (v : BitVec n) : Value :=
  if h : n = 32 then .i (cast (congrArg BitVec h) v) else if h : n = 64 then .j (cast (congrArg BitVec h) v) else .i 0

@[simp] theorem box32 (v : Word) : box v = .i v := rfl
@[simp] theorem box64 (v : Wide) : box v = .j v := rfl

def ptr (p : Place) : Word := BitVec.ofNat 32 p.address

def E.emit (s : Shape) : {n : Nat} → E n → Tree
  | _, .lit v => .one (.int v)
  | _, .big v => .one (.big v)
  | _, .arg i => .one (.get i)
  | _, .reg i => .one (.get (s.args+i))
  | _, .tmp => .one (.get s.tmp)
  | _, .load p => .seq (.one (.int (ptr p))) (.one (.load p.byte 0 0))
  | _, .zero x => .seq (emit s x) (.one .zero)
  | _, .ext sign x => .seq (emit s x) (.one (.ext sign))
  | _, .wrap x => .seq (emit s x) (.one .wrap)
  | _, .bin op x y => .seq (emit s x) (.seq (emit s y) (.one (.bin op)))
  | _, .wide op x y => .seq (emit s x) (.seq (emit s y) (.one (.wide op)))
  | _, .test op x y => .seq (emit s x) (.seq (emit s y) (.one (.test op)))
  | _, .choose x y c => .seq (emit s x) (.seq (emit s y) (.seq (emit s c) (.one .choose)))

theorem Tree.after {f g : Frame} {p : Tree} (h : Tree.run f p = .go g) (q : Tree) :
    Tree.run f (.seq p q) = Tree.run g q := by rw [Tree.run, h]

theorem ptr_bound (p : Place) (ok : p.valid = true) :
    (ptr p).toNat = p.address ∧ p.address + width p.byte ≤ 65536 := by
  have bound := p.in_page ok
  rw [ptr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl, by omega⟩

theorem emit_expression (s : Shape) (t : List Word) (e : Env)
    {n : Nat} (x : E n) (scope : x.locals s.args s.size = true)
    (safe : x.safe e = true) (xs : List Value) :
    Tree.run (frame s t e xs) (x.emit s) =
      .go (frame s t e (box (x.val e) :: xs)) := by
  induction x generalizing xs with
  | lit | big => rfl
  | arg i =>
    simp [E.locals] at scope
    simp [E.emit, Tree.run, Tree.prim, frame, Tree.push, arg_correct _ _ _ scope, E.val]
  | reg i =>
    simp [E.locals] at scope
    simp [E.emit, Tree.run, Tree.prim, frame, Tree.push, reg_correct _ _ _ scope, E.val]
  | tmp =>
    simp [E.emit, Tree.run, Tree.prim, frame, Tree.push, tmp_correct, E.val]
  | load p =>
    rw [E.safe] at safe
    obtain ⟨conv, bound⟩ := ptr_bound p safe
    simp [E.emit, Tree.run, Tree.prim, frame, Tree.push, conv, bound,
      read_packed _ _ _ safe, E.val]
  | zero x ih | ext _ x ih | wrap x ih =>
    rw [E.locals] at scope
    rw [E.safe] at safe
    rw [E.emit, Tree.after (ih scope safe xs)]
    rfl
  | bin op x y left right | test op x y left right =>
    simp only [E.locals, E.safe, Bool.and_eq_true] at scope safe
    rw [E.emit, Tree.after (left scope.1 safe.1 xs), Tree.after (right scope.2 safe.2 _)]
    rfl
  | wide op x y left right =>
    simp only [E.locals, E.safe, Bool.and_eq_true] at scope safe
    rw [E.emit, Tree.after (left scope.1 safe.1.1 xs), Tree.after (right scope.2 safe.1.2 _)]
    simp [Tree.run, Tree.prim, frame, safe.2, E.val]
  | choose x y c left right cond =>
    simp only [E.locals, E.safe, Bool.and_eq_true] at scope safe
    rw [E.emit, Tree.after (left scope.1.1 safe.1.1 xs), Tree.after (right scope.1.2 safe.1.2 _),
      Tree.after (cond scope.2 safe.2 _)]
    rfl

#print axioms emit_expression
end ClockwingLower
