/- Small-step effects for the closed integer instructions used here.
   There is one page, no imports, and no memory growth. A structured
   interpreter follows the tree, including early returns from nested ifs.
   Static WebAssembly type checking and instantiation are separate. -/
import Clockwing.Terms
set_option autoImplicit false
namespace ClockwingLower
open ClockwingTrace

inductive Value where
  | i (x : Word)
  | j (x : Wide)

inductive Atom where
  | int (x : Word)
  | big (x : Wide)
  | get (index : Nat)
  | set (index : Nat)
  | load (byte : Bool) (align offset : Nat)
  | store (byte : Bool)
  | zero
  | bin (op : Pair32)
  | wide (op : Pair64)
  | test (op : Test64)
  | ext (sgn : Bool)
  | wrap
  | choose

inductive Tree where
  | skip
  | one (op : Atom)
  | stop
  | branch (hasElse : Bool) (yes no : Tree)
  | seq (p q : Tree)

structure Frame where
  heap : Raw
  locals : Nat → Value
  stack : List Value

inductive Result where
  | trap
  | go (f : Frame)
  | exit (mem : Raw) (v : Value)

namespace Tree

def block : List Tree → Tree
  | [] => .skip
  | p :: ps => .seq p (block ps)

def push (f : Frame) (v : Value) := { f with stack := v :: f.stack }

def putLocal (l : Nat → Value) (n : Nat) (v : Value) : Nat → Value :=
  fun i => if i = n then v else l i

def prim (f : Frame) (a : Atom) : Result :=
  match a, f.stack with
  | .int v, _ => .go (push f (.i v))
  | .big v, _ => .go (push f (.j v))
  | .get k, _ => .go (push f (f.locals k))
  | .set k, x :: xs => .go {f with locals := putLocal f.locals k x, stack := xs}
  | .load b _ off, .i k :: xs =>
    let addr := k.toNat + off
    if addr + width b ≤ 65536 then
      .go {f with stack := .i (decode f.heap addr b) :: xs}
    else .trap
  | .store b, .i v :: .i k :: xs =>
    if k.toNat + width b ≤ 65536 then
      .go {f with heap := patch f.heap k.toNat b v, stack := xs}
    else .trap
  | .zero, .i x :: xs => .go {f with stack := .i (flag (x == 0)) :: xs}
  | .bin op, .i y :: .i x :: xs => .go {f with stack := .i (op.run x y) :: xs}
  | .wide op, .j y :: .j x :: xs =>
    if op.safe x y then .go {f with stack := .j (op.run x y) :: xs} else .trap
  | .test op, .j y :: .j x :: xs => .go {f with stack := .i (op.run x y) :: xs}
  | .ext sign, .i x :: xs => .go {f with stack := .j (extend sign x) :: xs}
  | .wrap, .j x :: xs => .go {f with stack := .i (x.truncate 32) :: xs}
  | .choose, .i c :: .i y :: .i x :: xs => .go {f with stack := .i (select c x y) :: xs}
  | _, _ => .trap

def run (f : Frame) : Tree → Result
  | .skip => .go f
  | .one a => prim f a
  | .stop => match f.stack with
    | [] => .trap
    | x :: _ => .exit f.heap x
  | .seq p q => match run f p with
    | .go g => run g q
    | other => other
  | .branch _ yes no => match f.stack with
    | .i c :: xs =>
      let g := { f with stack := xs }
      if c = 0 then run g no else run g yes
    | _ => .trap

/-- All five functions have exactly one return value. -/
def close : Result → Option (Raw × Value)
  | .trap => none
  | .exit h v => some (h, v)
  | .go f => match f.stack with
    | [v] => some (f.heap, v)
    | _ => none

def call (locals : Nat → Value) (heap : Raw) (code : Tree) :=
  close (run ⟨heap, locals, []⟩ code)

end Tree

structure Shape where
  args : Nat
  size : Nat

def Shape.tmp (s : Shape) := s.args + s.size

def localize (s : Shape) (b : Bank) : Nat → Value :=
  fun k => if k < s.args then .i (b.args k)
    else if k < s.tmp then .i (b.regs (k-s.args))
    else if k = s.tmp then .j b.tmp else .i 0

def frame (s : Shape) (t : List Word) (e : Env) (xs : List Value) : Frame :=
  ⟨pack e.mem t, localize s e.bank, xs⟩

theorem arg_correct (s : Shape) (b : Bank) (i : Nat) (h : i < s.args) :
    localize s b i = .i (b.args i) := by
  simp [localize, h]

theorem reg_correct (s : Shape) (b : Bank) (i : Nat) (h : i < s.size) :
    localize s b (s.args+i) = .i (b.regs i) := by
  simp [localize, Shape.tmp, h, show ¬s.args+i < s.args by omega,
    show s.args+i-s.args = i by omega]

theorem tmp_correct (s : Shape) (b : Bank) :
    localize s b s.tmp = .j b.tmp := by
  simp [localize, show ¬s.tmp < s.args by unfold Shape.tmp; omega]

theorem set_correct (s : Shape) (b : Bank) (i : Nat) (h : i < s.size) (v : Word) :
    Tree.putLocal (localize s b) (s.args+i) (.i v) = localize s (setReg b i v) := by
  funext k
  by_cases e : k = s.args+i
  · rw [e, Tree.putLocal, if_pos rfl, reg_correct s _ _ h]
    simp [setReg]
  · simp only [Tree.putLocal, if_neg e, localize, setReg]
    split <;> try rfl
    rw [if_neg (show k-s.args ≠ i by omega)]

theorem tmp_set (s : Shape) (b : Bank) (v : Wide) :
    Tree.putLocal (localize s b) s.tmp (.j v) = localize s { b with tmp := v } := by
  funext k
  by_cases e : k = s.tmp
  · rw [e, Tree.putLocal, if_pos rfl, tmp_correct]
  · simp [Tree.putLocal, e, localize]

end ClockwingLower
