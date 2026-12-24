/- The typed expressions in the two transaction functions. Evaluation
   computes a value and a separate trap predicate. The proof of expression
   lowering uses the predicate before asserting any stack result. -/
import Clockwing.Memory
set_option autoImplicit false
namespace ClockwingLower
open ClockwingTrace

inductive Pair32 where
  | eq | ne | ltS | ltU | gtS | gtU | leS | geS | geU | and | or | shl

def Pair32.run (x y : Word) : Pair32 → Word
  | .eq => flag (x == y)
  | .ne => flag (x != y)
  | .ltS => flag (x.slt y)
  | .ltU => flag (x.ult y)
  | .gtS => flag (y.slt x)
  | .gtU => flag (y.ult x)
  | .leS => flag (x.sle y)
  | .geS => flag (y.sle x)
  | .geU => flag (y.ule x)
  | .and => x &&& y
  | .or => x ||| y
  | .shl => x <<< (y.toNat % 32)

inductive Pair64 where
  | add | sub | mul | divS

def Pair64.run (x y : Wide) : Pair64 → Wide
  | .add => x + y
  | .sub => x - y
  | .mul => x * y
  | .divS => x.sdiv y

def Pair64.safe (x y : Wide) : Pair64 → Bool
  | .divS => y != 0 && !(x == BitVec.intMin 64 && y == -1)
  | _ => true

inductive Test64 where
  | ltS | gtS | gtU

def Test64.run (x y : Wide) : Test64 → Word
  | .ltS => flag (x.slt y)
  | .gtS => flag (y.slt x)
  | .gtU => flag (y.ult x)

structure Bank where
  args : Nat → Word
  regs : Nat → Word
  tmp : Wide

structure Env where
  bank : Bank
  mem : Memory

def setReg (bank : Bank) (k : Nat) (v : Word) : Bank :=
  { bank with regs := fun i => if i = k then v else bank.regs i }

def extend (sgn : Bool) (x : Word) : Wide :=
  if sgn then x.signExtend 64 else x.zeroExtend 64

def select (c x y : Word) : Word := if c = 0 then y else x

inductive E : Nat → Type where
  | lit (v : Word) : E 32
  | big (v : Wide) : E 64
  | arg (n : Nat) : E 32
  | reg (n : Nat) : E 32
  | tmp : E 64
  | load (p : Place) : E 32
  | zero (x : E 32) : E 32
  | bin (op : Pair32) (x y : E 32) : E 32
  | wide (op : Pair64) (x y : E 64) : E 64
  | test (op : Test64) (x y : E 64) : E 32
  | ext (sgn : Bool) (x : E 32) : E 64
  | wrap (x : E 64) : E 32
  | choose (x y c : E 32) : E 32

namespace E

def val (f : Env) : {n : Nat} → E n → BitVec n
  | _, .lit v => v
  | _, .big v => v
  | _, .arg k => f.bank.args k
  | _, .reg k => f.bank.regs k
  | _, .tmp => f.bank.tmp
  | _, .load p => p.read f.mem
  | _, .zero x => flag (val f x == 0)
  | _, .bin op x y => op.run (val f x) (val f y)
  | _, .wide op x y => op.run (val f x) (val f y)
  | _, .test op x y => op.run (val f x) (val f y)
  | _, .ext sign x => extend sign (val f x)
  | _, .wrap x => (val f x).truncate 32
  | _, .choose x y c => select (val f c) (val f x) (val f y)

def safe (f : Env) : {n : Nat} → E n → Bool
  | _, .lit _ | _, .big _ | _, .arg _ | _, .reg _ | _, .tmp => true
  | _, .load p => p.valid
  | _, .zero x | _, .ext _ x | _, .wrap x => safe f x
  | _, .bin _ x y | _, .test _ x y => safe f x && safe f y
  | _, .wide op x y => safe f x && safe f y && op.safe (val f x) (val f y)
  | _, .choose x y c => safe f x && safe f y && safe f c

/-- Argument locals, instruction locals and the single wide temporary
    are disjoint in the serialized frame. -/
def locals (argc size : Nat) : {n : Nat} → E n → Bool
  | _, .lit _ | _, .big _ | _, .load _ | _, .tmp => true
  | _, .arg i => decide (i < argc)
  | _, .reg i => decide (i < size)
  | _, .zero x | _, .ext _ x | _, .wrap x => locals argc size x
  | _, .bin _ x y | _, .test _ x y | _, .wide _ x y =>
    locals argc size x && locals argc size y
  | _, .choose x y c => locals argc size x && locals argc size y && locals argc size c

end E

inductive Cmd where
  | skip
  | reg (k : Nat) (x : E 32)
  | temp (x : E 64)
  | save (p : Place) (x : E 32)
  | branch (c : E 32) (yes no : Cmd) (hasElse : Bool)
  | seq (p q : Cmd)
  | leave (x : E 32)

inductive Answer where
  | live (f : Env)
  | done (m : Memory) (v : Word)
  | trap

namespace Cmd

def guard (c : E 32) (p : Cmd) := branch c p .skip false

def series : List Cmd → Cmd
  | [] => .skip
  | c :: cs => .seq c (series cs)

def empty : Cmd → Bool
  | .skip => true
  | _ => false

def locals (argc size : Nat) : Cmd → Bool
  | .skip => true
  | .reg i x => decide (i < size) && x.locals argc size
  | .temp x | .save _ x | .leave x => x.locals argc size
  | .branch c p q e =>
    c.locals argc size && locals argc size p && locals argc size q && (e || empty q)
  | .seq p q => locals argc size p && locals argc size q

def canSave (p : Place) (v : Word) := p.valid && (p != .pending || v == 0 || v == 1)

def run (f : Env) : Cmd → Answer
  | .skip => .live f
  | .reg k x => if x.safe f then .live { f with bank := setReg f.bank k (x.val f) } else .trap
  | .temp x => if x.safe f then .live { f with bank.tmp := x.val f } else .trap
  | .save p x =>
    if x.safe f && canSave p (x.val f) then .live { f with mem := p.save f.mem (x.val f) }
    else .trap
  | .branch c yes no _ =>
    if c.safe f then if c.val f = 0 then run f no else run f yes
    else .trap
  | .seq p q => match run f p with
    | .live g => run g q
    | other => other
  | .leave x => if x.safe f then .done f.mem (x.val f) else .trap

end Cmd
end ClockwingLower
