/- The independent register transaction. Values are 32-bit words. Arithmetic
   is specified on Int, clock tests on Nat, and Boolean instructions on
   canonical 0/1 data agree with the source interpretation. This layer
   also specifies behavior on arbitrary old register words. -/
import Clockwing.Arithmetic
set_option autoImplicit false
namespace ClockwingLower
open ClockwingTrace ClockwingIR

structure Limits where
  deadline : Word
  fresh : Word
  tail : Word
  jitter : Word
  work : Word
  clocked : Bool

inductive Target where
  | out (k : Nat) (byte : Bool) (fallback : Word)
  | cell (k : Nat) (seed : Word)

structure Plan where
  period : Nat
  phase : Nat
  limit : Limits
  code : List Instr
  outputs : List Field
  states : List Field

def Plan.table (p : Plan) : List Word :=
  (encode p.period p.phase p.limit.deadline.toNat p.limit.fresh.toNat p.limit.tail.toNat
    p.limit.jitter.toNat p.limit.work.toNat p.code).map (BitVec.ofNat 32)

def Plan.targets (p : Plan) : List Target :=
  p.outputs.map (fun f => .out f.addr (f.width == 1) (BitVec.ofInt 32 f.seed)) ++
    p.states.map (fun f => .cell f.addr (BitVec.ofInt 32 f.seed)) ++
    (if p.limit.clocked then [.cell 14 0, .cell 15 0] else [])

inductive Cause where
  | invalid | sequence | input | arithmetic | assertion | clock | late | stale | requires | ensures

def Cause.id : Cause → Word
  | .invalid => 1
  | .sequence => 2
  | .input => 3
  | .arithmetic => 4
  | .assertion => 5
  | .clock => 6
  | .late => 7
  | .stale => 8
  | .requires => 9
  | .ensures => 10

theorem cause_nonzero (c : Cause) : c.id ≠ 0 := by cases c <;> decide

abbrev Regs := Nat → Word
def clear : Regs := fun _ => 0
def bump (r : Regs) (k : Nat) (v : Word) : Regs := fun i => if i = k then v else r i

structure Snapshot where
  old : Core
  input : Image
  stamp : Stamp

inductive Decision where
  | accept (v : Word)
  | refuse (c : Cause)

open Decision

def checkedMath (x y : Word) (op : Pair64) : Decision :=
  let v := exactMath x.toInt y.toInt op
  if zeroDiv y op then refuse .arithmetic
  else if v < -2147483648 ∨ 2147483647 < v then refuse .arithmetic
  else accept (BitVec.ofInt 32 v)

def binary (x y : Word) : Binary → Decision
  | .add => checkedMath x y .add
  | .sub => checkedMath x y .sub
  | .mul => checkedMath x y .mul
  | .div => checkedMath x y .divS
  | .min => accept (if x.toInt < y.toInt then x else y)
  | .max => accept (if y.toInt < x.toInt then x else y)
  | .eq => accept (flag (x == y))
  | .ne => accept (flag (x != y))
  | .lt => accept (flag (decide (x.toInt < y.toInt)))
  | .le => accept (flag (decide (x.toInt ≤ y.toInt)))
  | .gt => accept (flag (decide (y.toInt < x.toInt)))
  | .ge => accept (flag (decide (y.toInt ≤ x.toInt)))
  | .and => accept (x &&& y)
  | .or => accept (x ||| y)

def must (x : Word) (c : Cause) := if x = 0 then refuse c else accept 0

def evalSlot (l : Limits) (u : Snapshot) (r : Regs) : Instr → Decision
  | .input a low high bit =>
    let v := decode (toRaw u.input) a bit
    if v.toInt < low ∨ high < v.toInt then refuse .input else accept v
  | .clock _ =>
    let k := u.old.state
    if k 14 ≠ 0 ∧ (k 15).toNat + 1 ≠ u.stamp.expected.toNat then refuse .sequence
    else if l.jitter.toNat < u.stamp.start.toNat then refuse .clock
    else accept u.stamp.start
  | .literal v => accept (BitVec.ofInt 32 v)
  | .old a _ _ _ => accept (fetch u.old.state a)
  | .binary op i j => binary (r i) (r j) op
  | .inv i => accept (flag (r i == 0))
  | .select c i j => accept (if r c = 0 then r j else r i)
  | .next _ i _ _ => accept (r i)
  | .write _ i _ _ bit _ => accept (trim (r i) bit)
  | .require i => must (r i) .requires
  | .check i => must (r i) .assertion
  | .ensure i => must (r i) .ensures

def stage (u : Snapshot) (r : Regs) (s : Scratch) : Instr → Scratch
  | .clock _ => { s with next := replace (replace s.next 14 1) 15 u.stamp.expected }
  | .next k i _ _ => { s with next := replace s.next k (r i) }
  | .write k i _ _ b _ => { s with staged := update s.staged k b (r i) }
  | _ => s

def walk (l : Limits) (u : Snapshot) (s : Scratch) (r : Regs) (n : Nat) : List Instr → Scratch
  | [] => s
  | op :: os => match evalSlot l u r op with
    | .refuse c => { s with fault := c.id }
    | .accept v => walk l u (stage u r s op) (bump r n v) (n+1) os

def init (s : Scratch) (stamp : Stamp) : Scratch :=
  { s with age := stamp.age, start := stamp.start, fault := 0 }

def prepare (p : Plan) (s : Scratch) (u : Snapshot) : Scratch :=
  let a := init s u.stamp
  if u.stamp.valid ≠ 1 then { a with fault := Cause.invalid.id }
  else if u.stamp.expected ≠ u.stamp.received then { a with fault := Cause.sequence.id }
  else walk p.limit u a clear 0 p.code

def verdict (l : Limits) (s : Scratch) (elapsed : Word) : Word :=
  let stop := elapsed.toNat + l.tail.toNat
  let work := stop - s.start.toNat
  if s.fault ≠ 0 then s.fault
  else if elapsed.toNat < s.start.toNat then Cause.clock.id
  else if l.deadline.toNat < stop ∨ (l.clocked = true ∧ l.work.toNat < work) then Cause.late.id
  else if l.fresh.toNat < work + s.age.toNat then Cause.stale.id
  else 0

def Target.candidate (s : Scratch) : Target → Word
  | .out k b _ => decode (toRaw s.staged) k b
  | .cell k _ => fetch s.next k

def Target.fallback : Target → Word
  | .out _ _ v | .cell _ v => v

def Target.place (c : Core) (x : Word) : Target → Core
  | .out k b _ => { c with output := update c.output k b x }
  | .cell k _ => { c with state := replace c.state k x }

def commit (s : Scratch) (yes : Bool) (c : Core) : List Target → Core
  | [] => c
  | a :: as =>
    let v := if yes then a.candidate s else a.fallback
    commit s yes (a.place c v) as

def blank : Scratch := ⟨fun _ => 0, fun _ => 0, 0, 0, 0⟩

def initial (p : Plan) : Core :=
  commit blank false ⟨fun _ => 0, fun _ => 0⟩ p.targets

def reference (p : Plan) : Spec where
  invariant := fun _ => True
  table := p.table
  scan := fun old input stamp elapsed =>
    let s := prepare p blank ⟨old, input, stamp⟩
    let v := verdict p.limit s elapsed
    (commit s (v == 0) old p.targets, v.toNat)

end ClockwingLower
