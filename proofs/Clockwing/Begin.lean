/- Lower the CWV1 instruction list to bounded expression trees and
   statements. Reject paths stop this call, leaving finish to publish. -/
import Clockwing.Model
import Clockwing.Commands
set_option autoImplicit false
namespace ClockwingLower
open ClockwingTrace ClockwingIR

def bounded (low high : Int) : Bool :=
  decide (-2147483648 ≤ low ∧ low ≤ high ∧ high ≤ 2147483647)

def validOp (l : Limits) : Instr → Bool
  | .input k a b bit => bounded a b && (Place.input k bit).valid
  | .old k _ _ _ => (Place.state k).valid
  | .next k _ _ _ => (Place.next k).valid
  | .write k _ _ _ bit _ => (Place.staged k bit).valid
  | .clock j => l.clocked && decide (l.jitter.toNat ≤ j)
  | _ => true

namespace Begin

def args (s : Stamp) : Regs
  | 0 => s.expected
  | 1 => s.received
  | 2 => s.valid
  | 3 => s.age
  | 4 => s.start
  | _ => 0

def mem (u : Snapshot) (s : Scratch) : Memory := ⟨u.old, u.input, true, s⟩

def job (u : Snapshot) (s : Scratch) (r : Regs) (t : Wide) : Env :=
  ⟨⟨args u.stamp, r, t⟩, mem u s⟩

def fault (c : Cause) := Cmd.save .fault (.lit c.id)

def reject (test : E 32) (c : Cause) :=
  Cmd.guard test (.seq (fault c) (.leave (.lit 0)))

def refuse (test : E 32) := Cmd.guard test (.leave (.lit (-1)))

def readInput (n k : Nat) (a b : Int) (bit : Bool) : Cmd :=
  .seq (.reg n (.load (.input k bit)))
    (reject (.bin .or (.bin .ltS (.reg n) (.lit (BitVec.ofInt 32 a)))
      (.bin .gtS (.reg n) (.lit (BitVec.ofInt 32 b)))) .input)

def checkZero (j : Nat) : Pair64 → Cmd
  | .divS => reject (.zero (.reg j)) .arithmetic
  | _ => .skip

def math (n : Nat) (op : Pair64) (i j : Nat) : Cmd :=
  .series [checkZero j op,
    .temp (.wide op (.ext true (.reg i)) (.ext true (.reg j))),
    reject (.bin .or (.test .ltS .tmp (.big min32)) (.test .gtS .tmp (.big max32))) .arithmetic,
    .reg n (.wrap .tmp)]

def arithmetic (n : Nat) (i j : Nat) : Binary → Cmd
  | .add => math n .add i j
  | .sub => math n .sub i j
  | .mul => math n .mul i j
  | .div => math n .divS i j
  | .min => .reg n (.choose (.reg i) (.reg j) (.bin .ltS (.reg i) (.reg j)))
  | .max => .reg n (.choose (.reg i) (.reg j) (.bin .gtS (.reg i) (.reg j)))
  | .eq => .reg n (.bin .eq (.reg i) (.reg j))
  | .ne => .reg n (.bin .ne (.reg i) (.reg j))
  | .lt => .reg n (.bin .ltS (.reg i) (.reg j))
  | .le => .reg n (.bin .leS (.reg i) (.reg j))
  | .gt => .reg n (.bin .gtS (.reg i) (.reg j))
  | .ge => .reg n (.bin .geS (.reg i) (.reg j))
  | .and => .reg n (.bin .and (.reg i) (.reg j))
  | .or => .reg n (.bin .or (.reg i) (.reg j))

def previous := E.load (.state 15)
def gap := E.bin .or (.bin .eq previous (.lit (-1)))
    (.bin .ne (.wrap (.wide .add (.ext false previous) (.big 1))) (.arg 0))

def clock (l : Limits) (n : Nat) : Cmd :=
  .series [.guard (.load (.state 14)) (reject gap .sequence),
    reject (.bin .gtU (.arg 4) (.lit l.jitter)) .clock,
    .save (.next 14) (.lit 1), .save (.next 15) (.arg 0), .reg n (.arg 4)]

def slot (l : Limits) (n : Nat) : Instr → Cmd
  | .input k a b bit => readInput n k a b bit
  | .old k _ _ _ => .reg n (.load (.state k))
  | .literal v => .reg n (.lit (BitVec.ofInt 32 v))
  | .inv i => .reg n (.zero (.reg i))
  | .binary op i j => arithmetic n i j op
  | .select c i j => .reg n (.choose (.reg i) (.reg j) (.reg c))
  | .write k i _ _ b _ =>
    .seq (.save (.staged k b) (.reg i)) (.reg n (.load (.staged k b)))
  | .next k i _ _ =>
    .seq (.save (.next k) (.reg i)) (.reg n (.reg i))
  | .clock _ => clock l n
  | .check i => reject (.zero (.reg i)) .assertion
  | .ensure i => reject (.zero (.reg i)) .ensures
  | .require i => reject (.zero (.reg i)) .requires

def program (l : Limits) (n : Nat) : List Instr → Cmd
  | [] => .skip
  | op :: os => .seq (slot l n op) (program l (n+1) os)

def preamble : Cmd :=
  .series [refuse (.load .pending), .save .pending (.lit 1),
    .save .fault (.lit 0), .save .age (.arg 3), .save .start (.arg 4),
    reject (.bin .ne (.arg 2) (.lit 1)) .invalid,
    reject (.bin .ne (.arg 0) (.arg 1)) .sequence]

def body (p : Plan) : Cmd := .seq preamble (program p.limit 0 p.code)
def shape (p : Plan) : Shape := ⟨5,p.code.length⟩
def code (p : Plan) := function (shape p) (body p) (.lit 0)

/-- An unsuccessful evaluation may discard the entire local register file.
    A successful evaluation need only preserve the i32 register values. -/
def expected (u : Snapshot) (s d : Scratch) (r : Regs) (n : Nat) (temp : Wide) :
    Decision → Answer
  | .refuse c => .done (mem u {s with fault := c.id}) 0
  | .accept v => .live (job u d (bump r n v) temp)

def Fresh (r : Regs) (n : Nat) := ∀ i, n ≤ i → r i = 0

theorem next_fresh (r : Regs) (n : Nat) (v : Word) (h : Fresh r n) :
    Fresh (bump r n v) (n+1) := by
  intro i hi
  rw [bump, if_neg (by omega)]
  exact h i (by omega)

theorem bump_zero (r : Regs) (n : Nat) (h : Fresh r n) : bump r n 0 = r := by
  funext i
  by_cases e : i = n
  · rw [e, bump, if_pos rfl, h n (Nat.le_refl n)]
  · rw [bump, if_neg e]

theorem reject_effect (x : E 32) (c : Cause) (e : Env) (safe : x.safe e = true) :
    Cmd.run e (reject x c) = if x.val e = 0 then .live e
      else .done {e.mem with scratch.fault := c.id} 0 := by
  simp [reject, Cmd.guard, Cmd.run, safe, fault, Cmd.canSave, E.safe, Place.valid, E.val, Place.save]

end Begin
end ClockwingLower
