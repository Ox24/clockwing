/- The integer model uses min/max for Boolean operators, whereas the
   guest uses bitwise instructions. The following forward pass checks
   every use at which this distinction matters, including byte writes. -/
import Clockwing.Logic
set_option autoImplicit false
namespace ClockwingLower
namespace Logic
open ClockwingIR ClockwingTrace

abbrev Bits := Nat → Bool
def Bit (x : Int) := x = 0 ∨ x = 1

def comparison : Binary → Bool
  | .eq | .ne | .lt | .gt | .le | .ge | .and | .or => true
  | _ => false

def marks (b : Bits) : Instr → Bool
  | .input _ a h _ | .old _ a h _ => decide (a = 0 ∧ h = 1)
  | .literal v => decide (v = 0 ∨ v = 1)
  | .inv _ => true
  | .binary op _ _ => comparison op
  | .select _ i j => b i && b j
  | .write _ i _ _ _ _ | .next _ i _ _ => b i
  | .check _ | .ensure _ | .require _ => true
  | .clock _ => false

def typedOp (p : Plan) (n : Nat) (b : Bits) : Instr → Bool
  | .input k _ _ bit => decide (k < 128) && (byteAt p.code k == bit)
  | .clock j => p.limit.clocked && decide (j ≤ 2147483647)
  | .literal v => decide (-2147483648 ≤ v ∧ v ≤ 2147483647)
  | .old _ _ _ _ => true
  | .inv i => decide (i < n) && b i
  | .binary op i j => decide (i < n ∧ j < n) && match op with
    | .and | .or => b i && b j
    | _ => true
  | .select c i j => decide (c < n ∧ i < n ∧ j < n) && b c
  | .write _ i _ _ bit _ => decide (i < n) && (!bit || b i)
  | .require i => decide (i < n) && b i
  | .next _ i _ _ | .ensure i | .check i => decide (i < n)

def record (n : Nat) (b : Bits) (op : Instr) : Bits :=
  fun i => if i = n then marks b op else b i

def typed (p : Plan) (n : Nat) (b : Bits) : List Instr → Bool
  | [] => true
  | op :: os => typedOp p n b op && typed p (n+1) (record n b op) os

def Typed (p : Plan) := typed p 0 (fun _ => false) p.code = true

def MarksValid (b : Bits) (n : Nat) (r : Values) :=
  ∀ i, i < n → b i = true → Bit (r i)

theorem boolean (p : Plan) (image state r : Values) (b : Bits) (n : Nat) (op : Instr)
    (ok : typedOp p n b op = true) (good : MarksValid b n r)
    (need : asks image state r op) (mark : marks b op = true) :
    Bit (value image state r op) := by
  cases op with
  | clock => contradiction
  | literal => simp [marks] at mark; exact mark
  | input | old =>
    simp [marks] at mark
    simp [asks] at need
    simp only [Bit,value]
    omega
  | inv i =>
    simp [typedOp] at ok
    have := good i ok.1 ok.2
    unfold Bit at *
    rw [value]
    omega
  | select c i j =>
    simp [typedOp, marks] at ok mark
    rw [value]
    split
    · exact good i ok.1.2.1 mark.1
    · exact good j ok.1.2.2 mark.2
  | write _ i _ _ _ _ =>
    simp [typedOp] at ok
    exact good i ok.1 mark
  | next _ i _ _ =>
    exact good i (of_decide_eq_true ok) mark
  | check | ensure | require => exact Or.inl rfl
  | binary op i j =>
    cases op <;> try contradiction
    all_goals first
      | (simp only [value, calculate, Bit]; split <;> simp)
      | (simp [typedOp] at ok
         have a := good i ok.1.1 ok.2.1
         have d := good j ok.1.2 ok.2.2
         simp only [value, calculate, Bit] at *
         omega)

structure Agrees (n : Nat) (b : Bits) (words : Regs) (rs : List Int) : Prop where
  equal : ∀ i, i < n → (words i).toInt = readReg n rs i
  bits : MarksValid b n (readReg n rs)

theorem earlier (n : Nat) (rs : List Int) (v : Int) (i : Nat) (h : i < n) :
    readReg (n+1) (v :: rs) i = readReg n rs i := by
  unfold readReg
  rw [show n+1-1-i = (n-1-i)+1 by omega]
  rfl

theorem newest (n : Nat) (rs : List Int) (v : Int) :
    readReg (n+1) (v :: rs) n = v := by
  simp [readReg, List.getD]

theorem extend_agreement (n : Nat) (b : Bits) (words : Regs) (rs : List Int)
    (p : Plan) (image state : Values) (op : Instr) (w : Word)
    (old : Agrees n b words rs) (ok : typedOp p n b op = true)
    (need : asks image state (readReg n rs) op)
    (val : w.toInt = value image state (readReg n rs) op) :
    Agrees (n+1) (record n b op) (bump words n w)
      (value image state (readReg n rs) op :: rs) := by
  constructor
  · intro i h
    by_cases e : i = n
    · rw [e, bump, if_pos rfl, newest, val]
    · rw [bump, if_neg e, earlier _ _ _ _ (by omega)]
      exact old.equal i (by omega)
  · intro i h flag
    by_cases e : i = n
    · rw [e,newest]
      rw [e,record,if_pos rfl] at flag
      exact boolean p _ _ _ b n op ok old.bits need flag
    · rw [earlier _ _ _ _ (by omega)]
      rw [record,if_neg e] at flag
      exact old.bits i (by omega) flag

end Logic
end ClockwingLower
