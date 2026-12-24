/- The original mathematical scan contract revisited as a forward
   evaluation. There is no BitVec arithmetic in any source-side premise. -/
import IR
set_option autoImplicit false
namespace ClockwingLower
namespace Logic
open ClockwingIR

abbrev Values := Nat → Int

def readReg (n : Nat) (rs : List Int) : Values :=
  fun i => rs.getD (n-1-i) 0

def value (image state r : Values) : Instr → Int
  | .clock _ => image 128
  | .input k _ _ _ => image k
  | .old k _ _ _ => state k
  | .literal v => v
  | .inv i => 1 - r i
  | .binary op i j => calculate op (r i) (r j)
  | .select c i j => if r c = 1 then r i else r j
  | .next _ i _ _ | .write _ i _ _ _ _ => r i
  | .require _ | .check _ | .ensure _ => 0

def asks (image state r : Values) : Instr → Prop
  | .clock j => 0 ≤ image 128 ∧ image 128 ≤ j
  | .input k a b _ => a ≤ image k ∧ image k ≤ b
  | .old k a b _ => a ≤ state k ∧ state k ≤ b
  | .require i => r i = 1
  | _ => True

def promises (r : Values) (v : Int) : Instr → Prop
  | .binary .div _ j => r j ≠ 0 ∧ fits v
  | .inv _ | .select _ _ _ | .binary _ _ _ => fits v
  | .next _ _ a b | .write _ _ a b _ _ => a ≤ v ∧ v ≤ b
  | .check i | .ensure i => r i = 1
  | _ => True

def domain (image state : Values) (n : Nat) (rs : List Int) : List Instr → Prop
  | [] => True
  | op :: os =>
    let r := readReg n rs
    asks image state r op ∧ domain image state (n+1) (value image state r op :: rs) os

def goals (image state : Values) (n : Nat) (rs : List Int) : List Instr → Prop
  | [] => True
  | op :: os =>
    let r := readReg n rs
    let v := value image state r op
    promises r v op ∧ goals image state (n+1) (v :: rs) os

theorem contract (image state : Values) (n : Nat) (rs : List Int) (d g : Prop)
    (code : List Instr) :
    ClockwingIR.walk image state code n rs d g ↔
      (d ∧ domain image state n rs code → g ∧ goals image state n rs code) := by
  induction code generalizing n rs d g with
  | nil => simp [ClockwingIR.walk, domain, goals]
  | cons op os ih =>
    rw [ClockwingIR.walk.eq_def, domain, goals]
    cases op with
    | binary op i j =>
      cases op <;> simp only [ih, asks, promises, value, readReg, and_assoc, true_and]
    | _ => simp only [ih, asks, promises, value, readReg, and_assoc, true_and]

theorem promise_of_safe (image state : Values) (code : List Instr)
    (safe : Safe code image state)
    (pre : domain image state 0 [] code) :
    goals image state 0 [] code := by
  exact ((contract _ _ _ _ _ _ _).mp safe ⟨True.intro,pre⟩).2

end Logic
end ClockwingLower
