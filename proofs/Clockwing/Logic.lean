/- The original mathematical scan contract revisited as a forward
   evaluation. There is no BitVec arithmetic in any source-side premise. -/
import Clockwing.Binary
set_option autoImplicit false
namespace ClockwingLower
namespace Logic
open ClockwingIR ClockwingTrace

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

/-- Derive the width of each field from the same listing. Every input
    instruction must agree with this map. The clock read is outside it. -/
def byteAt (code : List Instr) (k : Nat) : Bool :=
  code.any fun op => match op with
    | .input a _ _ true => a == k
    | _ => false

def image (p : Plan) (u : Snapshot) : Values :=
  fun i => if i = 128 then u.stamp.start.toNat
    else (decode (toRaw u.input) i (byteAt p.code i)).toInt

def state (u : Snapshot) : Values := fun i => (fetch u.old.state i).toInt

def Domain (p : Plan) (u : Snapshot) := domain (image p u) (state u) 0 [] p.code
def Goals (p : Plan) (u : Snapshot) := goals (image p u) (state u) 0 [] p.code

def Healthy (p : Plan) (u : Snapshot) :=
  u.stamp.valid = 1 ∧ u.stamp.expected = u.stamp.received ∧
  (p.limit.clocked = true →
    u.stamp.start.toNat ≤ p.limit.jitter.toNat ∧
    (u.old.state 14 ≠ 0 → (u.old.state 15).toNat + 1 = u.stamp.expected.toNat))

/-- The mathematical writes are encoded only at the two image boundaries. -/
def write (s : Scratch) (u : Snapshot) (v : Int) : Instr → Scratch
  | .clock _ => {s with next := replace (replace s.next 14 1) 15 u.stamp.expected}
  | .next k _ _ _ => {s with next := replace s.next k (BitVec.ofInt 32 v)}
  | .write k _ _ _ b _ => {s with staged := update s.staged k b (BitVec.ofInt 32 v)}
  | _ => s

def run (p : Plan) (u : Snapshot) (s : Scratch) (n : Nat) (rs : List Int) :
    List Instr → Scratch
  | [] => s
  | op :: os =>
    let v := value (image p u) (state u) (readReg n rs) op
    run p u (write s u v op) (n+1) (v :: rs) os

def desired (p : Plan) (u : Snapshot) (s : Scratch) :=
  run p u (init s u.stamp) 0 [] p.code

theorem meta_run (p : Plan) (u : Snapshot) (s : Scratch) (n : Nat) (rs : List Int) (os : List Instr) :
    TimingEq (run p u s n rs os) s := by
  induction os generalizing s n rs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons op os ih =>
    rw [run]
    let v := value (image p u) (state u) (readReg n rs) op
    have h := ih (write s u v op) (n+1) (v :: rs)
    cases op <;> exact h

#print axioms promise_of_safe
end Logic
end ClockwingLower
