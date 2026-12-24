/- Relate the shared mathematical IR semantics to the guest. -/
import Clockwing.Binary
import Clockwing.Semantics
set_option autoImplicit false
namespace ClockwingLower
namespace Logic
open ClockwingIR ClockwingTrace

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
