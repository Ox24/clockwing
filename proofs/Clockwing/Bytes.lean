/- The low-order byte is at the lowest address. A bit port occupies
   a full byte in the logical image. It is not a packed bus bit. -/
import Trace
import IR

set_option autoImplicit false
namespace ClockwingLower
open ClockwingTrace

abbrev Byte := BitVec 8
abbrev Wide := BitVec 64
abbrev Raw := Nat → Byte

def lo (v : Word) : Byte := v.extractLsb' 0 8
def b1 (v : Word) : Byte := v.extractLsb' 8 8
def b2 (v : Word) : Byte := v.extractLsb' 16 8
def b3 (v : Word) : Byte := v.extractLsb' 24 8

def width (byte : Bool) : Nat := if byte then 1 else 4

def decode (heap : Raw) (k : Nat) (byte : Bool) : Word :=
  if byte then (heap k).zeroExtend 32
  else heap (k+3) ++ (heap (k+2) ++ (heap (k+1) ++ heap k))

def patch (heap : Raw) (k : Nat) (byte : Bool) (x : Word) : Raw :=
  fun i =>
    if i = k then lo x else if byte then heap i
    else if i = k+1 then b1 x
    else if i = k+2 then b2 x
    else if i = k+3 then b3 x else heap i

def trim (x : Word) (byte : Bool) : Word :=
  if byte then (lo x).zeroExtend 32 else x

theorem reassemble (v : Word) : b3 v ++ (b2 v ++ (b1 v ++ lo v)) = v := by
  unfold b3 b2 b1 lo
  bv_decide

theorem read_after_patch (heap : Raw) (k : Nat) (byte : Bool) (x : Word) :
    decode (patch heap k byte x) k byte = trim x byte := by
  cases byte <;> simp [decode, patch, trim]
  exact reassemble x

def toRaw (img : Image) : Raw :=
  fun k => if h : k < 128 then img ⟨k,h⟩ else 0

def update (img : Image) (k : Nat) (byte : Bool) (x : Word) : Image :=
  fun i => patch (toRaw img) k byte x i.val

theorem raw_update (img : Image) (k : Nat) (byte : Bool) (x : Word)
    (bound : k + width byte ≤ 128) :
    toRaw (update img k byte x) = patch (toRaw img) k byte x := by
  funext i
  by_cases h : i < 128
  · simp [toRaw, h, update]
  · cases byte <;> simp [width] at bound
    · simp [toRaw, h, patch, show i ≠ k by omega, show i ≠ k+1 by omega,
        show i ≠ k+2 by omega, show i ≠ k+3 by omega]
    · simp [toRaw, h, patch, show i ≠ k by omega]

theorem read_after_update (img : Image) (k : Nat) (byte : Bool) (x : Word)
    (bound : k + width byte ≤ 128) :
    decode (toRaw (update img k byte x)) k byte = trim x byte := by
  rw [raw_update img k byte x bound, read_after_patch]

theorem patch_outside (r : Raw) (k : Nat) (byte : Bool) (x : Word)
    (i : Nat) (h : i < k ∨ k + width byte ≤ i) :
    patch r k byte x i = r i := by
  cases byte <;> simp [width] at h
  · simp [patch, show i ≠ k by omega, show i ≠ k+1 by omega,
      show i ≠ k+2 by omega, show i ≠ k+3 by omega]
  · simp [patch, show i ≠ k by omega]

def fetch (cells : Fin 16 → Word) (k : Nat) : Word :=
  if h : k < 16 then cells ⟨k,h⟩ else 0

def replace (cells : Fin 16 → Word) (k : Nat) (v : Word) : Fin 16 → Word :=
  fun i => if i.val = k then v else cells i

def flag (b : Bool) : Word := if b then 1 else 0

theorem flag_true (b : Bool) : (flag b != 0) = b := by cases b <;> decide

theorem flag_or (a b : Bool) : flag a ||| flag b = flag (a || b) := by
  cases a <;> cases b <;> decide

end ClockwingLower
