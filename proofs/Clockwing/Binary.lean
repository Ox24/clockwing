/- The serialization uses the canonical integer encodings chosen by the
   direct emitter. The header and section framing are shared with the
   independent control-path checker. -/
import Clockwing.Refinement
import Wasm
set_option autoImplicit false
namespace ClockwingLower
open ClockwingTrace ClockwingWasm

/-- Arithmetic right shift through Euclidean division. The last signed byte
    must have the sign of the unencoded suffix. -/
def signed : Nat → Int → List Nat
  | 0, _ => []
  | n+1, x =>
    let b := (x % 128).toNat
    if -64 ≤ x ∧ x < 64 then [b]
    else (128+b) :: signed n (x / 128)

def Pair32.tag : Pair32 → Nat
  | .eq => 70
  | .ne => 71
  | .ltS => 72
  | .ltU => 73
  | .gtS => 74
  | .gtU => 75
  | .leS => 76
  | .geS => 78
  | .geU => 79
  | .and => 113
  | .or => 114
  | .shl => 116

def Pair64.tag : Pair64 → Nat
  | .add => 124
  | .sub => 125
  | .mul => 126
  | .divS => 127

def Test64.tag : Test64 → Nat
  | .ltS => 83
  | .gtS => 85
  | .gtU => 86

def Atom.bytes : Atom → Nat × List Nat
  | .int v => (65,signed 5 v.toInt)
  | .big v => (66,signed 10 v.toInt)
  | .get n => (32,smallLeb n)
  | .set n => (33,smallLeb n)
  | .load b align off => (if b then 45 else 40,align :: smallLeb off)
  | .store b => (if b then 58 else 54,[0,0])
  | .zero => (69,[])
  | .bin op => (op.tag,[])
  | .wide op => (op.tag,[])
  | .test op => (op.tag,[])
  | .ext sign => (if sign then 172 else 173,[])
  | .wrap => (167,[])
  | .choose => (27,[])

def flow : Tree → Flow
  | .skip => .empty
  | .one a => .atom a.bytes.1 a.bytes.2
  | .stop => .ret
  | .branch e y n => .branch e (flow y) (flow n)
  | .seq a b => .seq (flow a) (flow b)

def encode (b : Module) : List Nat :=
  moduleBytes (flow b.put) (flow b.get) (flow b.beginFn) (flow b.finishFn)
    (flow b.word) b.slots b.data

def count (f : Frame) : Tree → Nat
  | .skip => 0
  | .one _ | .stop => 1
  | .seq a b => count f a + (match a.run f with
    | .go g => count g b
    | _ => 0)
  | .branch _ y n =>
    1 + (match f.stack with
    | .i c :: xs =>
      let g := { f with stack := xs }
      if c = 0 then count g n else count g y
    | _ => 0)

def early : Result → Bool
  | .exit _ _ => true
  | _ => false

theorem atom_early (f : Frame) (a : Atom) : early (Tree.prim f a) = false := by
  unfold Tree.prim
  split <;> (try dsimp only) <;> first | rfl | (split <;> rfl)

theorem measured_path (p : Tree) (f : Frame) (ok : p.run f ≠ .trap) :
    Path (flow p) (early (p.run f)) (count f p) := by
  induction p generalizing f with
  | skip => exact .skip
  | one a =>
    rw [Tree.run, atom_early]
    exact .step _ _
  | stop =>
    rw [Tree.run] at ok ⊢
    cases h : f.stack with
    | nil => simp [h] at ok
    | cons => exact .stop
  | seq a b ia ib =>
    rw [Tree.run] at ok ⊢
    rw [flow,count]
    cases h : a.run f with
    | trap => simp [h] at ok
    | exit m v =>
      have first := ia f (by simp [h])
      rw [h] at first
      exact .first first
    | go g =>
      have first := ia f (by simp [h])
      rw [h] at first
      simp only [h] at ok
      exact .both first (ib g ok)
  | branch e y n iy ino =>
    rw [Tree.run] at ok ⊢
    rw [flow,count]
    cases h : f.stack with
    | nil => simp [h] at ok
    | cons v xs =>
      cases v with
      | j => simp [h] at ok
      | i c =>
        simp only [h] at ok
        simp only
        by_cases hit : c = 0
        · rw [if_pos hit] at ok
          rw [if_pos hit,if_pos hit]
          exact .no (ino _ ok)
        · rw [if_neg hit] at ok
          rw [if_neg hit,if_neg hit]
          exact .yes (iy _ ok)

theorem measured_bound (p : Tree) (f : Frame) (ok : p.run f ≠ .trap) :
    (count f p : Int) ≤ longest (flow p) := any_path (measured_path p f ok)

#print axioms measured_bound
end ClockwingLower
