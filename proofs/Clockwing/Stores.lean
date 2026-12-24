/- The typed stores agree with writes to a contiguous byte memory.
   In particular no output store can alias the pending flag or table. -/
import Clockwing.Memory
set_option autoImplicit false
namespace ClockwingLower
open ClockwingTrace

def change (f : Nat → Word) (k : Nat) (v : Word) : Nat → Word :=
  fun i => if i = k then v else f i

theorem fetch_change (a : Fin 16 → Word) (k : Nat) (v : Word) (hk : k < 16) :
    fetch (replace a k v) = change (fetch a) k v := by
  funext i
  by_cases h : i < 16
  · simp [fetch, replace, change, h]
  · simp [fetch, change, h, show i ≠ k by omega]

theorem bytes_change (f : Nat → Word) (k : Nat) (v : Word) :
    wordsAt (change f k v) = patch (wordsAt f) (4*k) false v := by
  funext i
  by_cases h : i / 4 = k
  · unfold wordsAt
    rw [h, change, if_pos rfl]
    have index : i = 4*k ∨ i = 4*k+1 ∨ i = 4*k+2 ∨ i = 4*k+3 := by omega
    rcases index with h0 | h1 | h2 | h3
    · rw [show i%4 = 0 by omega, patch, if_pos h0]; rfl
    · rw [show i%4 = 1 by omega, patch, if_neg (by omega), if_neg (by decide), if_pos h1]; rfl
    · rw [show i%4 = 2 by omega, patch, if_neg (by omega), if_neg (by decide),
          if_neg (by omega), if_pos h2]; rfl
    · rw [show i%4 = 3 by omega, patch, if_neg (by omega), if_neg (by decide),
          if_neg (by omega), if_neg (by omega), if_pos h3]; rfl
  · rw [patch_outside _ _ _ _ i (by simp [width]; omega)]
    simp [wordsAt, change, h]

theorem patch_region (f g sub : Raw) (base size k : Nat) (b : Bool) (x : Word)
    (bound : k + width b ≤ size)
    (before : ∀ i, i < size → f (base+i) = sub i)
    (after : ∀ i, i < size → g (base+i) = patch sub k b x i)
    (outside : ∀ i, i < base ∨ base+size ≤ i → g i = f i) :
    g = patch f (base+k) b x := by
  funext i
  by_cases h : i < base ∨ base+size ≤ i
  · rw [outside i h, patch_outside _ _ _ _ i (by omega)]
  · let j := i-base
    have hj : j < size := by unfold j; omega
    have eq : i = base+j := by unfold j; omega
    rw [eq, after j hj]
    simp only [patch, Nat.add_assoc, Nat.add_left_cancel_iff, before j hj]

theorem region_input (m : Memory) (t : List Word) (i : Nat) (h : i < 128) :
    pack m t (0+i) = (toRaw m.input) i := by
  simp [pack,
    h]

theorem region_output (m : Memory) (t : List Word) (i : Nat) (h : i < 128) :
    pack m t (128+i) = (toRaw m.core.output) i := by
  simp [pack, show ¬128+i < 128 by omega,
    show 128+i < 256 by omega, show 128+i-128 = i by omega]

theorem region_staged (m : Memory) (t : List Word) (i : Nat) (h : i < 128) :
    pack m t (256+i) = (toRaw m.scratch.staged) i := by
  simp [pack, show ¬256+i < 128 by omega, show ¬256+i < 256 by omega,
    show 256+i < 384 by omega, show 256+i-256 = i by omega]

theorem region_state (m : Memory) (t : List Word) (i : Nat) (h : i < 64) :
    pack m t (384+i) = (wordsAt (fetch m.core.state)) i := by
  simp [pack, show ¬384+i < 128 by omega, show ¬384+i < 256 by omega, show ¬384+i < 384 by omega,
    show 384+i < 448 by omega, show 384+i-384 = i by omega]

theorem region_next (m : Memory) (t : List Word) (i : Nat) (h : i < 64) :
    pack m t (448+i) = (wordsAt (fetch m.scratch.next)) i := by
  simp [pack, show ¬448+i < 128 by omega, show ¬448+i < 256 by omega, show ¬448+i < 384 by omega, show ¬448+i < 448 by omega,
    show 448+i < 512 by omega, show 448+i-448 = i by omega]

theorem region_meta (m : Memory) (t : List Word) (i : Nat) (h : i < 16) :
    pack m t (512+i) = (wordsAt (meta m)) i := by
  simp [pack, show ¬512+i < 128 by omega, show ¬512+i < 256 by omega, show ¬512+i < 384 by omega, show ¬512+i < 448 by omega, show ¬512+i < 512 by omega,
    show 512+i < 528 by omega, show 512+i-512 = i by omega]

theorem meta_store (m : Memory) (t : List Word) (p : Place) (v : Word) (k : Nat)
    (bound : k < 4)
    (addr : p.address = 512 + 4*k) (sz : p.byte = false)
    (after : meta (p.save m v) = change (meta m) k v)
    (outside : ∀ i, i < 512 ∨ 528 ≤ i → pack (p.save m v) t i = pack m t i) :
    pack (p.save m v) t = patch (pack m t) p.address p.byte v := by
  rw [addr, sz]
  apply patch_region _ _ (wordsAt (meta m)) 512 16 (4*k) false v
    (by simp [width]; omega) (region_meta m t)
  · intro i h
    rw [region_meta _ _ i h, after, bytes_change]
  · exact outside

theorem outside_eq (m n : Memory) (t : List Word) (i : Nat)
    (input : i < 128 → m.input = n.input)
    (output : 128 ≤ i → i < 256 → m.core.output = n.core.output)
    (staged : 256 ≤ i → i < 384 → m.scratch.staged = n.scratch.staged)
    (state : 384 ≤ i → i < 448 → m.core.state = n.core.state)
    (next : 448 ≤ i → i < 512 → m.scratch.next = n.scratch.next)
    (md : 512 ≤ i → i < 528 → meta m = meta n) :
    pack m t i = pack n t i := by
  simp only [pack]
  split
  · rw [input (by assumption)]
  split
  · rw [output (by omega) (by assumption)]
  split
  · rw [staged (by omega) (by assumption)]
  split
  · rw [state (by omega) (by assumption)]
  split
  · rw [next (by omega) (by assumption)]
  split
  · rw [md (by omega) (by assumption)]
  rfl

theorem meta_equal (m n : Memory) (p : m.pending = n.pending)
    (f : m.scratch.fault = n.scratch.fault) (a : m.scratch.age = n.scratch.age)
    (s : m.scratch.start = n.scratch.start) : meta m = meta n := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 | _+4 => simp [meta,p,f,a,s]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem store_packed (m : Memory) (t : List Word) (p : Place) (v : Word)
    (ok : p.valid = true) (canonical : p = .pending → v = 0 ∨ v = 1) :
    pack (p.save m v) t = patch (pack m t) p.address p.byte v := by
  cases p with
  | input k b =>
    simp [Place.valid] at ok
    have eq : 0 + k = k := Nat.zero_add _
    have hr := patch_region (pack m t) (pack (Place.save m v (.input k b)) t)
      (toRaw m.input) 0 128 k b v ok (region_input m t)
    rw [eq] at hr
    apply hr
    · intro i h
      rw [region_input _ _ _ h]
      simp only [Place.save, raw_update _ k b v ok]
    · intro i h
      apply outside_eq <;> intros <;> first | rfl | (apply meta_equal <;> rfl) | omega
  | output k b =>
    simp [Place.valid] at ok
    apply patch_region _ _ (toRaw m.core.output) 128 128 k b v ok (region_output m t)
    · intro i h
      rw [region_output _ _ _ h]
      simp only [Place.save, raw_update _ k b v ok]
    · intro i h
      apply outside_eq <;> intros <;> first | rfl | (apply meta_equal <;> rfl) | omega
  | staged k b =>
    simp [Place.valid] at ok
    apply patch_region _ _ (toRaw m.scratch.staged) 256 128 k b v ok (region_staged m t)
    · intro i h
      rw [region_staged _ _ _ h]
      simp only [Place.save, raw_update _ k b v ok]
    · intro i h
      apply outside_eq <;> intros <;> first | rfl | (apply meta_equal <;> rfl) | omega
  | state k =>
    simp [Place.valid] at ok
    apply patch_region _ _ (wordsAt (fetch m.core.state)) 384 64 (4*k) false v (by simp [width]; omega) (region_state m t)
    · intro i h
      rw [region_state _ _ _ h]
      simp only [Place.save, fetch_change _ k v ok, bytes_change]
    · intro i h
      apply outside_eq <;> intros <;> first | rfl | (apply meta_equal <;> rfl) | omega
  | next k =>
    simp [Place.valid] at ok
    apply patch_region _ _ (wordsAt (fetch m.scratch.next)) 448 64 (4*k) false v (by simp [width]; omega) (region_next m t)
    · intro i h
      rw [region_next _ _ _ h]
      simp only [Place.save, fetch_change _ k v ok, bytes_change]
    · intro i h
      apply outside_eq <;> intros <;> first | rfl | (apply meta_equal <;> rfl) | omega
  | pending =>
    apply meta_store _ _ _ _ 0 (by decide) rfl rfl
    · funext i
      rcases canonical rfl with rfl | rfl <;> match i with
      | 0 | 1 | 2 | 3 | _+4 => rfl
    · intro i h
      apply outside_eq <;> intros <;> first | rfl | (apply meta_equal <;> rfl) | omega
  | fault =>
    apply meta_store _ _ _ _ 1 (by decide) rfl rfl
    · funext i
      match i with
      | 0 | 1 | 2 | 3 | _+4 => rfl
    · intro i h
      apply outside_eq <;> intros <;> first | rfl | (apply meta_equal <;> rfl) | omega
  | age =>
    apply meta_store _ _ _ _ 2 (by decide) rfl rfl
    · funext i
      match i with
      | 0 | 1 | 2 | 3 | _+4 => rfl
    · intro i h
      apply outside_eq <;> intros <;> first | rfl | (apply meta_equal <;> rfl) | omega
  | start =>
    apply meta_store _ _ _ _ 3 (by decide) rfl rfl
    · funext i
      cases i with
      | zero => rfl
      | succ i => cases i with
        | zero => rfl
        | succ i => cases i with
          | zero => rfl
          | succ i => cases i <;> rfl
    · intro i h
      apply outside_eq <;> intros <;> first | rfl | (apply meta_equal <;> rfl) | omega

#print axioms read_packed
#print axioms store_packed

end ClockwingLower
