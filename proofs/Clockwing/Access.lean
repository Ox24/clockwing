/- The accessors are ordinary instructions, including both bounds
   tests in put, little-endian word loads, and the 64-bit error sentinel. -/
import Clockwing.Publish
set_option autoImplicit false
namespace ClockwingLower
open ClockwingTrace

namespace IO

def fail (wide : Bool) : Tree :=
  .branch false (.seq (.one (if wide then .big (-1) else .int (-1))) .stop) .skip

def check (wide : Bool) (limit : Nat) : Tree :=
  .block [.one (.get 0), .one (.int (BitVec.ofNat 32 limit)), .one (.bin .geU), fail wide]

def put : Tree :=
  .seq (check false 128) (.block [
    .one (.get 1), .one (.int 255), .one (.bin .gtU), fail false,
    .one (.get 0), .one (.get 1), .one (.store true), .one (.int 0)])

def get : Tree :=
  .seq (check false 128) (.block [.one (.get 0), .one (.load true 0 128)])

def word (n : Nat) : Tree :=
  .seq (check true n) (.block [.one (.get 0), .one (.int 2), .one (.bin .shl),
    .one (.load false 2 528), .one (.ext false)])

def args (k v : Word) : Nat → Value
  | 0 => .i k
  | 1 => .i v
  | _ => .i 0

def bad (wide : Bool) : Value := if wide then .j (-1) else .i (-1)

theorem index (k v : Word) (mem : Raw) (n : Nat) (wide : Bool) (small : n < 2^32) :
    Tree.run ⟨mem,args k v,[]⟩ (check wide n) =
    if k.toNat < n then .go ⟨mem,args k v,[]⟩ else .exit mem (bad wide) := by
  have cmp : (BitVec.ofNat 32 n).ule k = decide (n ≤ k.toNat) := by
    apply Bool.eq_iff_iff.mpr
    rw [BitVec.ule_iff_toNat_le, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, decide_eq_true_eq]
  simp only [check, Tree.block, Tree.run, Tree.prim, args, Tree.push, Pair32.run,
    fail, cmp, flag_decide, Nat.not_le]
  cases wide <;> by_cases b : k.toNat < n <;> simp only [b, if_true, if_false] <;> rfl

theorem bad_index (k v : Word) (h : Raw) (n : Nat) (wide : Bool) (small : n < 2^32)
    (out : ¬k.toNat < n) (rest : Tree) :
    Tree.call (args k v) h (.seq (check wide n) rest) = some (h, bad wide) := by
  rw [Tree.call, Tree.run, index _ _ _ _ _ small, if_neg out]
  rfl

theorem byte_of_nat (x : Word) :
    lo x = BitVec.ofNat 8 x.toNat := by
  rw [BitVec.ofNat_toNat]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [lo, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, Nat.zero_add]

theorem write_input (m : Memory) (k v : Word) :
    Place.save m v (.input k.toNat true) =
      {m with input := fun i => if i.val = k.toNat then BitVec.ofNat 8 v.toNat else m.input i} := by
  have eq : update m.input k.toNat true v =
      (fun i : Fin 128 => if i.val = k.toNat then BitVec.ofNat 8 v.toNat else m.input i) := by
    funext i
    simp only [update, patch, if_true, byte_of_nat]
    simp [toRaw]
  rw [Place.save,eq]

theorem put_ok (m : Memory) (table : List Word) (k v : Word) :
    Tree.call (args k v) (pack m table) put =
      if k.toNat < 128 ∧ v.toNat < 256 then
        some (pack (Place.save m v (.input k.toNat true)) table,.i 0)
      else some (pack m table,.i (-1)) := by
  by_cases hk : k.toNat < 128
  · have cmp : (255 : Word).ult v = decide (255 < v.toNat) := by
      apply Bool.eq_iff_iff.mpr
      rw [BitVec.ult_iff_toNat_lt, decide_eq_true_eq]
      rfl
    have region : (Place.input k.toNat true).valid = true := by
      simp [Place.valid,width]; omega
    have fit : k.toNat + width true ≤ 65536 := by simp [width]; omega
    rw [put, Tree.call, Tree.run, index _ _ _ _ _ (by decide), if_pos hk,
      store_packed _ _ _ _ region (by intro h; contradiction)]
    simp only [Tree.block, Tree.run, Tree.prim, args, Tree.push, fail, Bool.false_eq_true, if_false,
      Pair32.run, cmp, flag_decide, fit, if_true, Place.address, Place.byte, hk, true_and]
    by_cases h : v.toNat < 256
    · rw [if_pos (show ¬255 < v.toNat by omega), if_pos h]
      simp only [args, fit, if_true]; rfl
    · rw [if_neg (show ¬¬255 < v.toNat by omega), if_neg h]; rfl
  · rw [if_neg (by simp [hk])]
    exact bad_index k v _ 128 false (by decide) hk _

theorem get_ok (m : Memory) (table : List Word) (k : Word) :
    Tree.call (args k 0) (pack m table) get =
      if h : k.toNat < 128 then
        some (pack m table,.i ((m.core.output ⟨k.toNat,h⟩).zeroExtend 32))
      else some (pack m table,.i (-1)) := by
  by_cases hk : k.toNat < 128
  · have region : (Place.output k.toNat true).valid = true := by
      simp [Place.valid,width]; omega
    have fit : k.toNat + 128 + width true ≤ 65536 := by simp [width]; omega
    have eq := read_packed m table _ region
    simp only [Place.byte, Place.address, Place.read] at eq
    rw [Nat.add_comm] at eq
    rw [get, Tree.call, Tree.run, index _ _ _ _ _ (by decide), if_pos hk, dif_pos hk]
    simp only [Tree.block, Tree.run, Tree.prim, args, Tree.push, fit, if_true, eq]
    simp [Tree.close, decode, toRaw, hk]
  · rw [dif_neg hk]
    exact bad_index k 0 _ 128 false (by decide) hk _

theorem word_offset (k : Word) (small : k.toNat < 1031) :
    (Pair32.run k 2 .shl).toNat = 4*k.toNat := by
  change (k <<< (2 : Nat)).toNat = _
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  omega

theorem word_ok (m : Memory) (table : List Word) (k : Word) (small : table.length ≤ 1031) :
    Tree.call (args k 0) (pack m table) (word table.length) =
      if k.toNat < table.length then
        some (pack m table,.j ((tableAt table k.toNat).zeroExtend 64))
      else some (pack m table,.j (-1)) := by
  by_cases hk : k.toNat < table.length
  · have fit : 4*k.toNat + 528 + width false ≤ 65536 := by simp [width]; omega
    have eq := read_table m table k.toNat
    rw [Nat.add_comm] at eq
    rw [word, Tree.call, Tree.run, index _ _ _ _ _ (by omega), if_pos hk, if_pos hk]
    simp only [Tree.block, Tree.run, Tree.prim, args, Tree.push,
      word_offset k (by omega), fit, if_true, eq]
    rfl
  · rw [if_neg hk]
    exact bad_index k 0 _ table.length true (by omega) hk _

def call (n : Nat) (r : Raw) : Access → Option (Raw × Value)
  | .put k v => Tree.call (args k v) r put
  | .get k => Tree.call (args k 0) r get
  | .word k => Tree.call (args k 0) r (word n)

def reply (x : Int) : Access → Value
  | .word _ => .j (BitVec.ofInt 64 x)
  | _ => .i (BitVec.ofInt 32 x)

theorem access_ok (m : Memory) (s : Spec) (op : Access) (small : s.table.length ≤ 1031) :
    call s.table.length (pack m s.table) op =
      let q := access s m.core m.input op
      some (pack {m with input := q.1} s.table, reply q.2 op) := by
  cases op with
  | put k v =>
    simp only [call, access, put_ok, reply, write_input]
    by_cases ok : k.toNat < 128 ∧ v.toNat < 256
    · rw [if_pos ok, if_pos ok]; rfl
    · rw [if_neg ok, if_neg ok]; rfl
  | get k =>
    simp only [call, access, get_ok, reply]
    by_cases hk : k.toNat < 128
    · simp [hk, BitVec.ofInt_ofNat, BitVec.ofNat_toNat]
    · rw [dif_neg hk, dif_neg hk]; rfl
  | word k =>
    simp only [call, access, word_ok _ _ _ small, reply]
    by_cases hk : k.toNat < s.table.length
    · simp [tableAt, hk, List.getElem?_eq_getElem hk, BitVec.ofInt_ofNat, BitVec.ofNat_toNat]
    · simp only [List.getElem?_eq_none (Nat.le_of_not_lt hk), if_neg hk]; rfl

#print axioms access_ok

end IO
end ClockwingLower
