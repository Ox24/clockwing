/- The maxima include byte I/O. Use the requested addresses in any
   order, with or without duplicates. Rewriting the very same byte
   preserves the input of an existing maximum-cost execution. -/
import Clockwing.Service
set_option autoImplicit false
namespace ClockwingLower
namespace Transfer
open ClockwingTrace

def address (k : Fin 128) := BitVec.ofNat 32 k.val

def refresh (h : Raw) (k : Fin 128) : Word × Word :=
  (address k, (h k.val).zeroExtend 32)

theorem port_small (k : Fin 128) : (address k).toNat = k.val := by
  simp [address,Nat.mod_eq_of_lt (show k.val < 2^32 by omega)]

theorem put_price (k v : Word) (h : Raw) (inside : k.toNat < 128) (byte : v.toNat < 256) :
    Tree.call (IO.args k v) h IO.put = some (patch h k.toNat true v,.i 0) ∧
    count ⟨h,IO.args k v,[]⟩ IO.put = 12 := by
  have cmp : (255 : Word).ult v = false := by
    have := BitVec.ult_iff_toNat_lt (x := (255 : Word)) (y := v)
    simp only [Bool.eq_false_iff, ne_eq, this]
    change ¬255 < v.toNat
    omega
  have cmp2 : (128 : Word).ule k = false := by
    simp only [Bool.eq_false_iff, ne_eq, BitVec.ule_iff_toNat_le]
    exact Nat.not_le.mpr inside
  have fit : k.toNat + width true ≤ 65536 := by simp [width]; omega
  simp only [IO.put, IO.check, IO.fail, count, Tree.call, Tree.block, Tree.run, Tree.prim,
    IO.args, Tree.push, Bool.false_eq_true, if_false, Pair32.run,
    show BitVec.ofNat 32 128 = (128 : Word) from rfl, cmp,cmp2,
    show flag false = 0 from rfl, fit, if_true]
  exact ⟨rfl,True.intro⟩

theorem get_price (k : Word) (h : Raw) (inside : k.toNat < 128) :
    (∃ v, Tree.call (IO.args k 0) h IO.get = some (h,v)) ∧
    count ⟨h,IO.args k 0,[]⟩ IO.get = 6 := by
  have cmp : (128 : Word).ule k = false := by
    simp only [Bool.eq_false_iff, ne_eq, BitVec.ule_iff_toNat_le]
    exact Nat.not_le.mpr inside
  have fit : k.toNat + 128 + width true ≤ 65536 := by simp [width]; omega
  simp only [IO.get, IO.check, IO.fail, count, Tree.call, Tree.block, Tree.run, Tree.prim,
    IO.args, Tree.push, Bool.false_eq_true, if_false, Pair32.run,
    show BitVec.ofNat 32 128 = (128 : Word) from rfl, cmp,
    show flag false = 0 from rfl, fit, if_true]
  exact ⟨⟨_,rfl⟩,True.intro⟩

theorem renew (h : Raw) (k : Fin 128) :
    patch h (address k).toNat true ((h k.val).zeroExtend 32) = h := by
  rw [port_small]
  funext i
  simp only [patch, if_true]
  by_cases same : i = k.val
  · rw [if_pos same,same]
    have small := (h k.val).isLt
    rw [IO.byte_of_nat,BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by omega),BitVec.ofNat_toNat]
    simp
  · rw [if_neg same]

theorem inputs (p : Plan) (h : Raw) (xs : List (Fin 128)) :
    transfer (lower p) true h (xs.map (refresh h)) = some (h,12*xs.length) := by
  induction xs with
  | nil => rfl
  | cons k ks ih =>
    let v := (h k.val).zeroExtend 32
    have byte : v.toNat < 256 := by
      have small := (h k.val).isLt
      simp only [v,BitVec.toNat_setWidth]
      omega
    obtain ⟨step,fee⟩ := put_price (address k) v h (by rw [port_small];exact k.isLt) byte
    have call : invoke (lower p) h (accessOp true (address k) v) = some (h,.i 0) := by
      rw [show patch h (address k).toNat true v = h from renew h k] at step
      exact step
    have paid : accessCost (lower p) h true (address k) v = 12 := fee
    rw [List.map_cons,transfer]
    simp only [refresh,show (h k.val).zeroExtend 32 = v from rfl,call,
      bind, Option.bind, ih, paid, List.length_cons, Nat.mul_succ, Nat.add_comm 12]
    rfl

theorem outputs (p : Plan) (h : Raw) (xs : List (Fin 128)) :
    transfer (lower p) false h (xs.map fun k => (address k,0)) = some (h,6*xs.length) := by
  induction xs with
  | nil => rfl
  | cons k ks ih =>
    obtain ⟨⟨v,step⟩,fee⟩ := get_price (address k) h (by rw [port_small];exact k.isLt)
    have call : invoke (lower p) h (accessOp false (address k) 0) = some (h,v) := step
    have paid : accessCost (lower p) h false (address k) 0 = 6 := fee
    rw [List.map_cons,transfer]
    simp only [call, bind, Option.bind, ih, paid, List.length_cons, Nat.mul_succ, Nat.add_comm 6]
    rfl

/-- For every pair of address lists, even the full 128-byte images,
    some reachable job pays both charges in full. There is no claim
    that any execution attains its assumed running time. -/
def Saturates (bs : List Nat) (a d : Nat) : Prop :=
  ∃ b, Decode.read bs = some b ∧
    ∀ ins outs : List (Fin 128),
      ∃ (ops : List Call) (vs : List Value) (h g k : Raw) (s : Stamp) (x v : Word),
        runRaw b (instantiate b) ops = some (h,vs) ∧
        transfer b true h (ins.map (refresh h)) = some (h,12 * ins.length) ∧
        invoke b h (.prepare s) = some (g,.i 0) ∧
        invoke b g (.finish x) = some (k,.i v) ∧
        transfer b false k (outs.map fun i => (address i,0)) = some (k,6 * outs.length) ∧
        chargeBegin b h s = a ∧ chargeFinish b g x = d

theorem full_cost (p : Plan) (bs : List Nat) (a d : Nat)
    (read : Decode.read bs = some (normalize (lower p))) (hit : Simultaneous bs a d) :
    Saturates bs a d := by
  obtain ⟨b,hb,⟨ops,vs,h,g,k,s,x,v,pre,first,last,left,right⟩,_⟩ := hit
  rw [read] at hb
  cases hb
  refine ⟨_,read,?_⟩
  intro ins outs
  refine ⟨ops,vs,h,g,k,s,x,v,pre,?_,first,last,?_,left,right⟩
  · rw [flat_io]
    exact inputs p h ins
  · rw [flat_io]
    exact outputs p k outs

#print axioms full_cost

end Transfer
end ClockwingLower
