/- The stronger split budget applies after any reachable history.
   When both per-call limits add up to the witnessed joint maximum,
   one execution reaches them simultaneously. -/
import Clockwing.Price
import Clockwing.Cut
set_option autoImplicit false
namespace ClockwingLower
namespace Transfer
open ClockwingTrace

def validCaps (p : Plan) (n : Nat) : Caps :=
  ⟨(Cut.head p n).toNat,Finish.liveBound p,(joint p).toNat⟩

theorem protected_transfer (p : Plan) (n : Nat) (ok : Logic.Verified p) (cut : Cut.Screen p n)
    (bs : List Nat) (decoded : Decode.read bs = some (normalize (lower p))) :
    ∃ b, Decode.read bs = some b ∧ CoversWhen (Logic.InRange p) p b (validCaps p n) := by
  refine ⟨_,decoded,?_⟩
  simp only [CoversWhen,flat_io,normalized_call,normalized_begin,normalized_finish]
  refine cover_by p ok.plan (Logic.InRange p) (validCaps p n) ?_ ?_ ?_
  · simp only [validCaps,caps]
  · simp only [validCaps,caps]
  · intro m s idle prior
    dsimp only [validCaps]
    exact natural (Cut.bounded_begin p n m s ok cut prior idle)

def Charges (b : Module) (front back : Nat) : Prop :=
  ∃ (ops : List Call) (vs : List Value) (h g k : Raw) (s : Stamp) (x v : Word),
    runRaw b (instantiate b) ops = some (h,vs) ∧
    invoke b h (.prepare s) = some (g,.i 0) ∧
    invoke b g (.finish x) = some (k,.i v) ∧
    chargeBegin b h s = front ∧ chargeFinish b g x = back

theorem parts (b : Module) (n : Int) (hit : Occurs b n) :
    ∃ (a d : Nat), Charges b a d ∧ (a : Int) + d = n := by
  obtain ⟨ops,vs,h,g,k,s,x,v,pre,begun,done,tally⟩ := hit
  exact ⟨_,_,⟨ops,vs,h,g,k,s,x,v,pre,begun,done,rfl,rfl⟩,tally⟩

theorem by_call (p : Plan) (n : Nat) (ok : Logic.Verified p) (cut : Cut.Screen p n)
    (a d : Nat) (hit : Charges (lower p) a d) :
    a ≤ (validCaps p n).head ∧ d ≤ (validCaps p n).tail := by
  obtain ⟨ops,vs,h,g,k,s,x,v,prefixOk,firstOk,_,rfl,rfl⟩ := hit
  obtain ⟨m,ran,_,_,_,prior,_⟩ := Logic.enforced p ok ops
  rw [ran] at prefixOk
  cases prefixOk
  have hh := Begin.begin_call p m s ok.plan.ops ok.plan.beginLocals
  change Tree.call (localize (Begin.shape p) (Begin.enter m s).bank) _ (Begin.code p) = _ at firstOk
  rw [hh] at firstOk
  cases idle : m.pending with
  | true => simp [Begin.official,idle] at firstOk
  | false =>
    simp only [Begin.official,idle,Bool.false_eq_true,if_false] at firstOk
    cases firstOk
    have head := natural (Cut.bounded_begin p n m s ok cut prior idle)
    have tail := (separate p m s x ok.plan).2
    dsimp only [validCaps]
    dsimp only [caps] at tail
    exact ⟨head,tail⟩

def Simultaneous (bs : List Nat) (a d : Nat) : Prop :=
  ∃ b, Decode.read bs = some b ∧ Charges b a d ∧
    ∀ x y, Charges b x y → x ≤ a ∧ y ≤ d

theorem sharp_split (p : Plan) (n a d : Nat) (ok : Logic.Verified p) (cut : Cut.Screen p n)
    (bs : List Nat) (decoded : Decode.read bs = some (normalize (lower p)))
    (front : (validCaps p n).head = a) (back : (validCaps p n).tail = d)
    (jointHit : Exact bs ((a : Int)+d)) : Simultaneous bs a d := by
  obtain ⟨b,h,best⟩ := jointHit
  have limit : ∀ x y, Charges b x y → x ≤ a ∧ y ≤ d := by
    intro x y reached
    rw [decoded] at h
    cases h
    simp only [Charges,normalized_init,normalized_calls,normalized_call,normalized_begin,
      normalized_finish] at reached
    rw [← front, ← back]
    exact by_call p n ok cut x y reached
  obtain ⟨x,y,reached,sum⟩ := parts _ _ best.1
  obtain ⟨leX,leY⟩ := limit x y reached
  have left : x = a := by omega
  have right : y = d := by omega
  rw [left,right] at reached
  exact ⟨b,h,reached,limit⟩

#print axioms protected_transfer
#print axioms sharp_split
end Transfer
end ClockwingLower
