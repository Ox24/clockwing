/- The two sides of the time sample have separate budgets. Count all
   calls in a transfer, including any number of byte puts before begin
   and gets after finish. There is no assumption of a full 128-byte copy. -/
import Clockwing.Artifact
set_option autoImplicit false
namespace ClockwingLower
namespace Transfer
open ClockwingTrace ClockwingWasm

def accessOp (writing : Bool) (k v : Word) : Call :=
  if writing then .access (.put k v) else .access (.get k)

def accessCost (b : Module) (h : Raw) (writing : Bool) (k v : Word) : Nat :=
  if writing then count ⟨h,IO.args k v,[]⟩ b.put else count ⟨h,IO.args k 0,[]⟩ b.get

def amount (writing : Bool) := if writing then 12 else 6

def transfer (b : Module) (writing : Bool) (h : Raw) : List (Word × Word) → Option (Raw × Nat)
  | [] => some (h,0)
  | (k,v) :: xs => do
    let r ← invoke b h (accessOp writing k v)
    let rest ← transfer b writing r.1 xs
    return (rest.1, accessCost b h writing k v + rest.2)

theorem port_bound (t : Tree) (f : Frame) (out : Raw × Value)
    (ok : Tree.close (t.run f) = some out) :
    count f t ≤ (longest (flow t)).toNat := by
  have ran : t.run f ≠ .trap := by intro bad; rw [bad] at ok; contradiction
  have h := measured_bound t f ran
  omega

theorem single (p : Plan) (ok : Checked p) (m : Memory) (writing : Bool) (k v : Word) :
    accessCost (lower p) (pack m p.table) writing k v ≤ amount writing := by
  have h := one_call p ok m (accessOp writing k v)
  cases writing
  · have g := port_bound IO.get ⟨pack m p.table,IO.args k 0,[]⟩ _ h
    exact g
  · have g := port_bound IO.put ⟨pack m p.table,IO.args k v,[]⟩ _ h
    exact g

theorem many (p : Plan) (ok : Checked p) (m : Memory) (writing : Bool) (xs : List (Word × Word)) :
    ∃ (g : Memory) (cost : Nat),
      transfer (lower p) writing (pack m p.table) xs = some (pack g p.table,cost) ∧
      g.pending = m.pending ∧ g.core = m.core ∧ cost ≤ amount writing * xs.length := by
  induction xs generalizing m with
  | nil => exact ⟨m,0,rfl,rfl,rfl,by simp⟩
  | cons pair xs ih =>
    obtain ⟨k,v⟩ := pair
    let next := (eval p m (accessOp writing k v)).1
    obtain ⟨g,n,accessed,idle,same,limit⟩ := ih next
    refine ⟨g, accessCost (lower p) (pack m p.table) writing k v + n,?_,?_,?_,?_⟩
    · simp [transfer,one_call p ok]
      unfold next at accessed
      rw [accessed]
      rfl
    · exact idle.trans (by cases writing <;> rfl)
    · exact same.trans (by cases writing <;> rfl)
    · rw [List.length_cons,Nat.mul_succ]
      have := single p ok m writing k v
      omega

theorem flat_access (b : Module) (h : Raw) (writing : Bool) (k v : Word) :
    accessCost (normalize b) h writing k v = accessCost b h writing k v := by
  cases writing
  · exact (same_flat b.get _).2
  · exact (same_flat b.put _).2

theorem flat_io (b : Module) (h : Raw) (w : Bool) (xs : List (Word × Word)) :
    transfer (normalize b) w h xs = transfer b w h xs := by
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨k,v⟩ := x
    simp only [transfer, normalized_call, flat_access, ih]

structure Caps where
  head : Nat
  tail : Nat
  pair : Nat

def caps (p : Plan) : Caps :=
  ⟨(first p).toNat,Finish.liveBound p,(joint p).toNat⟩

def CoversWhen (admit : Core → Prop) (p : Plan) (b : Module) (c : Caps) : Prop :=
  ∀ (m : Memory) (ins : List (Word × Word)) (outs : List Word) (s : Stamp) (x : Word),
    m.pending = false → admit m.core → ∃ (h g k last : Raw) (read write : Nat) (v : Word),
      transfer b true (pack m p.table) ins = some (h,read) ∧
      invoke b h (.prepare s) = some (g,.i 0) ∧
      invoke b g (.finish x) = some (k,.i v) ∧
      transfer b false k (outs.map fun i => (i,0)) = some (last,write) ∧
      let front := read + chargeBegin b h s
      let back := chargeFinish b g x + write
      front ≤ 12 * ins.length + c.head ∧ back ≤ c.tail + 6 * outs.length ∧
      front + back ≤ 12 * ins.length + c.pair + 6 * outs.length

abbrev Covers := CoversWhen (fun _ => True)

theorem natural {x : Nat} {y : Int} (h : (x : Int) ≤ y) : x ≤ y.toNat := by omega

theorem separate (p : Plan) (m : Memory) (s : Stamp) (x : Word) (ok : Checked p) :
    Begin.ticks p m s ≤ (caps p).head ∧
    Finish.ticks p (Begin.staged p m s) x ≤ (caps p).tail := by
  constructor
  · dsimp only [caps, first, Begin.ticks]
    exact natural (measured_bound _ _ (Begin.live_path p m s ok))
  · rw [Finish.exact_ticks _ _ _ ok rfl]
    by_cases h : (Begin.staged p m s).scratch.fault = 0
    · exact Finish.live_price _ _ _ h
    · rw [Finish.reset_price _ _ _ h]
      simp only [caps, Finish.resetBound,Finish.liveBound,Finish.staleBound]
      omega

theorem total (i o a b n m : Nat) (c : Caps) (ni : i ≤ 12*n) (no : o ≤ 6*m)
    (head : a ≤ c.head) (tail : b ≤ c.tail) (pair : a+b ≤ c.pair) :
    i+a ≤ 12*n+c.head ∧ b+o ≤ c.tail+6*m ∧ i+a+(b+o) ≤ 12*n+c.pair+6*m := by omega

theorem cover_by (p : Plan) (ok : Checked p) (admit : Core → Prop) (c : Caps)
    (same_tail : c.tail = (caps p).tail) (same_pair : c.pair = (caps p).pair)
    (bound : ∀ (m : Memory) (s : Stamp), m.pending = false → admit m.core →
      Begin.ticks p m s ≤ c.head) : CoversWhen admit p (lower p) c := by
  intro m ins outs s x idle valid
  obtain ⟨a,i,ihold,pending,unchanged,ni⟩ := many p ok m true ins
  let mid := Begin.staged p a s
  let published := Finish.completed p mid x
  obtain ⟨z,o,ohold,_,_,no⟩ := many p ok published false (outs.map (fun k => (k,0)))
  refine ⟨pack a p.table,pack mid p.table,pack published p.table,pack z p.table,i,o,
    verdict p.limit mid.scratch x,ihold,Example.issue p ok a s (pending.trans idle),
    Example.endJob p ok mid x rfl,ohold,?_⟩
  have tail := (separate p a s x ok).2
  rw [← same_tail] at tail
  have front := bound a s (pending.trans idle) (by rwa [unchanged])
  have both := natural (coupled p a s a.input x ok (pending.trans idle))
  rw [List.length_map] at no
  refine total i o (Begin.ticks p a s) (Finish.ticks p mid x) ins.length outs.length
    c ni no front tail ?_
  rw [same_pair]
  dsimp only [caps,pairTicks] at both ⊢
  exact both

theorem covers (p : Plan) (ok : Checked p) : Covers p (lower p) (caps p) :=
  cover_by p ok (fun _ => True) (caps p) rfl rfl (fun m s _ _ => (separate p m s 0 ok).1)

theorem decoded_transfer (p : Plan) (ok : Checked p) (bs : List Nat)
    (decoded : Decode.read bs = some (normalize (lower p))) :
    ∃ b, Decode.read bs = some b ∧ Covers p b (caps p) := by
  refine ⟨_,decoded,?_⟩
  simp only [Covers,CoversWhen,flat_io,normalized_call,normalized_begin,normalized_finish]
  exact covers p ok

#print axioms decoded_transfer

end Transfer
end ClockwingLower
