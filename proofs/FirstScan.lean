/- An independently checkable witness for a feasible first scan. It uses
   the actual guest API, including input byte transfers and both time gates.
   This witness establishes satisfiability at initialization only. -/
import Clockwing.Origin
set_option autoImplicit false

namespace ClockwingFront.FirstScan
open ClockwingTrace ClockwingLower

deriving instance DecidableEq for ClockwingLower.Value

def age (h : Host) (x : Nat) : Nat :=
  h.links.foldl (fun (t : Nat) l => max t ((Int.ofNat (h.phase+x+h.skew))-l.epoch).toNat) 0

def calls (i : Image) (h : Host) (x : Nat) (sample : List Nat) : List ClockwingTrace.Call :=
  let puts := sample.zipIdx.filterMap fun (v,k) =>
    if v = 0 then none
    else some (ClockwingTrace.Call.access (.put (BitVec.ofNat 32 k) (BitVec.ofNat 32 v)))
  let stamp : Stamp := ⟨0,0,1,BitVec.ofNat 32 (age h x),BitVec.ofNat 32 x⟩
  let gate := x + Host.cost h i - h.commit
  puts ++ [.prepare stamp,.finish (BitVec.ofNat 32 gate)]

def valid (i : Image) (h : Host) (x : Nat) (sample : List Nat) : Bool :=
  sample.length == 128 && sample.all (fun n => decide (n < 256)) &&
  decide (x ≤ h.jitter ∧ x + Host.cost h i ≤ i.header.deadline ∧
          age h x + Host.cost h i ≤ i.header.fresh)

def succeeds (file : List Nat) (ops : List ClockwingTrace.Call) : Prop :=
  ∃ b m, Decode.read file = some b ∧
    runRaw b (instantiate b) ops = some (m,List.replicate ops.length (.i 0))

def Possible (source profile file : List Nat) : Prop :=
  ∃ i h x sample,
    read source = some i ∧ Host.read profile = some h ∧ valid i h x sample = true ∧
    succeeds file (calls i h x sample)

theorem succeeds_of_reference (p : Plan) (file : List Nat) (cost : Int)
    (ops : List ClockwingTrace.Call) (ok : Certified p file cost)
    (works : answers ops (runSpec (reference p) (startSpec p) ops).2 =
       List.replicate ops.length (.i 0)) :
    succeeds file ops := by
  obtain ⟨_,b,actual,refines,_⟩ := ok
  obtain ⟨m,exec,_⟩ := refines.2 ops
  exact ⟨b,pack m p.table,actual,by rw [exec,works]⟩

#print axioms succeeds_of_reference
end ClockwingFront.FirstScan
