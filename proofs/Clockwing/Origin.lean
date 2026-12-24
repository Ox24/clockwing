/- One statement joins the source and profile readers to the actual bytes
   of a closed direct module. Source semantics is defined by expansion to
   the small, checked IR. The claim is specific to the three byte strings. -/
import Clockwing.Service
import Isolation
import HostProfile
set_option autoImplicit false

namespace ClockwingFront
open ClockwingLower

def build (i : Image) (h : Host) : Plan :=
  ⟨i.header.period, h.phase, ⟨BitVec.ofNat 32 i.header.deadline, BitVec.ofNat 32 i.header.fresh,
    BitVec.ofNat 32 h.commit, BitVec.ofNat 32 h.jitter, BitVec.ofNat 32 (Host.cost h i),
    i.header.jitter.isSome⟩,i.code,i.outputs,i.states⟩

def Delivered (src profile file : List Nat) (caps : Transfer.Caps) : Prop :=
  ∃ (i : Image) (h : Host),
    read src = some i ∧ Host.read profile = some h ∧ Separate i ∧ Host.Admitted h i ∧
    ClockwingIR.validLayout i.inputs i.outputs i.states i.code = true ∧
    Logic.Verified (build i h) ∧ Certified (build i h) file caps.pair ∧
    Transfer.Runs (build i h) file caps

theorem delivered (src profile file : List Nat) (caps : Transfer.Caps)
    (i : Image) (h : Host) (p : Plan)
    (source : read src = some i) (config : Host.read profile = some h)
    (owners : owned i = true) (admitted : Host.passes h i = true)
    (layout : ClockwingIR.validLayout i.inputs i.outputs i.states i.code = true)
    (same : build i h = p)
    (checked : Logic.Verified p) (artifact : Certified p file caps.pair)
    (service : Transfer.Runs p file caps) :
    Delivered src profile file caps := by
  subst p
  exact ⟨i,h,source,config,isolation i owners,Host.admission h i admitted,layout,
         checked,artifact,service⟩

#print axioms delivered
end ClockwingFront
