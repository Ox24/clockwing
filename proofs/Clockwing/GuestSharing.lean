/- The checked slot assignment and the decoded guest refer to the same
   source image. Cost and service bounds are derived from retained code. -/
import Sharing
import Clockwing.Origin
set_option autoImplicit false

namespace ClockwingSharing.Guest
open ClockwingFront ClockwingLower
open ClockwingLower.Logic

def Preserved (source profile file : List Nat) (caps : Transfer.Caps) : Prop :=
  ∃ (p : Functions.Expansion) (h : Host),
    entry source = some p ∧ ClockwingFront.read source = some p.program ∧
    Host.read profile = some h ∧ Equivalent p ∧
    (∀ a s, domain a s 0 [] p.original → goals a s 0 [] p.original) ∧
    Host.Admitted h p.program ∧
    ClockwingLower.Certified (build p.program h) file caps.pair ∧
    Transfer.Runs (build p.program h) file caps

theorem preserved {source profile file : List Nat} {i : ClockwingFront.Image}
    {caps : Transfer.Caps} (parsed : ClockwingFront.read source = some i)
    (validated : linked source i = true) (cert : Delivered source profile file caps) :
    Preserved source profile file caps := by
  obtain ⟨p,full,same,eq⟩ := entry_checked validated
  subst i
  obtain ⟨other,h,read,host,_,admission,_,checked,bytes,cost⟩ := cert
  rw [parsed] at read
  cases read
  refine ⟨p,h,full,parsed,host,eq,?_,admission,bytes,cost⟩
  intro a s legal
  exact (eq.safe a s).mpr (promise_of_safe _ _ _ (checked.contract a s) ((eq.admits a s).mp legal))

#print axioms preserved
end ClockwingSharing.Guest
