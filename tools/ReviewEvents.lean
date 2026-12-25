/- Independent proposal for a FIFO manifest. Recompute the wall-clock
   service envelope from the actual guest and check its minimality. -/
import FirstScan
import ReviewInput
import Intervals
import Clockwing.GuestState
import Clockwing.GuestSharing
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 50000
set_option Elab.async false
namespace ReviewEvents
#clockwing_events

theorem parsed : ClockwingEvents.load manifest = some (setup,settings) := by decide +kernel
#print axioms parsed

noncomputable def charge (c : ClockwingLower.Transfer.Caps) : Nat :=
  let m := settings.target
  let work := m.both c
  let available := m.width - m.loss
  work + ((work + available - 1) / available) * m.loss

noncomputable def proposal (n : Nat) (src cfg file : List Nat) (i : ClockwingFront.Image)
    (h : ClockwingFront.Host) (c : ClockwingLower.Transfer.Caps) : ClockwingEvents.Handler :=
  ⟨settings.tasks.getD n ([],[]),src,cfg,file,
    ⟨n,i.header.period*1000,i.header.deadline*1000,h.jitter*1000,charge c⟩,c⟩
