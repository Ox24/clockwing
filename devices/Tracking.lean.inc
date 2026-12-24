/- Appended only to the independently checkable proof for Rank. -/
namespace Tracking
open ClockwingRank
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem conversion : Implements Delivery.plan := by
  constructor
  · intro u
    rfl
  · intro c
    rfl

theorem inputs : AcceptsBits Delivery.plan := by
  intro u d a b prev onCount offCount
  exact ⟨d,a,b,prev,onCount,offCount,by repeat' constructor⟩

theorem schedule : Profile Delivery.plan := by
  exact ⟨rfl,by unfold ClockwingLower.Logic.Window; decide⟩

theorem labels : Tracks Delivery.plan Delivery.published :=
  tracks _ _ _ conversion Delivery.verified inputs schedule Delivery.artifact

#print axioms conversion
#print axioms inputs
#print axioms schedule
#print axioms labels
end Tracking
