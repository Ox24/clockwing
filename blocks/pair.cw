# Two rising-edge detectors sampled on one clock.
block Dwell
input present : bool
output stable : bool
output pulse : bool
delay qualified = present for 2000 within 3180
rise entered = qualified
write stable = qualified
write pulse = entered
ensures !result(pulse) || result(stable)
end

task Pair period 1000 deadline 200 fresh 200
clock jitter 10
input a : bool at 0
input b : bool at 1
output aStable : bool at 0 fallback false
output bStable : bool at 1 fallback false
output aPulse : bool at 2 fallback false
output bPulse : bool at 3 fallback false
use left = Dwell(present = a)
use right = Dwell(present = b)
write aStable = left.stable
write bStable = right.stable
write aPulse = left.pulse
write bPulse = right.pulse
