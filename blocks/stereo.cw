# Full-wave peak detection in two independent sampled channels.
block Peak
input sample : int[-1000,1000]
output level : int[0,1000]
state held : int[0,1000] = 0
let magnitude = max(sample, 0 - sample)
let value = max(0, max(held - 50, magnitude))
next held = value
write level = value
ensures result(level) >= magnitude
ensures result(held) == result(level)
end

task Stereo period 500 deadline 150 fresh 150
input left : int[-1000,1000] at 0
input right : int[-1000,1000] at 4
output peakL : int[0,1000] at 0 fallback 0
output peakR : int[0,1000] at 4 fallback 0
output overload : bool at 8 fallback true
use l = Peak(sample = left)
use r = Peak(sample = right)
write peakL = l.level
write peakR = r.level
write overload = max(l.level, r.level) >= 950
ensures result(overload) || (result(peakL) < 950 && result(peakR) < 950)
