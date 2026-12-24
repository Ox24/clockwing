# Complete the hysteresis and state relation in Section II.
task Thermal period 10000 deadline 200 fresh 220
input temp : int[-40, 125] at 0
state on : bool = false
output fan : bool at 0 fallback true
let run = temp >= 65 || (on && temp > 55)
let mid = temp > 55 && temp < 65
next on = run
write fan = run
ensures temp < 65 || result(fan)
ensures temp > 55 || !result(fan)
ensures !mid || result(fan) == on
ensures result(on) == result(fan)
