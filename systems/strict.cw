# Identical control law to Thermal. The two budgets are tight.
task Strict period 10000 deadline 58 fresh 48
input temp : int[-40, 125] at 0
state on : bool = false
output fan : bool at 0 fallback true
let run = temp >= 65 || (on && temp > 55)
next on = run
write fan = run
ensures temp < 65 || result(fan)
