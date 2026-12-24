# Peak detector on signed samples. Full-width intermediate arithmetic.
task Envelope period 125 deadline 110 fresh 110
input sample : int[-32768, 32767] at 0
state peak : int[0, 32768] = 0
output level : int[0, 32768] at 0 fallback 0
let magnitude = max(0, max(sample, 0 - sample))
let held = max(magnitude, peak - 128)
next peak = held
write level = held
ensures result(level) >= magnitude
