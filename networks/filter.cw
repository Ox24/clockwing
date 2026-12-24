# The previous sample is state. Freshness follows the new sample only.
task Filter period 750 deadline 120 fresh 500
input sample : int[-400,1250] at 0
state previous : int[-400,1250] = 200
output filtered : int[-400,1250] at 0 fallback 0
let value = (previous + sample) / 2
next previous = sample
write filtered = value
ensures result(filtered) == value
