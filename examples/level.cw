# Fixed point low-pass filter, in thousandths of full scale.
task Level period 500 deadline 100 fresh 100
input raw : int[0, 1000] at 0
state avg : int[0, 1000] = 0
output filtered : int[0, 1000] at 0 fallback 0
let value = (3 * avg + raw) / 4
next avg = value
write filtered = value
ensures result(filtered) <= 1000
