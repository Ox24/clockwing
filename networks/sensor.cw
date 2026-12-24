# Test-only temperature acquisition. Tenths of a degree Celsius.
task Probe period 500 deadline 100 fresh 100
input raw : int[-400,1250] at 0
output sample : int[-400,1250] at 0 fallback 0
write sample = raw
ensures result(sample) == raw
