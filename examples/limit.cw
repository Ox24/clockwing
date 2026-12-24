# Signed fixed-point request and per-scan operating limits.
task Limit period 250 deadline 120 fresh 120
input request : int[-32768, 32767] at 0
input low : int[-2000, 0] at 4
input high : int[-100, 2000] at 8
output command : int[-2000, 2000] at 0 fallback 0
requires low <= high
write command = min(high, max(low, request))
ensures low <= result(command) && result(command) <= high
ensures request < low || request > high || result(command) == request
