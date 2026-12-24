# Receiver observes the chosen source generation at every local release.
task Warm period 1000 deadline 180 fresh 300
clock jitter 10
input temperature : int[-400,1250] at 0
output alarm : bool at 0 fallback false
delay warm = temperature >= 650 for 2000 within 3100
write alarm = warm
ensures !result(alarm) || temperature >= 650
