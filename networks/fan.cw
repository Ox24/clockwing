# Demonstration fallback only. No live hardware.
task Fan period 1000 deadline 100 fresh 940
input filtered : int[-400,1250] at 0
output fan : bool at 0 fallback true
write fan = filtered >= 650
ensures result(fan) == (filtered >= 650)
