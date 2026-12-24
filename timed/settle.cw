# Qualify a signal observed high for at least 2 ms on consecutive snapshots.
task Settle period 1000 deadline 180 fresh 150
clock jitter 10
input present : bool at 0
output qualified : bool at 0 fallback false
output entered : bool at 1 fallback false
output left : bool at 2 fallback false

delay stable = present for 2000 within 3115
rise began = stable
fall ended = stable

write qualified = stable
write entered = began
write left = ended
ensures !result(qualified) || present
ensures !result(entered) || result(qualified)
ensures !result(left) || !result(qualified)
