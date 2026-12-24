# Sort only after two consecutive good samples.
task Diverter period 1000 deadline 180 fresh 420
input detected : bool at 0
input ready : bool at 1
input blocked : bool at 2
state seen : bool = false
output divert : bool at 0 fallback false
output inhibit : bool at 1 fallback true
let good = detected && ready && !blocked
let open = seen && good
next seen = good
write divert = open
write inhibit = !open
assert !open || (ready && !blocked)
