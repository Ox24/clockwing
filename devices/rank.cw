# Count normal uses of each command modulo 7. Tag 7 is reserved for fallback.
task Rank period 1000 deadline 180 fresh 420
input detected : bool at 0
input ready : bool at 1
input blocked : bool at 2
state seen : bool = false
state nopen : int[0,6] = 0
state nshut : int[0,6] = 0
output divert : bool at 0 fallback false
output inhibit : bool at 1 fallback true
output bit0 : bool at 2 fallback true
output bit1 : bool at 3 fallback true
output bit2 : bool at 4 fallback true

let good = detected && ready && !blocked
let open = seen && good
let rank = select(open, nopen, nshut)
let half = rank / 2
let top = half / 2
let inc = select(rank == 6, 0, min(6, rank + 1))
next nopen = select(open, inc, nopen)
next nshut = select(open, nshut, inc)
next seen = good
write divert = open
write inhibit = !open
write bit0 = rank != 2 * half
write bit1 = half != 2 * top
write bit2 = top == 1
assert !open || (ready && !blocked)
ensures select(result(bit0), 1, 0) + select(result(bit1), 2, 0) + select(result(bit2), 4, 0) == rank
ensures result(nopen) == select(open, inc, nopen)
ensures result(nshut) == select(open, nshut, inc)
