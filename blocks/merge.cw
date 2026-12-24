# A request becomes eligible after two consecutive clear observations.
block Confirm
input request : bool
input clear : bool
output ready : bool
state previous : bool = false
requires !request || clear
next previous = request
write ready = previous && request
ensures !result(ready) || clear
end

# One transfer slot. Alternate priority on contention only.
block Selector
input west : bool
input east : bool
input clear : bool
output sendWest : bool
output sendEast : bool
state westFirst : bool = true
use w = Confirm(request = west, clear = clear)
use e = Confirm(request = east, clear = clear)
let both = w.ready && e.ready
next westFirst = select(both, !westFirst, westFirst)
write sendWest = w.ready && (!e.ready || westFirst)
write sendEast = e.ready && (!w.ready || !westFirst)
ensures !(result(sendWest) && result(sendEast))
ensures (result(sendWest) || result(sendEast)) == (w.ready || e.ready)
end

task Merge period 1000 deadline 180 fresh 180
input west : bool at 0
input east : bool at 1
input clear : bool at 2
output westGate : bool at 0 fallback false
output eastGate : bool at 1 fallback false
use line = Selector(west = west && clear, east = east && clear, clear = clear)
write westGate = line.sendWest
write eastGate = line.sendEast
ensures !result(westGate) || (west && clear)
ensures !result(eastGate) || (east && clear)
