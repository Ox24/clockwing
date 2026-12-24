import IR

namespace ClockwingBlocks
open ClockwingIR

def delayTemplate (b x a p j d q : Nat) : List Instr :=
  [.old a 0 q 0, .old (a+1) 0 j 0, .literal 0, .literal 1,
   .literal p, .literal q, .literal d, .binary .eq b (b+2),
   .select (b+7) 0 (b+1), .binary .mul b (b+4), .binary .add (b+9) 0,
   .binary .sub (b+10) (b+8), .binary .ge (b+11) (b+6), .binary .and x (b+12),
   .binary .add b (b+3), .binary .min (b+5) (b+14), .select x (b+15) (b+2),
   .select x (b+8) (b+2), .next a (b+16) 0 q, .next (a+1) (b+17) 0 j]

def edgeTemplate (rise : Bool) (b x a : Nat) : List Instr :=
  [.old a 0 1 0, .inv (if rise then b else x),
   .binary .and (if rise then x else b) (b+1), .next a x 0 1]

end ClockwingBlocks
