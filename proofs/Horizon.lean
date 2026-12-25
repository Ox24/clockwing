/- A history bound is a claim about successful result values. Mark a
   cell true when two runs must agree on it. Start with no assumptions
   about old cells. Each invocation has identical arguments in both runs.
   The proof about the language semantics is in Retention.lean. -/
import IR
set_option autoImplicit false

namespace ClockwingHorizon
open ClockwingIR

abbrev Known := Nat → Bool
def unknown : Known := fun _ => false

/-- Reusing the same register on both sides fixes subtraction and
    comparisons. The instruction and its original obligations remain. -/
def cancels : Binary → Bool
  | .sub | .eq | .ne | .lt | .gt | .le | .ge => true
  | _ => false

def fixed (old r : Known) : Instr → Bool
  | .clock _ | .input .. | .literal _ => true
  | .old a .. => old a
  | .inv x | .next _ x .. | .write _ x .. => r x
  | .binary op x y => (x == y && cancels op) || (r x && r y)
  | .select c x y => r c && r x && r y
  | .check _ | .require _ | .ensure _ => true

def save (next : Known) (v : Bool) : Instr → Known
  | .next a .. => fun k => if k = a then v else next k
  | _ => next

def publishes (v : Bool) : Instr → Bool
  | .write .. => v
  | _ => true

def propagate (old next : Known) (pc : Nat) (rs : List Bool) :
    List Instr → Known × Bool
  | [] => (next, true)
  | op :: os =>
    let v := fixed old (fun i => rs.getD (pc-1-i) false) op
    let tail := propagate old (save next v op) (pc+1) (v::rs) os
    (tail.1, publishes v op && tail.2)

def step (code : List Instr) (old : Known) := propagate old old 0 [] code

def advance (code : List Instr) : Nat → Known → Known
  | 0, old => old
  | n+1, old => advance code n (step code old).1

def accepts (n : Nat) (code : List Instr) : Bool :=
  n ≤ 16 && (step code (advance code n unknown)).2

end ClockwingHorizon
