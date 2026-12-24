/- The IR interpreter used here returns slot values, whereas ClockwingIR.walk
   returns range and assertion obligations. The named templates rule out
   all other instructions before the per-instance reduction. -/
namespace ClockwingBlocks
open ClockwingIR ClockwingTimer

def readSlot (rs : List Int) (n k : Nat) : Int := rs.getD (n-1-k) 0

def values (state : Nat → Int) (rs : List Int) (n : Nat) : List Instr → List Int
  | [] => rs
  | op :: rest =>
    let reg := readSlot rs n
    let value : Int := match op with
      | .old a _ _ _ => state a
      | .literal v => v
      | .inv i => 1-reg i
      | .binary op i k => calculate op (reg i) (reg k)
      | .select c i k => if reg c = 1 then reg i else reg k
      | .next _ i _ _ => reg i
      | _ => 0
    values state (value::rs) (n+1) rest

def delayValues (code : List Instr) (b : Nat) (state : Nat → Int) (rs : List Int) :=
  let v := values state rs b code
  (v.getD 6 0, v.getD 1 0, v.getD 0 0)

def edgeValues (code : List Instr) (b : Nat) (state : Nat → Int) (rs : List Int) :=
  let v := values state rs b code
  (v.getD 1 0, v.getD 0 0)

def bit (x : Bool) : Int := if x then 1 else 0

def delayExpr (p d q : Nat) (n first x u : Int) : Int × Int × Int :=
  let origin := if (if n = 0 then (1 : Int) else 0) = 1 then u else first
  let due := if n*p + u - origin ≥ d then (1 : Int) else 0
  (min x due, if x = 1 then min (q : Int) (n+1) else 0, if x = 1 then origin else 0)

def decision (p d q : Nat) (m : Memory) (x : Bool) (u : Nat) : Int × Int × Int :=
  let e := Event.sample x u
  let updated := clip q (ClockwingTimer.next m e)
  (bit (view p d m e), updated.count, updated.first)

theorem delay_arithmetic (p d q : Nat) (m : Memory) (x : Bool) (u : Nat) :
    delayExpr p d q m.count m.first (bit x) u = decision p d q m x u := by
  have cmp (a : Nat) :
      ((m.count : Int)*p + u - a ≥ d) ↔ d + a ≤ m.count*p + u := by
    rw [← Int.natCast_mul]
    omega
  cases x <;> by_cases he : m.count = 0
  all_goals
    simp [delayExpr, decision, clip, ClockwingTimer.next, zero, bit, view, origin,
          he, Int.ofNat_eq_coe, cmp]
    <;> split <;> omega

def edgeExpr (rising : Bool) (old now : Int) :=
  (if rising then min now (1-old) else min old (1-now), now)

theorem edge_arithmetic (rising old now : Bool) :
    edgeExpr rising (bit old) (bit now) =
      (bit (if rising then now && !old else old && !now), bit now) := by
  cases rising <;> cases old <;> cases now <;> decide

#print axioms delay_arithmetic
#print axioms edge_arithmetic
end ClockwingBlocks
