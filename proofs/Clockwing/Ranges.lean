/- The declared storage invariant is inductive. Each write either fills
   the whole field we are tracking or leaves it untouched. The proof
   treats the state cells and byte-addressed output image uniformly. -/
import Clockwing.Converse
set_option autoImplicit false
namespace ClockwingLower
namespace Logic
open ClockwingTrace ClockwingIR

inductive Zone where
  | cell (i : Nat)
  | port (k : Nat) (bit : Bool)
deriving DecidableEq

def Zone.valid : Zone → Bool
  | .cell i => decide (i < 16)
  | .port k b => decide (k + width b ≤ 128)

def Zone.small : Zone → Bool
  | .port _ b => b
  | .cell _ => false

def Zone.read (c : Core) : Zone → Word
  | .cell i => fetch c.state i
  | .port k b => decode (toRaw c.output) k b

def Zone.put (c : Core) (v : Word) : Zone → Core
  | .cell i => {c with state := replace c.state i v}
  | .port k b => {c with output := update c.output k b v}

def Zone.apart : Zone → Zone → Bool
  | .cell i, .cell j => i != j
  | .port i a, .port j b => decide (i + width a ≤ j ∨ j + width b ≤ i)
  | _, _ => true

theorem self_read (z : Zone) (c : Core) (x : Word) (ok : z.valid = true)
    (tiny : z.small = true → Bit x.toInt) :
    z.read (z.put c x) = x := by
  cases z with
  | cell i =>
    simp [Zone.valid] at ok
    simp [Zone.read,Zone.put,fetch,replace,ok]
  | port k b =>
    simp [Zone.valid] at ok
    rw [Zone.put,Zone.read,read_after_update _ _ _ _ ok,trim_exact x b tiny]

theorem disjoint_read (z other : Zone) (c : Core) (x : Word)
    (ok : z.valid = true) (away : z.apart other = true) :
    z.read (other.put c x) = z.read c := by
  cases z <;> cases other
  case cell.port | port.cell => rfl
  case cell.cell i j =>
    simp [Zone.valid, Zone.apart] at ok away
    simp [Zone.read,Zone.put,fetch,replace,ok,away]
  case port.port i a j b =>
    simp [Zone.valid, Zone.apart] at ok away
    have same : ∀ k, i ≤ k → k < i+width a →
        toRaw (update c.output j b x) k = toRaw c.output k := by
      intro k left right
      have inside : k < 128 := by omega
      simp only [toRaw, dif_pos inside, update]
      rw [patch_outside _ j b x k (by omega)]
      simp [toRaw,inside]
    rw [Zone.read,Zone.put,Zone.read]
    cases a <;> simp only [width, Bool.false_eq_true,if_false,if_true] at same
    · simp [decode,same i (by omega) (by omega),same (i+1) (by omega) (by omega),
        same (i+2) (by omega) (by omega),same (i+3) (by omega) (by omega)]
    · simp [decode,same i (by omega) (by omega)]

structure Range where
  zone : Zone
  low : Int
  high : Int
deriving DecidableEq

def fields (p : Plan) : List Range :=
  p.outputs.map (fun f => ⟨.port f.addr (f.width == 1), f.low, f.high⟩) ++
  p.states.map (fun f => ⟨.cell f.addr, f.low, f.high⟩)

def Range.allows (d : Range) (x : Word) : Prop := d.low ≤ x.toInt ∧ x.toInt ≤ d.high

def Range.valid (d : Range) : Bool :=
  d.zone.valid && bounded d.low d.high && (!d.zone.small || (d.low == 0 && d.high == 1))

def InRange (p : Plan) (c : Core) : Prop :=
  ∀ d ∈ fields p, d.allows (d.zone.read c)

def draft (s : Scratch) : Core := ⟨s.next,s.staged⟩

theorem bit_size (d : Range) (ok : d.valid = true) (v : Word) (h : d.allows v)
    (small : d.zone.small = true) : Bit v.toInt := by
  simp [Range.valid,small] at ok
  unfold Range.allows at h
  unfold Bit
  omega

theorem fill (d : Range) (ok : d.valid = true) (c : Core) (x : Word) (inBand : d.allows x) :
    d.allows (d.zone.read (d.zone.put c x)) := by
  rw [self_read _ _ _ ((Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp ok).1).1)
    (bit_size d ok x inBand)]
  exact inBand

theorem apart (d : Range) (ok : d.valid = true) (c : Core) (x : Word) (other : Zone)
    (away : d.zone.apart other = true) (h : d.allows (d.zone.read c)) :
    d.allows (d.zone.read (other.put c x)) := by
  rw [disjoint_read _ _ _ _ ((Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp ok).1).1) away]
  exact h

def zone : Target → Zone
  | .out k b _ => .port k b
  | .cell i _ => .cell i

def permits (d : Range) (t : Target) : Bool :=
  if d.zone = zone t then decide (d.low ≤ t.fallback.toInt ∧ t.fallback.toInt ≤ d.high)
  else d.zone.apart (zone t)

def destination : Instr → Option Range
  | .next k _ a b => some ⟨.cell k,a,b⟩
  | .write k _ a b bit _ => some ⟨.port k bit,a,b⟩
  | _ => none

def compatible (d : Range) (op : Instr) : Bool :=
  match op with
  | .clock _ => d.zone.apart (.cell 14) && d.zone.apart (.cell 15)
  | _ =>
    match destination op with
    | none => true
    | some e => decide (e = d) || d.zone.apart e.zone

def tracks (p : Plan) (d : Range) : Bool :=
  d.valid && p.targets.any (fun t => decide (d.zone = zone t)) &&
    p.targets.all (permits d) && p.code.any (fun op => decide (destination op = some d)) &&
    p.code.all (compatible d)

def declared (p : Plan) : Instr → Bool
  | .old k a b _ => decide ((⟨.cell k,a,b⟩ : Range) ∈ fields p)
  | _ => true

def schema (p : Plan) : Bool := (fields p).all (tracks p) && p.code.all (declared p) &&
  (!p.limit.clocked || p.code.any isClock)

#print axioms fill
#print axioms apart

end Logic
end ClockwingLower
