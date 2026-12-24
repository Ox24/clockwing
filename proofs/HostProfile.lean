/- Read the actual .host bytes independently. Hosts have a whitespace
   grammar, unlike the expression grammar used for tasks. -/
import Expansion
import Rules
import Timer

namespace ClockwingFront

structure Channel where
  label : List Nat
  epoch : Int
  early : Nat
  late : Nat
deriving DecidableEq

structure Host where
  jitter : Nat
  fixed : Nat
  step : Nat
  commit : Nat
  memory : Nat
  phase : Nat
  skew : Nat
  links : List Channel
deriving DecidableEq

namespace Host

abbrev Bytes := List Nat
abbrev Fields := List (Nat × Nat) × List Channel

def collect {α : Type} (current : List α) (rest : List (List α)) :=
  if current.isEmpty then rest else current.reverse :: rest

def words (comment : Bool) (rev : Bytes) (row : List Bytes)
    (rows : List (List Bytes)) : Bytes → Option (List (List Bytes))
  | [] => some (collect (collect rev row) rows).reverse
  | c :: cs =>
    if c > 255 then none
    else if c == 10 then words false [] [] (collect (collect rev row) rows) cs
    else if comment || c == 35 then words true rev row rows cs
    else if Lexer.space c then words false [] (collect rev row) rows cs
    else if c < 33 || c > 126 then none
    else words false (c::rev) row rows cs

def decimal (xs : Bytes) : Option Nat := do
  let digits := if xs.head? == some 43 then xs.drop 1 else xs
  guard (!digits.isEmpty)
  digits.foldlM (fun (n : Nat) c => do
    guard (Lexer.digit c)
    let v := 10*n+(c-48)
    guard (v ≤ 4294967295)
    return v) 0

def epoch (xs : Bytes) : Option Int := do
  let n ← match xs with
    | 45::tail => do
      guard (tail.head? != some 43)
      pure (-(Int.ofNat (← decimal tail)))
    | _ => do pure (Int.ofNat (← decimal xs))
  guard (-2147483648 ≤ n && n ≤ 2147483647)
  return n

def row (m : Fields) : List Bytes → Option Fields
  | [field,val] => do
    let name := packWord field
    guard (m.1.length < 7 && (m.1.lookup name).isNone)
    return ((name,← decimal val)::m.1,m.2)
  | [field,label,e,lo,hi] => do
    guard (packWord field == key "link" && m.2.length < 32)
    guard (!label.isEmpty && label.all (fun c => Lexer.letter c || Lexer.digit c || c == 95))
    guard (!m.2.any (fun x => x.label == label))
    let l ← decimal lo
    let h ← decimal hi
    guard (l ≤ h)
    return (m.1,⟨label,← epoch e,l,h⟩::m.2)
  | _ => none

def read (raw : Bytes) : Option Host := do
  guard (raw.length ≤ 16384)
  let data ← words false [] [] [] raw
  let (m,links) ← data.foldlM row ([],[])
  let j ← m.lookup (key "jitter")
  let b ← m.lookup (key "fixed")
  let k ← m.lookup (key "step")
  let z ← m.lookup (key "commit")
  let mem ← m.lookup (key "memory")
  let x ← m.lookup (key "phase")
  let r ← m.lookup (key "skew")
  guard (b > 0 && k > 0 && z > 0 && (!links.isEmpty || r == 0))
  return ⟨j,b,k,z,mem,x,r,links.reverse⟩

def cost (h : Host) (i : Image) :=
  h.fixed + i.code.length*h.step + h.commit

def link (l : Channel) : Clockwing.Link := ⟨l.epoch,l.early,l.late⟩

open ClockwingTimer

def timerOK (p j c : Nat) (d : Delay) : Bool :=
  let q := (d.duration+j+p-1)/p
  decide (0 < q ∧ (q-1)*p < d.duration+j ∧ d.duration+j ≤ q*p ∧ j < p) &&
  match d.limit with
  | none => true
  | some budget => decide (window p d.duration j q + c ≤ budget)

def Responsive (p j c : Nat) (d : Delay) : Prop :=
  ∀ bound, d.limit = some bound →
    ∀ u, streamOK j u → (∃ n, earliest p d.duration u n) ∧
    ∀ n work, earliest p d.duration u n → work ≤ c → n*p+u n+work ≤ u 0+bound

theorem timer_ok (p j c : Nat) (d : Delay) (ok : timerOK p j c d = true) :
    Responsive p j c d := by
  intro budget given u valid
  let q := (d.duration+j+p-1)/p
  simp only [timerOK,given,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨pos,early,late,sep⟩,paid⟩ := ok
  constructor
  · obtain ⟨n,_,first⟩ := has_first p d.duration u q (limit p d.duration j q u valid late)
    exact ⟨n,first⟩
  · intro n work first cost
    exact Nat.le_trans (reaction p d.duration j q c pos early late sep u valid n work first cost)
      (Nat.add_le_add_left paid _)

def endpoints (h : Host) (i : Image) (l : Channel) : Bool :=
  decide (l.early ≤ l.late ∧
    Clockwing.lower (link l) + h.skew ≤ (h.phase : Int) ∧
    (h.phase : Int) + h.skew ≤ Clockwing.upper (link l) i.header.period
      h.jitter (cost h i) i.header.fresh)

def passes (h : Host) (i : Image) : Bool :=
  decide (h.jitter + h.fixed + i.code.length*h.step + h.commit ≤ i.header.deadline ∧
    1280 ≤ h.memory ∧ h.phase < i.header.period ∧
    h.jitter ≤ i.header.jitter.getD h.jitter ∧
    (h.links = [] → cost h i ≤ i.header.fresh) ∧
    (i.header.activation ≠ .periodic →
     h.phase = 0 ∧ h.skew = 0 ∧ h.links = [] ∧ h.jitter + cost h i ≤ i.header.fresh)) &&
  h.links.all (endpoints h i) &&
  i.delays.all (timerOK i.header.period h.jitter (cost h i))

def Admitted (h : Host) (i : Image) : Prop :=
  (∀ prices : List Nat, prices.length ≤ i.code.length → (∀ a ∈ prices, a ≤ h.step) →
    h.jitter+h.fixed+prices.sum+h.commit ≤ i.header.deadline) ∧
  1280 ≤ h.memory ∧ h.phase < i.header.period ∧ h.jitter ≤ i.header.jitter.getD h.jitter ∧
  (h.links = [] → cost h i ≤ i.header.fresh) ∧
  (∀ l ∈ h.links, Clockwing.Observes (link l) i.header.period h.jitter
    (cost h i) i.header.fresh h.phase h.skew) ∧
  (∀ d ∈ i.delays, Responsive i.header.period h.jitter (cost h i) d) ∧
  (i.header.activation ≠ .periodic →
   h.phase = 0 ∧ h.skew = 0 ∧ h.links = [] ∧ h.jitter + cost h i ≤ i.header.fresh)

theorem admission (h : Host) (i : Image) (ok : passes h i = true) : Admitted h i := by
  simp only [passes,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨deadline,mem,phase,jitter,localAge,events⟩,links⟩,timers⟩ := ok
  refine ⟨?_,mem,phase,jitter,localAge,?_,?_,events⟩
  · intro xs n price
    exact Clockwing.response xs _ _ _ _ _ _ n price deadline
  · intro l hl
    have d := of_decide_eq_true (links l hl)
    have order : (link l).early ≤ (link l).late := Int.ofNat_le.mpr d.1
    exact (Clockwing.exact (link l) _ _ _ _ _ _ order (by omega) (by omega) (by omega)).mpr d.2
  · intro d hd
    exact timer_ok _ _ _ d (timers d hd)

#print axioms admission
end Host
end ClockwingFront
