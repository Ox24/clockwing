/- A clocked route may summarize a delay by its finite window of signal
   observations. Check every summary against the controller listing.
   Old cells are one scan back. The input symbol is 16. -/
namespace ClockwingWeighted
open ClockwingIR ClockwingBlocks ClockwingTimer

structure Summary where
  start : Nat
  signal : Nat
  cell : Nat
  duration : Nat
  cap : Nat

def matchesDelay (p j : Nat) (code : List Instr) (s : Summary) :=
  decide (code.head? = some (.clock j) ∧ s.signal < s.start ∧ 0 < s.cap ∧
    s.duration+j ≤ s.cap*p ∧
    (code.drop s.start).take 20 =
      delayTemplate s.start s.signal s.cell p j s.duration s.cap)

/-- The reason a matched block may forget observations older than its cap. -/
theorem forgets (p j : Nat) (code : List Instr) (s : Summary)
    (check : matchesDelay p j code s = true) (m n : Memory) (es : List Event) (e : Event)
    (left : m.first ≤ j) (right : n.first ≤ j)
    (ok : ∀ a ∈ es, admissible j a) (len : s.cap ≤ es.length) :
    view p s.duration (es.foldl ClockwingTimer.next m) e =
    view p s.duration (es.foldl ClockwingTimer.next n) e := by
  simp only [matchesDelay, decide_eq_true_eq] at check
  exact forget p _ j _ check.2.2.1 check.2.2.2.1 m n es e left right ok len

abbrev Sources := List (Nat × Nat)
abbrev Writers := List (Nat × Sources)
abbrev Bounds := List (Option Nat)

structure Graph where
  registers : List Sources := []
  writers : Writers := []
  outputs : Sources := []

def step (ss : List Summary) (g : Graph) (op : Instr) : Graph :=
  let read := fun k => g.registers.getD k []
  let deps : Sources :=
    match ss.find? (fun s => s.start+13 == g.registers.length) with
    | some s => (read s.signal).map (fun v => (v.1, v.2+s.cap))
    | none => match op with
      | .input _ _ _ _ => [(16,0)]
      | .old a _ _ _ => [(a,0)]
      | .inv x => read x
      | .binary _ x y => (read x ++ read y).eraseDups
      | .select c x y => (read c ++ read x ++ read y).eraseDups
      | .next _ x _ _ | .write _ x _ _ _ _ => read x
      | _ => []
  { registers := g.registers ++ [deps]
    writers := match op with
      | .next k _ _ _ => (k,deps) :: g.writers
      | _ => g.writers
    outputs := match op with
      | .write _ _ _ _ _ _ => (deps ++ g.outputs).eraseDups
      | _ => g.outputs }

def graph (ss : List Summary) (code : List Instr) := code.foldl (step ss) {}

/-- A dependency follows a current input, or an old cell to a writer.
    Any offset up to a matched timer's window is conservatively possible. -/
inductive Uses (ws : Writers) : Sources → Nat → Prop
  | input {xs lag t} : (16, lag) ∈ xs → t ≤ lag → Uses ws xs t
  | old {xs k lag n ys t} : (k,lag) ∈ xs → k ≠ 16 → (k,ys) ∈ ws →
      n ≤ lag → Uses ws ys t → Uses ws xs (n+1+t)

def fitsAll (pot : Bounds) (xs : Sources) (bound : Nat) : Bool :=
  xs.all fun e =>
    if e.1 = 16 then decide (e.2 ≤ bound) else
    match pot.getD e.1 none with
    | none => false
    | some b => decide (e.2+1+b ≤ bound)

def valid (pot : Bounds) (ws : Writers) : Bool :=
  ws.all fun w => match pot.getD w.1 none with
    | none => true
    | some b => fitsAll pot w.2 b

theorem covers (pot : Bounds) (ws : Writers) (xs : Sources) (bound t : Nat)
    (writers : valid pot ws = true) (covered : fitsAll pot xs bound = true)
    (use : Uses ws xs t) : t ≤ bound := by
  induction use generalizing bound with
  | input here small =>
    have h := List.all_eq_true.mp covered _ here
    simp at h
    omega
  | @old xs k lag n ys t here old writer step dep ih =>
    have h := List.all_eq_true.mp covered _ here
    have r := List.all_eq_true.mp writers _ writer
    cases b : pot.getD k none with
    | none => simp only [old, if_false,b, Bool.false_eq_true] at h
    | some a =>
      simp only [old, if_false,b,decide_eq_true_eq] at h
      simp only [b] at r
      have prior := ih a r
      omega

def certified (p j : Nat) (code : List Instr) (ss : List Summary) (pot : Bounds) (d : Nat) :=
  let g := graph ss code
  ss.all (matchesDelay p j code) && valid pot g.writers && fitsAll pot g.outputs d

theorem sound (p j : Nat) (code : List Instr) (ss : List Summary)
    (pot : Bounds) (d : Nat) (ok : certified p j code ss pot d = true)
    (t : Nat) (dep : Uses (graph ss code).writers (graph ss code).outputs t) :
    t ≤ d := by
  simp only [certified, Bool.and_eq_true] at ok
  exact covers pot _ _ d t ok.1.2 ok.2 dep

#print axioms forgets
#print axioms sound
end ClockwingWeighted
