/- Syntactic value dependencies of a valid CWV1 instruction list.
   Values in [0,15] denote old cells. The number 16 denotes the current input.
   The scope is completed, successful transitions. Faults are separate. -/
import Std

set_option autoImplicit false
namespace ClockwingHistory

abbrev Sources := List Nat
abbrev Writers := List (Nat × Sources)

structure Graph where
  registers : List Sources := []
  writers : Writers := []
  outputs : Sources := []

def step (g : Graph) (word : Nat) : Graph :=
  let tag := word % 256
  let a := word / 256 % 256
  let b := word / 65536 % 256
  let c := word / 16777216 % 256
  let read := fun k => g.registers.getD k []
  let deps : Sources := match tag with
    | 1 | 2 => [16]
    | 3 => [a]
    | 4 | 10 | 11 | 12 | 13 => []
    | 5 => read a
    | 6 => (read a ++ read b ++ read c).eraseDups
    | 7 | 8 | 9 => read b
    | _ => (read a ++ read b).eraseDups
  { registers := g.registers ++ [deps]
    writers := if tag == 7 then (a, deps) :: g.writers else g.writers
    outputs := if tag == 8 || tag == 9 then (deps ++ g.outputs).eraseDups else g.outputs }

def decode (g : Graph) : List Nat → Graph
  | word :: _ :: _ :: _ :: rest => decode (step g word) rest
  | _ => g

def graph (words : List Nat) := decode {} (words.drop 7)

def prior (ws : Writers) (active : Sources) :=
  (ws.flatMap fun p => if active.contains p.1 then p.2 else []).eraseDups

def Uses (ws : Writers) (active : Sources) : Nat → Prop
  | 0 => 16 ∈ active
  | t+1 => Uses ws (prior ws active) t

/-- Fail at the depth limit if a dependency remains. -/
def limited (ws : Writers) (active : Sources) (depth bound : Nat) : Nat → Bool
  | 0 => active.isEmpty
  | fuel+1 =>
      (!active.contains 16 || decide (depth ≤ bound)) &&
      limited ws (prior ws active) (depth+1) bound fuel

theorem prior_empty (ws : Writers) : prior ws [] = [] := by
  have clear : (ws.flatMap fun _ => ([] : List Nat)) = [] := by
    induction ws <;> simp [*]
  simp [prior, clear]
  rfl

theorem no_source (ws : Writers) (t : Nat) : ¬ Uses ws [] t := by
  induction t with
  | zero => simp [Uses]
  | succ t ih => simpa [Uses, prior_empty] using ih

theorem covers (ws : Writers) (active : Sources) (depth bound fuel t : Nat)
    (ok : limited ws active depth bound fuel = true)
    (dep : Uses ws active t) : depth + t ≤ bound := by
  induction fuel generalizing active depth t with
  | zero =>
    simp [limited] at ok
    subst active
    exact False.elim (no_source ws t dep)
  | succ fuel ih =>
    simp only [limited, Bool.and_eq_true] at ok
    cases t with
    | zero =>
      simp only [Uses] at dep
      simpa [dep] using ok.1
    | succ t =>
      have priorResult := ih _ _ _ ok.2 dep
      omega

def certified (words : List Nat) (bound : Nat) : Bool :=
  let g := graph words
  limited g.writers g.outputs 0 bound 17

theorem sound (words : List Nat) (bound : Nat) (ok : certified words bound = true)
    (t : Nat) (dep : Uses (graph words).writers (graph words).outputs t) :
    t ≤ bound := by
  simpa using covers _ _ 0 bound 17 t ok dep

end ClockwingHistory
