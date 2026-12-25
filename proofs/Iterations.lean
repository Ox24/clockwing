/- The plan used by FunctionCode.steps enumerates the maximum interval
   before executing the body. Explain its relation to ordinary forward
   iteration independently of the size and position of either endpoint.
   This theorem is about iteration and masks. It does not interpret an
   arbitrary function body or certify the cost of a physical machine. -/
import FunctionCode

set_option autoImplicit false
namespace ClockwingFront.Functions.Iteration
open ClockwingIR

def range (start stop : Int) := indices start (stop-start).toNat

theorem length (a : Int) (n : Nat) : (indices a n).length = n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [indices,ih]

theorem charged (l h : Ty) : (plan l h).length = (h.hi-l.lo).toNat := by
  simp [plan,length]

private theorem empty {a b : Int} (h : b ≤ a) : range a b = [] := by
  have none : (b-a).toNat = 0 := by omega
  rw [range,none,indices]

private theorem takeOne {a b : Int} (h : a < b) :
    range a b = a :: range (a+1) b := by
  have step : (b-a).toNat = (b-(a+1)).toNat + 1 := by omega
  rw [range,step,indices,range]

/-- Selection keeps both order and multiplicity. There is no case
    requiring a nonempty interval or a nonnegative starting index. -/
theorem restrict (start stop lower : Int) (n : Nat) :
    (indices lower n).filter (fun i => decide (start ≤ i ∧ i < stop)) =
      range (max start lower) (min stop (lower+n)) := by
  induction n generalizing lower with
  | zero =>
    rw [empty (by omega)]
    rfl
  | succ n ih =>
    rw [indices,List.filter_cons,ih]
    have same : min stop (lower+1+n) = min stop (lower+(n+1 : Nat)) := by omega
    rw [same]
    by_cases active : start ≤ lower ∧ lower < stop
    · simp only [decide_eq_true_eq,if_pos active]
      have here : max start lower = lower := by omega
      have later : max start (lower+1) = lower+1 := by omega
      rw [here,later,takeOne (show lower < min stop (lower+(n+1 : Nat)) by omega)]
    · simp only [decide_eq_true_eq,if_neg active]
      by_cases before : lower < start
      · rw [show max start (lower+1) = max start lower by omega]
      · rw [empty (show min stop (lower+(n+1 : Nat)) ≤ max start (lower+1) by omega),
            empty (show min stop (lower+(n+1 : Nat)) ≤ max start lower by omega)]

def Position.selected (start stop : Int) (p : Position) : Bool :=
  (p.lowKnown || decide (start ≤ p.index)) && (p.highKnown || decide (p.index < stop))

/-- The arithmetic tests with known comparisons removed denote precisely
    the logical mask. Both comparison results are 0 or 1. -/
theorem masks (p : Position) (start stop : Int) :
    calculate .and (if p.lowKnown then 1 else calculate .le start p.index)
      (if p.highKnown then 1 else calculate .lt p.index stop) =
      if p.selected start stop then 1 else 0 := by
  rcases p with ⟨i,l,h⟩
  cases l <;> cases h <;> by_cases a : start ≤ i <;> by_cases b : i < stop <;>
    simp [calculate,Position.selected,a,b] <;> decide

theorem selection (l h : Ty) (start stop : Int)
    (lo : l.lo ≤ start ∧ start ≤ l.hi) (hi : h.lo ≤ stop ∧ stop ≤ h.hi) :
    ((plan l h).filter (Position.selected start stop)).map Position.index = range start stop := by
  have criterion : Position.selected start stop ∘ position l h =
      fun i => decide (start ≤ i ∧ i < stop) := by
    funext i
    apply Bool.eq_iff_iff.mpr
    simp [Position.selected,position]
    omega
  have projection : Position.index ∘ position l h = id := rfl
  rw [plan,List.filter_map,criterion,List.map_map,projection,List.map_id,restrict]
  by_cases valid : l.lo ≤ h.hi
  · rw [show max start l.lo = start by omega,
        show min stop (l.lo+(h.hi-l.lo).toNat) = stop by omega]
  · rw [empty (show min stop (l.lo+(h.hi-l.lo).toNat) ≤ max start l.lo by omega),
        empty (show stop ≤ start by omega)]

/-- Any state transformer may serve as the step. Skipping masked
    positions agrees with executing just the selected range. -/
theorem iteration {α : Type} (step : α → Int → α) (init : α)
    (l h : Ty) (start stop : Int)
    (lo : l.lo ≤ start ∧ start ≤ l.hi) (hi : h.lo ≤ stop ∧ stop ≤ h.hi) :
    (plan l h).foldl (fun x p => if p.selected start stop then step x p.index else x) init =
      (range start stop).foldl step init := by
  rw [← selection l h start stop lo hi, List.foldl_map,List.foldl_filter]

/-- Reductions may instead insert a right identity at every inactive
    position. No associativity, commutativity or nonempty input is needed. -/
theorem reduction {α β : Type} (op : α → β → α) (zero : β)
    (right : ∀ acc, op acc zero = acc) (term : Int → β) (init : α)
    (l h : Ty) (start stop : Int)
    (lo : l.lo ≤ start ∧ start ≤ l.hi) (hi : h.lo ≤ stop ∧ stop ≤ h.hi) :
    (plan l h).foldl
      (fun x p => op x (if p.selected start stop then term p.index else zero)) init =
      (range start stop).foldl (fun x i => op x (term i)) init := by
  rw [← iteration (fun x i => op x (term i)) init l h start stop lo hi]
  have equal : (fun x (p : Position) => op x (if p.selected start stop then term p.index else zero)) =
      fun x (p : Position) => if p.selected start stop then op x (term p.index) else x := by
    funext x p
    split <;> simp [right]
  rw [equal]

/-- Keep the first failure, including a failure of the seed expression. -/
def carry {α ε : Type} (update : α → Int → Except ε α) :
    Except ε α → Int → Except ε α
  | .error e, _ => .error e
  | .ok x, i => update x i

private theorem toMonad {α ε : Type} (update : α → Int → Except ε α)
    (xs : List Int) (seed : Except ε α) :
    xs.foldl (carry update) seed =
      (do let z ← seed; xs.foldlM update z) := by
  induction xs generalizing seed with
  | nil => cases seed <;> rfl
  | cons i xs ih =>
    rw [List.foldl_cons,ih]
    cases seed <;> rfl

/-- An ordered fold over the masked plan returns exactly the value or
    first error of the ordinary monadic left fold. The update may depend
    on the whole preceding value. Empty ranges keep the seed outcome. -/
theorem ordered {α ε : Type} (update : α → Int → Except ε α)
    (seed : Except ε α) (l h : Ty) (start stop : Int)
    (lo : l.lo ≤ start ∧ start ≤ l.hi) (hi : h.lo ≤ stop ∧ stop ≤ h.hi) :
    (plan l h).foldl
      (fun r p => if p.selected start stop then carry update r p.index else r) seed =
      (do let z ← seed; (range start stop).foldlM update z) := by
  rw [iteration (carry update) seed l h start stop lo hi, toMonad]

#print axioms ordered
#print axioms charged
#print axioms masks
#print axioms selection
#print axioms iteration
#print axioms reduction
end ClockwingFront.Functions.Iteration
