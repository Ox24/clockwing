/- The independent reader checks each intermediate of a static expression
   before discarding it. Prove a characterization of the actual evaluator.
   Arithmetic is mathematical here. Only the guard models machine bounds. -/
import FunctionData
set_option autoImplicit false
namespace ClockwingFront.Functions.Static

def math : Expr → Int
  | .numeral n => n
  | .binary op x y =>
    match op with
    | .add => math x + math y
    | .sub => math x - math y
    | .mul => math x * math y
    | .div => (math x).tdiv (math y)
    | .rem => (math x).tmod (math y)

def fits (v : Int) : Prop := -2147483648 ≤ v ∧ v ≤ 2147483647

/-- All subexpressions fit, with the two division-like operators taking
    nonzero divisors. Signed MIN % -1 has a valid remainder of zero. -/
def Legal : Expr → Prop
  | .numeral n => fits n
  | .binary op x y =>
    Legal x ∧ Legal y ∧
    ((op = .div ∨ op = .rem) → math y ≠ 0) ∧
    fits (math (.binary op x y))

private theorem checked_iff (n v : Int) : checked n = some v ↔ fits n ∧ n = v := by
  by_cases h : fits n
  · simp [checked, guard, fits, h.1, h.2]
  · have hh : ¬ (-2147483648 ≤ n ∧ n ≤ 2147483647) := h
    simp [checked, guard, h, hh]; intro h'; cases h'

private theorem defined (op : Op) (b : Int) :
    allowed op b = true ↔ ((op = .div ∨ op = .rem) → b ≠ 0) := by
  cases op <;> simp [allowed]

private theorem act (op : Op) (x y : Expr) :
    operation op (math x) (math y) = math (.binary op x y) := by
  cases op <;> rfl

theorem exact_value (e : Expr) (v : Int) :
    evaluate e = some v ↔ Legal e ∧ math e = v := by
  induction e generalizing v with
  | numeral n => exact checked_iff n v
  | binary op a b ih jh =>
    cases x : evaluate a with
    | none =>
      have bad : ¬Legal a := fun h => by
        have := (ih _).mpr ⟨h,rfl⟩
        simp [x] at this
      simp [evaluate,x,Legal,bad]
    | some i =>
      obtain ⟨good,rfl⟩ := (ih i).mp x
      cases y : evaluate b with
      | none =>
        have bad : ¬Legal b := fun h => by
          have := (jh _).mpr ⟨h,rfl⟩
          simp [y] at this
        simp [evaluate,x,y,Legal,bad]
      | some j =>
        obtain ⟨safe,rfl⟩ := (jh j).mp y
        by_cases nz : allowed op (math b) = true
        · simp [evaluate,x,y,Legal,good,safe,nz,(defined _ _).mp nz,guard,
            checked_iff,act,and_assoc]
          exact fun _ _ => (defined _ _).mp nz
        · have invalid := mt (defined op (math b)).mpr nz
          simp [evaluate,x,y,Legal,invalid,nz,guard]
          intro h; cases h

theorem reader {m : Table} {input : Seq} {v : Int} (ok : integer m input = some v) :
    ∃ e, terms m 33 false input = some (e,[]) ∧ Legal e ∧ math e = v := by
  unfold integer at ok
  cases r : terms m 33 false input with
  | none => simp [r] at ok
  | some p =>
    obtain ⟨e,tail⟩ := p
    cases tail with
    | cons h t => simp [r] at ok
    | nil =>
      simp only [r,Option.bind_some] at ok
      exact ⟨e,rfl, (exact_value e v).mp ok⟩

/-- Counts have exactly one exception to signed evaluation. A lone
    unsigned token can represent the complete u32 duration range. -/
theorem counted {m : Table} {input rest : Seq} {n : Nat}
    (ok : count m input = some (n,rest)) :
    (input = .tok (.num n) :: rest ∧ n ≤ 4294967295) ∨
    ∃ e, terms m 33 false input = some (e,rest) ∧ Legal e ∧ math e = n := by
  unfold count at ok
  cases h : digits input with
  | some p =>
    left
    simp [h] at ok
    subst p
    unfold digits at h
    split at h
    · dsimp only at h
      split at h <;> try contradiction
      rename_i good
      cases h
      exact ⟨rfl,of_decide_eq_true (Bool.and_eq_true_iff.mp good).2⟩
    · contradiction
  | none =>
    right
    simp [h] at ok
    cases t : terms m 33 false input with
    | none => simp [t] at ok
    | some p =>
      obtain ⟨e,tail⟩ := p
      cases q : evaluate e with
      | none => simp [t,q] at ok
      | some v =>
        by_cases nonneg : 0 ≤ v
        · simp [t,q,guard,nonneg] at ok
          obtain ⟨rfl,rfl⟩ := ok
          have ev := (exact_value e v).mp q
          exact ⟨e,rfl,ev.1,by rw [ev.2]; omega⟩
        · simp [t,q,guard,nonneg] at ok
          cases ok

#print axioms counted
#print axioms exact_value
#print axioms reader

end ClockwingFront.Functions.Static
