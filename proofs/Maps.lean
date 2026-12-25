/- Fixed-size transformations in the independent compiler. This relates
   successful map expansion to ordered single-body steps. It charges one
   expansion step per item in addition to the work of the body. The target
   cost is checked separately on the resulting instruction stream. -/
import Iterations

set_option autoImplicit false
namespace ClockwingFront.Functions.Transform

private theorem runBind {α β : Type} {x : Emit α} {f : α → Emit β} {g g' : Graph} {out : β} :
    (x >>= f).run g = some (out,g') ↔ ∃ v h, x.run g = some (v,h) ∧ (f v).run h = some (out,g') := by
  simp only [StateT.run_bind,Option.bind_eq_bind,Option.bind_eq_some,Prod.exists]

private theorem runNeed {α : Type} {x : Option α} {g h : Graph} {a : α} :
    (need x).run g = some (a,h) ↔ x = some a ∧ g = h := by
  cases x <;> simp [need,StateT.run_pure]
  exact fun e => nomatch e

private theorem runCheck {g h : Graph} {p : Prop} [Decidable p] {u : Unit} :
    (guard p : Emit Unit).run g = some (u,h) ↔ p ∧ g = h := by
  cases u
  by_cases a : p
  · simp [guard,a]
  · simp [guard,a]
    exact fun e => nomatch e

variable {env : Scope} {key : Nat} {body : Scope → Emit Data}

private theorem cost (g h : Graph) (u : Unit) :
    spend.run g = some (u,h) ↔ g.steps < 8192 ∧ {g with steps := g.steps+1} = h := by
  cases u
  by_cases a : g.steps < 8192
  · simp [spend,guard,a]
  · simp [spend,guard,a]
    exact fun e => nomatch e

private theorem scope (g h : Graph) (v : Data) (localEnv : Scope) :
    (Functions.insert env key v false none).run g = some (localEnv,h) ↔
      env.length < 256 ∧ lookup env key = none ∧
      env ++ [⟨key,v,false,none,none⟩] = localEnv ∧ g = h := by
  simp only [Functions.insert,runBind,runCheck,StateT.run_pure, Option.pure_def]
  simp [and_assoc]

private theorem one {mask : Atom} {v y : Data} {g h : Graph} :
    (mapItem env key body (v,mask)).run g = some (y,h) ↔
      mask = truth ∧ g.steps < 8192 ∧ env.length < 256 ∧ lookup env key = none ∧
      (body (env ++ [⟨key,v,false,none,none⟩])).run {g with steps := g.steps+1} = some (y,h) := by
  simp only [mapItem,runBind,runCheck,beq_iff_eq,cost,scope]
  simp [and_assoc]

/-- Relate the input and result lists in source order. The body sees
    the same outer bindings at every step. Only the instruction graph
    flows to the next position. Positions outside a range are inadmissible. -/
def Visits (env : Scope) (key : Nat) (body : Scope → Emit Data) :
    List (Data × Atom) → Graph → List Data → Graph → Prop
  | [], g, [], h => g = h
  | (x,test)::xs, g, y::ys, h =>
      test = truth ∧ g.steps < 8192 ∧ env.length < 256 ∧ lookup env key = none ∧
      ∃ k, (body (env ++ [⟨key,x,false,none,none⟩])).run {g with steps := g.steps+1} = some (y,k) ∧
        Visits env key body xs k ys h
  | _,_,_,_ => False

variable {xs : List (Data × Atom)} {ys : List Data} {g h : Graph}

theorem ordered :
    (xs.mapM (mapItem env key body)).run g = some (ys,h) ↔ Visits env key body xs g ys h := by
  induction xs generalizing g ys h with
  | nil => cases ys <;> simp [Visits]
  | cons item rest ih =>
    obtain ⟨x,test⟩ := item
    cases ys <;>
      simp only [List.mapM_cons,runBind,StateT.run_pure, Option.pure_def,one,ih,Visits]
    · simp
    · simp [and_assoc]
      intro _ _ _ _
      constructor
      · rintro ⟨_,k,eval,_,_,tail,rfl,rfl,rfl⟩
        exact ⟨k,eval,tail⟩
      · rintro ⟨k,eval,tail⟩
        exact ⟨_,k,eval,_,_,tail,rfl,rfl,rfl⟩

theorem finish {out : Data} :
    (mapSteps env key xs body).run g = some (out,h) ↔
      ∃ ys, Visits env key body xs g ys h ∧ array ys = some out := by
  simp only [mapSteps,runBind,runNeed,ordered]
  simp [and_assoc]

theorem shape (proof : Visits env key body xs g ys h) :
    ys.length = xs.length ∧ ∀ x ∈ xs, x.2 = truth := by
  induction xs generalizing g ys with
  | nil => cases ys <;> simp_all [Visits]
  | cons item rest ih =>
    obtain ⟨x,test⟩ := item
    cases ys with
    | nil => exact False.elim proof
    | cons hd tl =>
      obtain ⟨eq,_,_,_,_,_,tail⟩ := proof
      obtain ⟨len,active⟩ := ih tail
      simp [len,eq]
      exact fun a b => active (a,b)

private theorem accepted {out : Data} (ok : array ys = some out) :
    out = .array ys ∧ 0 < ys.length ∧ ys.length ≤ 128 ∧
    ∃ slots, atoms out = some slots ∧ 0 < slots.length ∧ slots.length ≤ 128 := by
  cases ys with
  | nil => contradiction
  | cons y ys =>
    simp only [array,bounded,Option.bind_eq_bind,Option.bind_eq_some,Option.pure_def,
      Option.some.injEq,guard, Bool.and_eq_true, decide_eq_true_eq] at ok
    simp at ok
    obtain ⟨⟨size,_⟩,slots,h,⟨nonempty,bound⟩,rfl⟩ := ok
    exact ⟨rfl,by simp,by simp [size],slots,h,List.length_pos_iff.mpr nonempty,bound⟩

theorem exact_result {out : Data} (ok : (mapSteps env key xs body).run g = some (out,h)) :
    (∃ ys, out = .array ys ∧ ys.length = xs.length ∧ Visits env key body xs g ys h) ∧
    (∀ x ∈ xs, x.2 = truth) ∧ 0 < xs.length ∧ xs.length ≤ 128 ∧
    ∃ slots, atoms out = some slots ∧ 0 < slots.length ∧ slots.length ≤ 128 := by
  obtain ⟨ys,visit,ok'⟩ := finish.mp ok
  obtain ⟨result,nonempty,bound,slots⟩ := accepted ok'
  obtain ⟨size,active⟩ := shape visit
  exact ⟨⟨ys,result,size,visit⟩,active,size ▸ nonempty,size ▸ bound,slots⟩

/-- Any independently specified element computation lifts to the result
    at every position, even when the elements have several registers. -/
theorem pointwise {α β : Type} (read : Data → α) (observe : Data → β) (f : α → β)
    (each : ∀ x y before after,
      (body (env ++ [⟨key,x,false,none,none⟩])).run before = some (y,after) →
      observe y = f (read x))
    (ok : Visits env key body xs g ys h) :
    ys.map observe = xs.map (fun p => f (read p.1)) := by
  induction xs generalizing g ys with
  | nil => cases ys <;> first | rfl | contradiction
  | cons item rest ih =>
    obtain ⟨x,test⟩ := item
    cases ys with
    | nil => exact False.elim ok
    | cons hd tl =>
      obtain ⟨_,_,_,_,_,run,tail⟩ := ok
      rw [List.map_cons,List.map_cons,each _ _ _ _ run,ih tail]

theorem from_array {run : Term → Emit Data} {source : Term} {values : List Data}
    (read : (run source).run g = some (.array values,h)) :
    (steps run source none).run g = some (values.map (fun x => (x,truth)),h) := by
  simp only [steps,StateT.run_bind,read,Option.bind_eq_bind,Option.bind_some]
  rfl

open Iteration
private theorem inside {a i : Int} {n : Nat} (ok : i ∈ indices a n) :
    a ≤ i ∧ i < a + n := by
  induction n generalizing a with
  | zero => contradiction
  | succ n ih =>
    rw [indices,List.mem_cons] at ok
    rcases ok with rfl | mem
    · omega
    · have h := ih mem
      omega

theorem fixed_positions (start stop : Int) :
    plan (lit start).ty (lit stop).ty =
      (range start stop).map (fun i => (⟨i,true,true⟩ : Iteration.Position)) := by
  unfold plan range
  change (indices start (stop-start).toNat).map _ = _
  apply List.map_congr_left
  intro i hi
  obtain ⟨lo,lt⟩ := inside hi
  have high : i < stop := by omega
  simp [position,lit,lo,high]

private theorem keep {α β : Type} (p : Option (α × β)) :
    p.bind (fun q => some (q.1,q.2)) = p := by cases p <;> rfl

/-- Signed literal endpoints visit each position in order with no guard. -/
theorem from_range {run : Term → Emit Data} {a b : Term} {k : Graph} {start stop : Int}
    (readA : (run a).run g = some (.one (lit start),k))
    (readB : (run b).run k = some (.one (lit stop),h))
    (nonempty : start < stop) (small : stop - start ≤ 128) :
    (steps run a (some b)).run g =
      some ((range start stop).map (fun i => (Data.one (lit i),truth)),h) := by
  simp only [steps,StateT.run_bind,readA,Option.bind_eq_bind,Option.some_bind,scalar,need,atom,
    StateT.run_pure, Option.pure_def,readB,fixed_positions]
  simp [guard,lit,show 0 < stop - start by omega,small,conjunction]
  rw [keep]
  generalize range start stop = is
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons,List.mapM_cons,if_true,pure_bind,StateT.run_bind,
      Option.bind_eq_bind,Option.some_bind,StateT.run_pure, Option.pure_def]
    rw [ih]
    rfl

theorem refusal (possibleSkip : ∃ item ∈ xs, item.2 ≠ truth) :
    (mapSteps env key xs body).run g = none := by
  obtain ⟨item,mem,ne⟩ := possibleSkip
  cases h : (mapSteps env key xs body).run g with
  | none => rfl
  | some p =>
    obtain ⟨out,next⟩ := p
    exact (ne ((exact_result h).2.1 item mem)).elim

#print axioms ordered
#print axioms finish
#print axioms exact_result
#print axioms pointwise
#print axioms from_array
#print axioms from_range
#print axioms refusal
end ClockwingFront.Functions.Transform
