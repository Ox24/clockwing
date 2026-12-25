/- A sufficient admission check may fail on a feasible workload. This
   independent negative certificate exhibits a concrete legal release
   order that cannot be timely for every allowed dispatch duration. -/
import Clockwing.Mixed
set_option autoImplicit false
namespace ClockwingMixed.Miss
open ClockwingFifo

abbrev Request := Flow × Nat

def timestamp (xs : Bytes) : Option Nat := do
  let digits := if xs.head? == some 43 then xs.drop 1 else xs
  guard (!digits.isEmpty)
  digits.foldlM (fun (n : Nat) c => do
    guard (ClockwingFront.Lexer.digit c)
    let v := 10*n+(c-48)
    guard (v ≤ 18446744073709551615)
    return v) 0

/-- Input is oldest first. The proof uses the newest-first FIFO convention. -/
def read (fs : List Flow) (raw : Bytes) : Option (List Request) := do
  let rows ← ClockwingFront.Host.words false [] [] [] raw
  let jobs ← rows.mapM fun row => do
    let [time,idx] := row | none
    let f ← fs[← ClockwingFront.Host.decimal idx]?
    return (f, ← timestamp time)
  return jobs.reverse

/-- Set every dispatch to the declared worst case. Even a guest needing
    zero service must wait behind all preceding dispatches. -/
def earliest (setup : Nat) : List Request → List Job
  | [] => []
  | (f,t) :: rest =>
    let jobs := earliest setup rest
    ⟨f,t,max t (completed jobs) + setup⟩ :: jobs

def valid (fs : List Flow) : List Job → Bool
  | [] => true
  | j :: jobs =>
    fs.contains j.flow && jobs.all (fun x =>
      decide (x.release ≤ j.release) && (x.flow != j.flow || decide (x.release + j.flow.gap ≤ j.release))) &&
    valid fs jobs

theorem legal (setup : Nat) (fs : List Flow) (rs : List Request)
    (test : valid fs (earliest setup rs) = true) : Trace setup fs (earliest setup rs) := by
  induction rs with
  | nil => exact .nil
  | cons r rs ih =>
    obtain ⟨f,t⟩ := r
    rw [earliest] at test ⊢
    simp only [valid,Bool.and_eq_true,List.contains_iff_mem,List.all_eq_true] at test
    apply Trace.push (dispatch:=setup) (service:=0) (ih test.2) _ (Nat.le_refl _) (Nat.zero_le _)
    refine ⟨test.1.1,?_,?_⟩
    · exact fun j m => of_decide_eq_true (test.1.2 j m).1
    · intro j m h
      have := (test.1.2 j m).2
      simpa [h] using this

def fits (ps : Phases) (j : Job) : Bool :=
  match phase ps j.flow with
  | none => true
  | some p => decide (j.release = p + j.flow.gap*((j.release-p)/j.flow.gap))

theorem aligned (ps : Phases) (jobs : List Job) (test : jobs.all (fits ps) = true) :
    Aligned ps jobs := by
  intro j hj p hp
  have := List.all_eq_true.mp test j hj
  unfold fits at this
  rw [hp] at this
  exact ⟨_,of_decide_eq_true this⟩

/-- Never enumerate a horizon inferred from an external timestamp. A
    grid with more due releases than rows cannot be complete. -/
def covered (ps : Phases) (jobs : List Job) (t : Nat) (f : Flow) : Bool :=
  match phase ps f with
  | none => true
  | some p =>
    decide (t < p + f.gap*jobs.length) &&
    (List.range jobs.length).all (fun k =>
      decide (t < p + f.gap*k) ||
      jobs.any (fun j => j.flow == f && j.release == p + f.gap*k))

def through (jobs : List Job) : Nat := match jobs with
  | [] => 0
  | j :: _ => j.release

theorem complete (ps : Phases) (fs : List Flow) (jobs : List Job)
    (order : jobs.all (fun j => decide (j.release ≤ through jobs)) = true)
    (test : fs.all (covered ps jobs (through jobs)) = true) :
    CompleteThrough ps fs jobs (through jobs) := by
  refine ⟨fun j m => of_decide_eq_true (List.all_eq_true.mp order j m),?_⟩
  intro f m p hp k due
  have ok := List.all_eq_true.mp test f m
  unfold covered at ok
  rw [hp] at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  have idx : k < jobs.length := by
    by_cases tooMany : jobs.length ≤ k
    · have h := Nat.mul_le_mul_left f.gap tooMany
      omega
    · omega
  have found := ok.2 k (List.mem_range.mpr idx)
  simpa [Nat.not_lt.mpr due] using found

def Late (jobs : List Job) : Prop := ∃ j ∈ jobs, j.release + j.flow.due < j.finish

instance (jobs : List Job) : Decidable (Late jobs) := by
  unfold Late
  infer_instance

/-- Same release order and setup choice. Service can take any
    nonnegative duration, including a recovery or fault path. -/
inductive Execution (setup : Nat) : List Request → List Job → Prop
  | nil : Execution setup [] []
  | push {rs : List Request} {jobs : List Job} {f : Flow} {t service : Nat} :
      Execution setup rs jobs →
      Execution setup ((f,t) :: rs) (⟨f,t,max t (completed jobs) + setup + service⟩ :: jobs)

theorem monotone (setup : Nat) (rs : List Request) (jobs : List Job)
    (run : Execution setup rs jobs) :
    completed (earliest setup rs) ≤ completed jobs ∧ (Late (earliest setup rs) → Late jobs) := by
  induction run with
  | nil => simp [earliest,Late]
  | @push rs jobs f t service _ ih =>
    have slower : max t (completed (earliest setup rs)) + setup ≤
        max t (completed jobs) + setup + service := by omega
    refine ⟨slower,?_⟩
    rintro ⟨j,hj,bad⟩
    rw [earliest] at hj
    rcases List.mem_cons.mp hj with eq | old
    · subst j
      exact ⟨_,List.mem_cons_self,Nat.lt_of_lt_of_le bad slower⟩
    · obtain ⟨k,hk,late⟩ := ih.2 ⟨j,old,bad⟩
      exact ⟨k,List.mem_cons_of_mem _ hk,late⟩

def detects (ps : Phases) (setup : Nat) (fs : List Flow) (rs : List Request) : Bool :=
  let jobs := earliest setup rs
  valid fs jobs && jobs.all (fits ps) &&
    jobs.all (fun j => decide (j.release ≤ through jobs)) &&
    fs.all (covered ps jobs (through jobs)) && decide (Late jobs)

def Failure (ps : Phases) (setup : Nat) (fs : List Flow) (rs : List Request) : Prop :=
  let jobs := earliest setup rs
  Trace setup fs jobs ∧ Aligned ps jobs ∧ CompleteThrough ps fs jobs (through jobs) ∧
  Late jobs ∧ ∀ actual, Execution setup rs actual → Late actual

theorem sound (ps : Phases) (setup : Nat) (fs : List Flow) (rs : List Request)
    (test : detects ps setup fs rs = true) : Failure ps setup fs rs := by
  simp only [detects,Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨⟨⟨⟨h,grid⟩,order⟩,all⟩,late⟩ := test
  exact ⟨legal setup fs rs h,aligned _ _ grid,complete _ _ _ order all,late,
    fun actual run => (monotone _ _ actual run).2 late⟩

theorem impossible (ps : Phases) (setup : Nat) (fs : List Flow) (rs : List Request)
    (miss : Failure ps setup fs rs) : ¬ Admits ps setup fs := by
  intro ok
  have inv := bounded ps setup fs ok _ miss.1 miss.2.1
  obtain ⟨j,hj,bad⟩ := miss.2.2.2.1
  have member : ∀ (jobs : List Job), Trace setup fs jobs → ∀ x ∈ jobs, x.flow ∈ fs := by
    intro jobs hist
    induction hist with
    | nil => simp
    | push _ next _ _ ih =>
      intro x m
      rcases List.mem_cons.mp m with rfl | old
      · exact next.1
      · exact ih x old
  have due : total ps setup j.flow fs ≤ j.flow.due := (ok _ (member _ miss.1 j hj)).2.1
  have cap := inv.1 j hj
  omega

def detectsFile (setup : Nat) (handlers : List Handler) (trace : Bytes) : Bool :=
  let fs := handlers.map Handler.flow
  match read fs trace with
  | none => false
  | some rs => detects (offsets handlers) setup fs rs

/-- Only deployments with all locally verified jobs and both release
    classes qualify. No assumption of jointly meeting the jitter bounds
    is made. The dispatch model has to establish those bounds. -/
def Refuted (raw trace : Bytes) (handlers : List Handler) : Prop :=
  ∃ (setup : Nat) (cfg : ClockwingSystem.Config),
    load raw = some (setup,cfg) ∧ cfg.tasks = handlers.map Handler.names ∧
    handlers.length * 65536 ≤ cfg.memory ∧ Indexed handlers ∧
    (∀ e ∈ handlers, Ready cfg.target e) ∧
    let fs := handlers.map Handler.flow
    ∃ rs, read fs trace = some rs ∧ Failure (offsets handlers) setup fs rs ∧
      ¬ Admits (offsets handlers) setup fs

theorem refuted (raw trace : Bytes) (setup : Nat) (cfg : ClockwingSystem.Config)
    (handlers : List Handler)
    (manifest : load raw = some (setup,cfg)) (order : cfg.tasks = handlers.map Handler.names)
    (pages : handlers.length * 65536 ≤ cfg.memory)
    (all : ∀ e ∈ handlers, Ready cfg.target e)
    (layout : Indexed handlers) (test : detectsFile setup handlers trace = true) :
    Refuted raw trace handlers := by
  refine ⟨setup,cfg,manifest,order,pages,layout,all,?_⟩
  simp only [detectsFile] at test
  split at test
  · contradiction
  · rename_i rs h
    have miss := sound _ _ _ _ test
    exact ⟨rs,h,miss,impossible _ _ _ _ miss⟩

#print axioms monotone
#print axioms sound
#print axioms impossible
#print axioms refuted
end ClockwingMixed.Miss
