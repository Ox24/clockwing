/- Nonpreemptive, work-conserving FIFO over arbitrary sporadic releases.
   Service is a wall-clock bound after dispatch. Setup is charged on
   every invocation, even after an idle interval. All times are in ns. -/
import Std
set_option autoImplicit false
namespace ClockwingFifo

structure Flow where
  index : Nat
  gap : Nat
  due : Nat
  jitter : Nat
  service : Nat
deriving DecidableEq

def burst (setup : Nat) : List Flow → Nat
  | [] => 0
  | f :: rest => (setup + f.service) + burst setup rest

/-- Sufficient admission rule. The last job in a simultaneous release
    pays setup once for each arrival, including itself. -/
def Admits (setup : Nat) (flows : List Flow) : Prop :=
  ∀ f ∈ flows, burst setup flows ≤ f.gap ∧ burst setup flows ≤ f.due ∧
    burst setup flows ≤ f.jitter + f.service

instance (setup : Nat) (flows : List Flow) : Decidable (Admits setup flows) := by
  unfold Admits
  infer_instance

private theorem reorder (setup : Nat) (xs ys : List Flow) (perm : xs.Perm ys) :
    burst setup xs = burst setup ys := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp only [burst,ih]
  | swap => simp only [burst]; omega
  | trans _ _ a b => exact a.trans b

theorem subset (setup : Nat) (xs ys : List Flow) (distinct : xs.Nodup)
    (part : ∀ f ∈ xs, f ∈ ys) : burst setup xs ≤ burst setup ys ∧ xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp [burst]
  | cons x xs ih =>
    obtain ⟨absent,unique⟩ := List.nodup_cons.mp distinct
    have mem := part x (by simp)
    have perm := List.perm_cons_erase mem
    have sub : ∀ f ∈ xs, f ∈ ys.erase x := by
      intro f h
      have neq : f ≠ x := by rintro rfl; contradiction
      exact (List.mem_erase_of_ne neq).mpr (part _ (by simp [h]))
    obtain ⟨cost,size⟩ := ih _ unique sub
    rw [reorder setup _ _ perm,perm.length_eq]
    simp only [burst,List.length_cons]
    omega

structure Job where
  flow : Flow
  release : Nat
  finish : Nat

/-- Histories are newest first. Handoff at t frees a position before an
    arrival at t. Invoke live only at or after the last release. -/
def live : List Job → Nat → List Flow
  | [],_ => []
  | j :: jobs,t => if t < j.finish then j.flow :: live jobs t else live jobs t

def completed : List Job → Nat
  | [] => 0
  | j :: _ => j.finish

def Arrived (jobs : List Job) (t : Nat) : Prop := ∀ j ∈ jobs, j.release ≤ t

def Next (flows : List Flow) (jobs : List Job) (f : Flow) (t : Nat) : Prop :=
  f ∈ flows ∧ Arrived jobs t ∧ ∀ j ∈ jobs, j.flow = f → j.release + f.gap ≤ t

/-- The only execution assumptions are the FIFO start rule, setup and
    service envelopes. No deadline or queue capacity is assumed. -/
inductive Trace (setup : Nat) (flows : List Flow) : List Job → Prop
  | nil : Trace setup flows []
  | push {jobs : List Job} {f : Flow} {t dispatch service : Nat} :
      Trace setup flows jobs → Next flows jobs f t → dispatch ≤ setup → service ≤ f.service →
      Trace setup flows (⟨f,t,max t (completed jobs) + dispatch + service⟩ :: jobs)

theorem member (setup : Nat) (flows : List Flow) (jobs : List Job)
    (h : Trace setup flows jobs) (t : Nat) (f : Flow) (mem : f ∈ live jobs t) :
    f ∈ flows ∧ ∃ j ∈ jobs, j.flow = f ∧ t < j.finish := by
  induction h with
  | nil => simp [live] at mem
  | push _ next _ _ ih =>
    simp only [live] at mem
    split at mem
    · rename_i still
      rcases List.mem_cons.mp mem with eq | rest
      · subst f
        exact ⟨next.1,_,List.mem_cons_self,rfl,still⟩
      · obtain ⟨inFlows,j,hj,what,when⟩ := ih rest
        exact ⟨inFlows,j,List.mem_cons_of_mem _ hj,what,when⟩
    · obtain ⟨inFlows,j,hj,what,when⟩ := ih mem
      exact ⟨inFlows,j,List.mem_cons_of_mem _ hj,what,when⟩

/-- At time t, completed jobs cost nothing further. Charging each remaining
    job its full envelope always dominates the outstanding work. -/
theorem backlog (setup : Nat) (flows : List Flow) (jobs : List Job)
    (h : Trace setup flows jobs) (t : Nat) (past : Arrived jobs t) :
    completed jobs ≤ t + burst setup (live jobs t) := by
  induction h with
  | nil => simp [completed]
  | push _ _ a b ih =>
    have prev := ih (fun j hj => past j (List.mem_cons_of_mem _ hj))
    have head := past _ List.mem_cons_self
    rw [completed,live]
    simp only at head ⊢
    split
    · rw [burst]
      omega
    · omega

def Invariant (setup : Nat) (flows : List Flow) (jobs : List Job) : Prop :=
  (∀ j ∈ jobs, j.finish ≤ j.release + burst setup flows) ∧
  ∀ t, Arrived jobs t → (live jobs t).Nodup

theorem distinct (setup : Nat) (flows : List Flow) (jobs : List Job)
    (ok : Admits setup flows) (h : Trace setup flows jobs) (inv : Invariant setup flows jobs)
    (f : Flow) (t u : Nat) (legal : Next flows jobs f t) (later : t ≤ u) :
    (f :: live jobs u).Nodup := by
  refine List.nodup_cons.mpr ⟨?_,inv.2 u (fun j m => Nat.le_trans (legal.2.1 j m) later)⟩
  intro mem
  obtain ⟨_,j,hj,eq,still⟩ := member _ _ _ h u f mem
  have bounded := inv.1 j hj
  have gap := legal.2.2 j hj eq
  have period := (ok f legal.1).1
  omega

def waitFor (jobs : List Job) (t dispatch : Nat) := (max t (completed jobs) + dispatch) - t

def Room (setup : Nat) (flows : List Flow) (jobs : List Job) (f : Flow) (t dispatch : Nat) : Prop :=
  let wake := waitFor jobs t dispatch
  (f :: live jobs t).Nodup ∧ (live jobs t).length + 1 ≤ flows.length ∧
  wake ≤ f.jitter ∧ wake + f.service ≤ burst setup flows ∧ burst setup flows ≤ f.due

private theorem room (setup : Nat) (flows : List Flow) (jobs : List Job)
    (ok : Admits setup flows) (h : Trace setup flows jobs) (inv : Invariant setup flows jobs)
    (f : Flow) (t dispatch : Nat) (legal : Next flows jobs f t) (paid : dispatch ≤ setup) :
    Room setup flows jobs f t dispatch := by
  have unique := distinct _ _ _ ok h inv f t t legal (Nat.le_refl _)
  have incl : ∀ x ∈ f :: live jobs t, x ∈ flows := by
    intro x hx
    rcases List.mem_cons.mp hx with eq | mem
    · exact eq.symm ▸ legal.1
    · exact (member _ _ _ h _ _ mem).1
  obtain ⟨cost,size⟩ := subset setup _ _ unique incl
  have remain := backlog _ _ _ h t legal.2.1
  have budget := ok f legal.1
  simp only [burst] at cost
  simp only [Room,waitFor]
  exact ⟨unique,size,by omega,by omega,budget.2.1⟩

theorem bounded (setup : Nat) (flows : List Flow) (ok : Admits setup flows)
    (jobs : List Job) (h : Trace setup flows jobs) : Invariant setup flows jobs := by
  induction h with
  | nil => simp [Invariant,live]
  | @push jobs f t dispatch service hist next paid elapsed ih =>
    constructor
    · intro j hj
      rcases List.mem_cons.mp hj with eq | old
      · have cap := (room _ _ _ ok hist ih _ _ _ next paid).2.2.2.1
        subst j
        simp only [waitFor] at cap
        change max t (completed jobs) + dispatch + service ≤ t + burst setup flows
        omega
      · exact ih.1 j old
    · intro u past
      have later : t ≤ u := past _ List.mem_cons_self
      have all := distinct _ _ _ ok hist ih f t u next later
      rw [live]
      split
      · exact all
      · exact (List.nodup_cons.mp all).2

/-- Appending an arbitrary legal job cannot exhaust a queue of one place
    per flow (including the running job), violate jitter, or miss a deadline. -/
theorem admission (setup : Nat) (flows : List Flow) (ok : Admits setup flows)
    (jobs : List Job) (h : Trace setup flows jobs) (f : Flow) (t dispatch : Nat)
    (legal : Next flows jobs f t) (paid : dispatch ≤ setup) :
    Room setup flows jobs f t dispatch :=
  room _ _ _ ok h (bounded _ _ ok jobs h) _ _ _ legal paid

#print axioms bounded
#print axioms admission
end ClockwingFifo
