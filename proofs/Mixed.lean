/- Mixed periodic and sporadic releases on a single nonpreemptive FIFO.
   All times are natural nanoseconds on one clock. An exact release grid
   constrains arrival times. Queueing and dispatch consume the start budget. -/
import Fifo
import Lane
set_option autoImplicit false
namespace ClockwingMixed
open ClockwingFifo

abbrev Phases := List (Option Nat)

def phase (ps : Phases) (f : Flow) : Option Nat := (ps[f.index]?).join

/-- A safety proof also covers prefixes that omit releases. A concrete
    workload must additionally produce every mandatory periodic job. -/
def OnGrid (ps : Phases) (f : Flow) (t : Nat) : Prop :=
  ∀ p, phase ps f = some p → ∃ k, t = p + f.gap*k

def Aligned (ps : Phases) (jobs : List Job) : Prop :=
  ∀ j ∈ jobs, OnGrid ps j.flow j.release

def CompleteThrough (ps : Phases) (fs : List Flow) (jobs : List Job) (t : Nat) : Prop :=
  Arrived jobs t ∧ ∀ f ∈ fs, ∀ p, phase ps f = some p →
    ∀ k, p + f.gap*k ≤ t → ∃ j ∈ jobs, j.flow = f ∧ j.release = p + f.gap*k

/-- Least possible nonnegative separation from x to f. A tie costs
    zero separation even when one or both streams are periodic. -/
def lag (ps : Phases) (x f : Flow) : Nat :=
  match phase ps x, phase ps f with
  | some a, some b =>
    let g := x.gap.gcd f.gap
    if a%g ≤ b%g then b%g - a%g else g + b%g - a%g
  | _, _ => 0

theorem separation (ps : Phases) (x f : Flow) (s t : Nat)
    (old : OnGrid ps x s) (new : OnGrid ps f t) (order : s ≤ t) :
    s + lag ps x f ≤ t := by
  unfold lag
  split
  · rename_i a b ha hb
    obtain ⟨i,rfl⟩ := old a ha
    obtain ⟨j,rfl⟩ := new b hb
    let g := x.gap.gcd f.gap
    let u := a + x.gap*i
    let v := b + f.gap*j
    have ra : u % g = a % g :=
      ClockwingLane.residue ⟨x.gap,a,0⟩ _ i (Nat.gcd_dvd_left _ _)
    have rb : v % g = b % g :=
      ClockwingLane.residue ⟨f.gap,b,0⟩ _ j (Nat.gcd_dvd_right _ _)
    have ua := Nat.div_add_mod u g
    have vb := Nat.div_add_mod v g
    change u + (if a%g ≤ b%g then b%g - a%g else g + b%g - a%g) ≤ v
    change u ≤ v at order
    have h : u/g ≤ v/g := by
      by_cases good : 0 < g
      · exact (Nat.le_div_iff_mul_le good).mpr (Nat.le_trans (Nat.div_mul_le_self u g) order)
      · simp [Nat.eq_zero_of_le_zero (Nat.not_lt.mp good)]
    split
    · have := Nat.mul_le_mul_left g h
      omega
    · have step := Nat.mul_le_mul_left g (show u/g + 1 ≤ v/g by
        by_cases eq : u/g = v/g
        · rw [eq] at ua
          omega
        · omega)
      rw [Nat.mul_succ] at step
      omega
  · simpa using order

/-- At f's release, an earlier job x can contribute at most one
    setup and service, and also at most what remains of its start
    and service window. Charge the arriving job itself in full. -/
def charge (ps : Phases) (setup : Nat) (f x : Flow) : Nat :=
  if x = f then setup + f.service
  else min (setup + x.service) (x.jitter + x.service - lag ps x f)

def total (ps : Phases) (setup : Nat) (f : Flow) : List Flow → Nat
  | [] => 0
  | x :: xs => charge ps setup f x + total ps setup f xs

def Admits (ps : Phases) (setup : Nat) (fs : List Flow) : Prop :=
  ∀ f ∈ fs,
    let r := total ps setup f fs
    r ≤ f.gap ∧ r ≤ f.due ∧ r ≤ f.jitter + f.service

instance (ps : Phases) (setup : Nat) (fs : List Flow) : Decidable (Admits ps setup fs) := by
  unfold Admits
  infer_instance

private theorem reorder (ps : Phases) (setup : Nat) (f : Flow) (xs ys : List Flow)
    (perm : xs.Perm ys) : total ps setup f xs = total ps setup f ys := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp only [total,ih]
  | swap => simp only [total]; omega
  | trans _ _ a b => exact a.trans b

private theorem subset (ps : Phases) (setup : Nat) (f : Flow) (xs ys : List Flow)
    (distinct : xs.Nodup) (part : ∀ x ∈ xs, x ∈ ys) :
    total ps setup f xs ≤ total ps setup f ys ∧ xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp [total]
  | cons x xs ih =>
    obtain ⟨absent,unique⟩ := List.nodup_cons.mp distinct
    have mem := part x (by simp)
    have perm := List.perm_cons_erase mem
    have sub : ∀ y ∈ xs, y ∈ ys.erase x := by
      intro y h
      have neq : y ≠ x := by rintro rfl; contradiction
      exact (List.mem_erase_of_ne neq).mpr (part _ (by simp [h]))
    obtain ⟨cost,size⟩ := ih _ unique sub
    rw [reorder ps setup f _ _ perm,perm.length_eq]
    simp only [total,List.length_cons]
    omega

def Invariant (ps : Phases) (setup : Nat) (fs : List Flow) (jobs : List Job) : Prop :=
  (∀ j ∈ jobs, j.finish ≤ j.release + total ps setup j.flow fs) ∧
  ∀ t, Arrived jobs t → (live jobs t).Nodup

/-- Only the prefix is assumed to have met its proven bounds. Taking
    the smaller charge is sound even when the previous job was queued
    behind others. Its finish is bounded by both expressions separately. -/
theorem backlog (ps : Phases) (setup : Nat) (fs : List Flow) (ok : Admits ps setup fs)
    (jobs : List Job) (h : Trace setup fs jobs) (grid : Aligned ps jobs)
    (inv : ∀ j ∈ jobs, j.finish ≤ j.release + total ps setup j.flow fs)
    (f : Flow) (t : Nat) (new : OnGrid ps f t) (past : Arrived jobs t) :
    completed jobs ≤ t + total ps setup f (live jobs t) := by
  induction h with
  | nil => simp [completed]
  | @push jobs x s d c hist legal paid elapsed ih =>
    have prev := ih (fun j m => grid j (List.mem_cons_of_mem _ m))
      (fun j m => inv j (List.mem_cons_of_mem _ m)) (fun j m => past j (List.mem_cons_of_mem _ m))
    have order : s ≤ t := past _ List.mem_cons_self
    have sep := separation ps x f s t (grid _ List.mem_cons_self) new order
    have window : total ps setup x fs ≤ x.jitter + x.service := (ok x legal.1).2.2
    have cap : max s (completed jobs) + d + c ≤ s + total ps setup x fs :=
      inv _ List.mem_cons_self
    rw [completed,live]
    simp only
    split
    · rw [total]
      unfold charge
      split
      · rename_i eq
        subst x
        omega
      · omega
    · omega

private theorem distinct (ps : Phases) (setup : Nat) (fs : List Flow) (ok : Admits ps setup fs)
    (jobs : List Job) (h : Trace setup fs jobs) (inv : Invariant ps setup fs jobs)
    (f : Flow) (t u : Nat) (legal : Next fs jobs f t) (later : t ≤ u) :
    (f :: live jobs u).Nodup := by
  refine List.nodup_cons.mpr ⟨?_,inv.2 u (fun j m => Nat.le_trans (legal.2.1 j m) later)⟩
  intro mem
  obtain ⟨_,j,hj,eq,still⟩ := member _ _ _ h u f mem
  have bounded := inv.1 j hj
  rw [eq] at bounded
  have gap := legal.2.2 j hj eq
  have period : total ps setup f fs ≤ f.gap := (ok f legal.1).1
  omega

def Room (ps : Phases) (setup : Nat) (fs : List Flow) (jobs : List Job)
    (f : Flow) (t dispatch : Nat) : Prop :=
  let wake := waitFor jobs t dispatch
  (f :: live jobs t).Nodup ∧ (live jobs t).length + 1 ≤ fs.length ∧
  wake ≤ f.jitter ∧ wake + f.service ≤ total ps setup f fs ∧ total ps setup f fs ≤ f.due

private theorem room (ps : Phases) (setup : Nat) (fs : List Flow) (ok : Admits ps setup fs)
    (jobs : List Job) (h : Trace setup fs jobs) (grid : Aligned ps jobs)
    (inv : Invariant ps setup fs jobs) (f : Flow) (t dispatch : Nat)
    (legal : Next fs jobs f t) (new : OnGrid ps f t) (paid : dispatch ≤ setup) :
    Room ps setup fs jobs f t dispatch := by
  have unique := distinct _ _ _ ok jobs h inv f t t legal (Nat.le_refl _)
  have incl : ∀ x ∈ f :: live jobs t, x ∈ fs := by
    intro x hx
    rcases List.mem_cons.mp hx with eq | mem
    · exact eq.symm ▸ legal.1
    · exact (member _ _ _ h _ _ mem).1
  obtain ⟨cost,size⟩ := subset ps setup f _ _ unique incl
  have remain := backlog _ _ _ ok jobs h grid inv.1 f t new legal.2.1
  have budget : total ps setup f fs ≤ f.jitter + f.service := (ok f legal.1).2.2
  rw [total,show charge ps setup f f = setup + f.service by simp [charge]] at cost
  simp only [Room,waitFor]
  exact ⟨unique,size,by omega,by omega,(ok f legal.1).2.1⟩

theorem bounded (ps : Phases) (setup : Nat) (fs : List Flow) (ok : Admits ps setup fs)
    (jobs : List Job) (h : Trace setup fs jobs) (grid : Aligned ps jobs) :
    Invariant ps setup fs jobs := by
  induction h with
  | nil => simp [Invariant,live]
  | @push jobs f t dispatch service hist next paid elapsed ih =>
    have rest : Aligned ps jobs := fun j m => grid j (List.mem_cons_of_mem _ m)
    have inv := ih rest
    constructor
    · intro j hj
      rcases List.mem_cons.mp hj with eq | old
      · have cap := (room ps setup fs ok jobs hist rest inv f t dispatch next
          (grid _ List.mem_cons_self) paid).2.2.2.1
        subst j
        simp only [waitFor] at cap
        change max t (completed jobs) + dispatch + service ≤ t + total ps setup f fs
        omega
      · exact inv.1 j old
    · intro u past
      have later : t ≤ u := past _ List.mem_cons_self
      have all := distinct ps setup fs ok jobs hist inv f t u next later
      rw [live]
      split
      · exact all
      · exact (List.nodup_cons.mp all).2

theorem admission (ps : Phases) (setup : Nat) (fs : List Flow) (ok : Admits ps setup fs)
    (jobs : List Job) (h : Trace setup fs jobs) (grid : Aligned ps jobs)
    (f : Flow) (t dispatch : Nat) (legal : Next fs jobs f t)
    (new : OnGrid ps f t) (paid : dispatch ≤ setup) :
    Room ps setup fs jobs f t dispatch :=
  room _ _ _ ok jobs h grid (bounded _ _ _ ok jobs h grid) _ _ _ legal new paid

/-- In a complete prefix, every periodic release through its horizon
    has a concrete handoff by its deadline. -/
theorem periodic (ps : Phases) (setup : Nat) (fs : List Flow) (ok : Admits ps setup fs)
    (jobs : List Job) (h : Trace setup fs jobs) (grid : Aligned ps jobs)
    (horizon : Nat) (full : CompleteThrough ps fs jobs horizon)
    (f : Flow) (mem : f ∈ fs) (p : Nat) (fixed : phase ps f = some p)
    (k : Nat) (due : p + f.gap*k ≤ horizon) :
    ∃ j ∈ jobs, j.flow = f ∧ j.release = p + f.gap*k ∧ j.finish ≤ p + f.gap*k + f.due := by
  obtain ⟨j,hj,eq,t⟩ := full.2 f mem p fixed k due
  have met := (bounded _ _ _ ok jobs h grid).1 j hj
  rw [eq,t] at met
  exact ⟨j,hj,eq,t,Nat.le_trans met (Nat.add_le_add_left (ok f mem).2.1 _)⟩

#print axioms separation
#print axioms bounded
#print axioms admission
#print axioms periodic

end ClockwingMixed
