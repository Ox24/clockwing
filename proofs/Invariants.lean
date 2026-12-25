/- Invariant checks come in pairs. A valid pair computes the same
   predicate on an owner's old cells and on the corresponding staged
   writes. This file connects the predicate to concrete executions,
   initialization and the commit operation of Library.lean. -/
import Library
set_option autoImplicit false

namespace ClockwingState
open ClockwingIR ClockwingContract ClockwingLower.Logic
open ClockwingFront (Image)
open ClockwingFront.Functions

/-- Only expressions over cell values may witness an invariant.
    No source input, assertion, or arbitrary register is an atom. -/
inductive Form where
  | cell (k : Nat)
  | literal (v : Int)
  | inv (x : Form)
  | binary (op : Binary) (x y : Form)
  | select (c x y : Form)
deriving DecidableEq

def Form.eval (s : Values) : Form → Int
  | .cell k => s k
  | .literal v => v
  | .inv x => 1 - x.eval s
  | .binary op x y => calculate op (x.eval s) (y.eval s)
  | .select c x y => if c.eval s = 1 then x.eval s else y.eval s

abbrev Sym := Option Form

def symbol (entry : Bool) (r : Nat → Sym) : Instr → Sym
  | .old k _ _ _ => if entry then some (.cell k) else none
  | .next k _ _ _ => if entry then none else some (.cell k)
  | .literal v => some (.literal v)
  | .inv i => do return .inv (← r i)
  | .binary b i j => do return .binary b (← r i) (← r j)
  | .select c i j => do return .select (← r c) (← r i) (← r j)
  | _ => none

def checkedReg (entry : Bool) : Instr → Option Nat
  | .require i => if entry then some i else none
  | .ensure i => if entry then none else some i
  | _ => none

def expression (entry : Bool) (target pc : Nat) (rs : List Sym) : List Instr → Sym
  | [] => none
  | op :: os =>
    let r := fun i => rs.getD (pc-1-i) none
    if target = pc then (checkedReg entry op).bind r
    else expression entry target (pc+1) (symbol entry r op :: rs) os

/-- Read the real predicate operand immediately before the marked check,
    even for an arbitrary input that would fail some other condition. -/
def observation (entry : Bool) (target : Nat) (a old : Values)
    (pc : Nat) (rs : List Int) : List Instr → Option Int
  | [] => none
  | op :: os =>
    let r := readReg pc rs
    if target = pc then (checkedReg entry op).map r
    else observation entry target a old (pc+1) (value a old r op :: rs) os

private def Rel (s : Values) (fs : List Sym) (xs : List Int) :=
  ∀ k t, fs.getD k none = some t → t.eval s = xs.getD k 0

private theorem extended {s : Values} {fs : List Sym} {xs : List Int} {f : Sym} {x : Int}
    (tail : Rel s fs xs) (head : ∀ t, f = some t → t.eval s = x) :
    Rel s (f :: fs) (x :: xs) := by
  intro i
  cases i with
  | zero => simpa [List.getD] using head
  | succ k => simpa [List.getD] using tail k

private theorem correct_symbol (entry : Bool) (s a old r : Values) (f : Nat → Sym)
    (op : Instr) (regs : ∀ i t, f i = some t → t.eval s = r i)
    (reads : ∀ k l h v, op = .old k l h v → entry = true → s k = old k)
    (writes : ∀ k i l h, op = .next k i l h → entry = false → s k = r i) :
    ∀ t, symbol entry f op = some t → t.eval s = value a old r op := by
  intro t eq
  cases op <;> simp only [symbol, value] at eq ⊢
  case old k lo hi seed =>
    split at eq <;> cases eq
    exact reads k lo hi seed rfl (by assumption)
  case next k i lo hi =>
    cases entry <;> cases eq
    exact writes k i lo hi rfl rfl
  case literal => cases eq; rfl
  case inv i =>
    cases hi : f i <;> rw [hi] at eq <;> cases eq
    simp only [Form.eval, regs i _ hi]
  case binary b i j =>
    cases hi : f i <;> rw [hi] at eq
    · contradiction
    cases hj : f j <;> rw [hj] at eq <;> cases eq
    simp only [Form.eval, regs i _ hi, regs j _ hj]
  case select c i j =>
    cases hc : f c <;> rw [hc] at eq
    · contradiction
    cases hi : f i <;> rw [hi] at eq
    · contradiction
    cases hj : f j <;> rw [hj] at eq <;> cases eq
    simp only [Form.eval, regs c _ hc, regs i _ hi, regs j _ hj]
  all_goals contradiction

private theorem project_eq (entry : Bool) (target : Nat) (s a old vals : Values)
    (pc : Nat) (fs : List Sym) (xs : List Int) (code : List Instr)
    (regs : Rel s fs xs)
    (pre : entry = true → ∀ k lo hi v, Instr.old k lo hi v ∈ code → s k = old k)
    (post : entry = false → ∀ p ∈ collect true vals pc code, s p.1 = p.2)
    (run : ∀ i ≥ pc, vals i = actual a old pc xs code i)
    (t : Form) (matchAt : expression entry target pc fs code = some t) :
    observation entry target a old pc xs code = some (t.eval s) := by
  induction code generalizing pc fs xs with
  | nil => contradiction
  | cons op os ih =>
    let r := readReg pc xs
    let x := value a old r op
    let f := fun i => fs.getD (pc-1-i) none
    simp only [expression] at matchAt
    simp only [observation]
    by_cases atTarget : target = pc
    · rw [if_pos atTarget] at matchAt ⊢
      cases h : checkedReg entry op with
      | none => rw [h] at matchAt; contradiction
      | some i =>
        rw [h] at matchAt
        exact congrArg some (regs (pc-1-i) t matchAt).symm
    rw [if_neg atTarget] at matchAt ⊢
    have head : vals pc = x := by rw [run pc (Nat.le_refl pc)]; simp [actual,x,r]
    have written : ∀ k i l h, op = .next k i l h → entry = false → s k = r i := by
      intro k i l h same stage
      have hw := post stage (k, vals pc) (by simp [same,collect])
      exact hw.trans (head.trans (by simp [x,same,value]))
    have step := correct_symbol entry s a old r f op (fun i => regs (pc-1-i))
      (fun k l h v e b => pre b k l h v (by simp [e])) written
    refine ih (pc+1) _ _ (extended regs step) ?_ ?_ ?_ matchAt
    · exact fun b k lo hi v mem => pre b k lo hi v (List.mem_cons_of_mem _ mem)
    · intro b p mem
      apply post b
      cases op <;> simp [collect,mem]
    · intro i later
      rw [run i (by omega)]
      simp only [actual,if_neg (show i ≠ pc by omega),x,r]

private theorem observation_one (entry : Bool) (target : Nat) (a old : Values)
    (pc : Nat) (rs : List Int) (code : List Instr)
    (admitted : domain a old pc rs code) (proved : goals a old pc rs code)
    (v : Int) (seen : observation entry target a old pc rs code = some v) : v = 1 := by
  induction code generalizing pc rs with
  | nil => contradiction
  | cons op os ih =>
    rw [domain] at admitted
    rw [goals] at proved
    rw [observation] at seen
    split at seen
    · have h := admitted.1
      have g := proved.1
      cases op <;> cases entry <;> simp [checkedReg,asks,promises] at seen h g
      all_goals subst v; assumption
    · exact ih _ _ admitted.2 proved.2 seen

private theorem seed_eq {s old : Values} {code : List Instr}
    (first : seeded s code) (other : seeded old code) :
    ∀ k lo hi v, Instr.old k lo hi v ∈ code → s k = old k := by
  induction code with
  | nil => simp
  | cons op os ih =>
    intro k lo hi v mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact first.1.trans other.1.symm
    · refine ih ?_ ?_ k lo hi v tail
      · cases op <;> simp only [seeded] at first <;> first | exact first | exact first.2
      · cases op <;> simp only [seeded] at other <;> first | exact other | exact other.2

def keys : List Instr → List Nat
  | [] => []
  | .next k _ _ _ :: os => k :: keys os
  | _ :: os => keys os

private theorem assigned (vs : Values) (pc : Nat) (code : List Instr) :
    (collect true vs pc code).map Prod.fst = keys code := by
  induction code generalizing pc with
  | nil => rfl
  | cons op os ih =>
    cases op <;> simp [collect,keys,ih]

private theorem keeps {k : Nat} {xs : Assignments} (old : Values)
    (missing : k ∉ xs.map Prod.fst) : commit old xs k = old k := by
  induction xs generalizing old with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.mem_cons,not_or] at missing
    rw [commit,List.foldl_cons]
    exact (ih _ missing.2).trans (if_neg missing.1)

private theorem installed {xs : Assignments} (old : Values) (unique : (xs.map Prod.fst).Nodup) :
    ∀ p ∈ xs, commit old xs p.1 = p.2 := by
  induction xs generalizing old with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons] at unique
    intro p mem
    rw [commit,List.foldl_cons]
    rcases List.mem_cons.mp mem with eq | tail
    · subst p
      exact (keeps _ unique.1).trans (if_pos rfl)
    · exact ih _ unique.2 p tail

/-- Both sides of a pair have to exist and read the same form.
    Equality of two missing expressions cannot certify a pair. -/
def pair (code : List Instr) (p : Nat × Nat) : Bool :=
  match expression true p.1 0 [] code, expression false p.2 0 [] code with
  | some l, some r => decide (l = r)
  | _, _ => false

def matchesAll (i : Image) : Bool :=
  i.invariants.isEmpty ||
    (decide (keys i.code).Nodup && i.invariants.all (pair i.code))

private theorem extract {i : Image} (ok : matchesAll i = true)
    {p : Nat × Nat} (mem : p ∈ i.invariants) :
    (keys i.code).Nodup ∧ ∃ t,
      expression true p.1 0 [] i.code = some t ∧
      expression false p.2 0 [] i.code = some t := by
  simp only [matchesAll,Bool.or_eq_true,Bool.and_eq_true,List.isEmpty_iff,
    decide_eq_true_eq,List.all_eq_true] at ok
  rcases ok with empty | ⟨keysOk,every⟩
  · simp [empty] at mem
  refine ⟨keysOk,?_⟩
  have same := every p mem
  unfold pair at same
  split at same <;> try contradiction
  simp only [decide_eq_true_eq] at same
  subst_vars
  exact ⟨_,by assumption,by assumption⟩

private theorem on_entry {i : Image} {p : Nat × Nat} {t : Form} (a old s : Values)
    (same : ∀ k lo hi v, Instr.old k lo hi v ∈ i.code → s k = old k)
    (mark : expression true p.1 0 [] i.code = some t) :
    observation true p.1 a old 0 [] i.code = some (t.eval s) := by
  apply project_eq true p.1 s a old (actual a old 0 [] i.code) 0 [] [] i.code _ _ _ _ t mark
  · intro k; simp [List.getD]
  · exact fun _ => same
  · simp
  · intros; rfl

/-- The entry check actually reads true at this state, irrespective
    of what the caller supplies. This claim grants no input precondition. -/
def Holds (i : Image) (s : Values) : Prop :=
  ∀ p ∈ i.invariants, ∀ a, observation true p.1 a s 0 [] i.code = some 1

/-- Transfer a successful entry check on one argument to all inputs
    and all stores that agree on the cells this listing can read. -/
theorem transfer {i : Image} (ok : matchesAll i = true)
    (a old s : Values)
    (same : ∀ k lo hi v, Instr.old k lo hi v ∈ i.code → s k = old k)
    (test : ∀ p ∈ i.invariants, observation true p.1 a old 0 [] i.code = some 1) :
    Holds i s := by
  intro p mem b
  obtain ⟨_,t,h,_⟩ := extract ok mem
  have eq := on_entry (p:=p) (i:=i) a old s same h
  exact (on_entry (p:=p) (i:=i) b s s (by intros; rfl) h).trans (eq.symm.trans (test p mem))

/-- The state installed by a successful transaction may have a different
    representation. All writes still have to appear at their exact addresses. -/
theorem published {i : Image} (ok : matchesAll i = true)
    (a old s : Values) (pre : domain a old 0 [] i.code) (post : goals a old 0 [] i.code)
    (writes : ∀ q ∈ updates i.code a old, s q.1 = q.2) : Holds i s := by
  intro p mem b
  obtain ⟨_,t,before,afterCheck⟩ := extract ok mem
  have eq := project_eq false p.2 s a old (actual a old 0 [] i.code) 0 [] [] i.code
    (by intro k; simp [List.getD]) (by simp) (fun _ => writes) (by intros; rfl) t afterCheck
  have valid := observation_one false p.2 a old 0 [] i.code pre post _ eq
  exact (on_entry (p:=p) (i:=i) b s s (by intros; rfl) before).trans (congrArg some valid)

/-- Sound requires an admitted call starting at the declared seeds. Its
    existence rules out a vacuous proof even with user preconditions.
    No unobserved values of the store need to be fixed. -/
theorem initialization {i : Image} (proof : Sound i) (ok : matchesAll i = true)
    (s : Values) (seed : seeded s i.code) : Holds i s := by
  obtain ⟨a,old,seededOld,pre⟩ := proof.2.2.2
  have post := promise_of_safe a old i.code (proof.2.2.1 a old) pre
  intro p mem b
  obtain ⟨_,t,h,_⟩ := extract ok mem
  have equal := on_entry (p:=p) (i:=i) a old s (seed_eq seed seededOld) h
  have valid := observation_one true p.1 a old 0 [] i.code pre post _ equal
  rw [on_entry (p:=p) (i:=i) b s s (by intros; rfl) h,valid]

/-- Every admitted call re-establishes the predicates. A staged check
    by itself would be insufficient without the correspondence to
    exactly those locations which commit installs. -/
theorem preservation {i : Image} (proof : Sound i) (ok : matchesAll i = true)
    (a old : Values) (pre : domain a old 0 [] i.code) :
    Holds i (commit old (updates i.code a old)) := by
  have post := promise_of_safe a old i.code (proof.2.2.1 a old) pre
  by_cases none : i.invariants = []
  · intro p mem; simp [none] at mem
  obtain ⟨_,mem⟩ := List.exists_mem_of_ne_nil _ none
  apply published ok a old _ pre post
  apply installed
  rw [updates,assigned]
  exact (extract ok mem).1

/-- A finite history starts from the actual initial values. An admitted
    call commits all writes. A reset discards the staged updates and
    restores the seeds. No machine fault detection or progress assumed. -/
inductive Reachable (i : Image) : Values → Prop where
  | start {s} : seeded s i.code → Reachable i s
  | commitCall {s a} : Reachable i s → domain a s 0 [] i.code →
      Reachable i (commit s (updates i.code a s))
  | reset {s t} : Reachable i s → seeded t i.code → Reachable i t

theorem always {i : Image} (proof : Sound i) (ok : matchesAll i = true)
    {s : Values} (history : Reachable i s) : Holds i s := by
  cases history with
  | start seed => exact initialization proof ok _ seed
  | commitCall _ pre => exact preservation proof ok _ _ pre
  | reset _ seed => exact initialization proof ok _ seed

theorem after_calls {i : Image} {s last : Values} {xs : List Values} {ys : List Assignments}
    (initial : Reachable i s) (calls : Completed i.code s xs ys last) : Reachable i last := by
  induction calls with
  | done => exact initial
  | call pre _ _ ih => exact ih (.commitCall initial pre)

def Certified (source : List Nat) : Prop :=
  ∃ images, units source = some images ∧ images ≠ [] ∧
    ∀ i ∈ images, Sound i ∧ matchesAll i = true ∧
      ∀ s, Reachable i s → Holds i s

theorem certified {source : List Nat} {images : List Image}
    (expanded : units source = some images)
    (pairs : images.all matchesAll = true) (verified : Checked source) :
    Certified source := by
  obtain ⟨xs,parsed,nonempty,all⟩ := verified
  rw [expanded] at parsed
  cases parsed
  refine ⟨_,expanded,nonempty,?_⟩
  intro i mem
  have ok := List.all_eq_true.mp pairs i mem
  exact ⟨all i mem,ok,fun _ => always (all i mem) ok⟩

#print axioms initialization
#print axioms preservation
#print axioms always
#print axioms after_calls
#print axioms certified
end ClockwingState
