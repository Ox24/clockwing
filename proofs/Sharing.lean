/- Translation validation for opt-in value numbering. The check compares a
   fresh register per instruction with the register program given to the
   existing verifier. Both come from parsing the same source. -/
import Library
import Failures
set_option autoImplicit false
namespace ClockwingSharing
open ClockwingFront ClockwingFront.Functions ClockwingFront.Reuse ClockwingIR
open ClockwingLower.Logic ClockwingCase

/-- n and m count logical and retained slots. back is the reverse mapping
    for earlier logical registers. seen records the precise instruction
    assigned to each retained register. -/
def validate (n m : Nat) (back : List Nat) (seen : List (Nat × Instr)) :
    List Instr → List Nat → List Instr → Bool
  | [], ids, cs => ids.isEmpty && cs.isEmpty
  | _::_, [], _ => false
  | op::os, j::js, cs =>
    let t := rename (index n back) op
    earlier n op && earlier m t &&
      if j == m then
        match cs with
        | [] => false
        | c::tail => decide (c=t) && validate (n+1) (m+1) (j::back) ((j,t)::seen) os js tail
      else pureOp t && decide ((j,t) ∈ seen) && validate (n+1) m (j::back) seen os js cs

private def record (state : Bool) (x : Int) : Instr → Assignments
  | .write k .. => if state then [] else [(k,x)]
  | .next k .. => if state then [(k,x)] else []
  | _ => []

private def writes (state : Bool) (a s : Values) (n : Nat) (rs : List Int) :
    List Instr → Assignments
  | [] => []
  | op::os =>
    let v := value a s (readReg n rs) op
    record state v op ++ writes state a s (n+1) (v::rs) os

private theorem collected (state : Bool) (a s : Values) (n : Nat) (rs : List Int)
    (code : List Instr) (vals : Values)
    (eq : ∀ i ≥ n, vals i = ClockwingContract.actual a s n rs code i) :
    collect state vals n code = writes state a s n rs code := by
  induction code generalizing n rs with
  | nil => rfl
  | cons op os ih =>
    let v := value a s (readReg n rs) op
    have head : vals n = v := by simpa [ClockwingContract.actual] using eq n (by omega)
    have tail : ∀ i ≥ n+1, vals i = ClockwingContract.actual a s (n+1) (v::rs) os i := by
      intro i bound
      simpa [ClockwingContract.actual,show i ≠ n by omega] using eq i (by omega)
    have rest := ih (n+1) _ tail
    rw [writes, ← rest]
    cases op <;> cases state <;> simp [record, collect, head, v]

/-- At each step the old operand register and its chosen physical
    representative hold exactly the same mathematical integer. -/
def Related (n m : Nat) (back : List Nat) (xs ys : List Int) : Prop :=
  ∀ i < n, index n back i < m ∧
    readReg n xs i = readReg m ys (index n back i)

private theorem reg_head (n : Nat) (xs : List Int) (v : Int) :
    readReg (n+1) (v::xs) n = v := by simp [readReg,List.getD]

private theorem reg_old {i n : Nat} (lt : i < n) (xs : List Int) (v : Int) :
    readReg (n+1) (v::xs) i = readReg n xs i := by
  unfold readReg
  rw [show n+1-1-i = (n-1-i)+1 by omega]
  rfl

private theorem index_head (n : Nat) (back : List Nat) (j : Nat) :
    index (n+1) (j::back) n = j := by simp [index,List.getD]

private theorem index_old {i n : Nat} (lt : i < n) (back : List Nat) (j : Nat) :
    index (n+1) (j::back) i = index n back i := by
  unfold index
  rw [show n+1-1-i = (n-1-i)+1 by omega]
  rfl

private theorem keep_related {n m back xs ys} (rel : Related n m back xs ys) (v : Int) :
    Related (n+1) (m+1) (m::back) (v::xs) (v::ys) := by
  intro i lt
  by_cases e : i = n
  · subst i
    rw [index_head,reg_head,reg_head]
    exact ⟨by omega,rfl⟩
  have before : i < n := by omega
  obtain ⟨h,eq⟩ := rel i before
  rw [index_old before,reg_old before,reg_old h]
  exact ⟨by omega,eq⟩

private theorem reuse_related {n m back xs ys j v} (rel : Related n m back xs ys)
    (bound : j < m) (value_eq : readReg m ys j = v) :
    Related (n+1) m (j::back) (v::xs) ys := by
  intro i lt
  by_cases e : i = n
  · subst i
    rw [index_head,reg_head]
    exact ⟨bound,value_eq.symm⟩
  have before : i < n := by omega
  rw [index_old before,reg_old before]
  exact rel i before

private theorem rename_facts (a s r t : Values) (f : Nat → Nat) (op : Instr)
    (ok : ∀ i ∈ arguments op, r i = t (f i)) :
    value a s r op = value a s t (rename f op) ∧
    (asks a s r op ↔ asks a s t (rename f op)) ∧
    (∀ x, promises r x op ↔ promises t x (rename f op)) ∧
    (∀ b v, record b v op = record b v (rename f op)) := by
  cases op with
  | binary k i j => cases k <;> simp [arguments] at ok <;>
      simp [rename,value,asks,promises,record,ok.1,ok.2]
  | select c i j =>
    simp [arguments] at ok
    simp [rename,value,asks,promises,record,ok.1,ok.2.1,ok.2.2]
  | _ => simp [arguments] at ok <;> simp [rename,value,asks,promises,record,ok]
open ClockwingContract (seeded)
/-- Along a physical prefix, every previously issued operation still
    computes its recorded value. If there was no earlier violation, its
    obligations still hold, including a nonzero divisor. -/
private def Resident (a s : Values) (m : Nat) (ys : List Int) (good : Prop)
    (seen : List (Nat × Instr)) : Prop :=
  ∀ j op, (j,op) ∈ seen →
    j < m ∧ earlier j op = true ∧
      readReg m ys j = value a s (readReg m ys) op ∧
      (good → promises (readReg m ys) (readReg m ys j) op)

private theorem unchanged {a s : Values} {m : Nat} {ys : List Int} {t : Instr}
    (lt : earlier m t = true) (v : Int) :
    value a s (readReg (m+1) (v::ys)) t = value a s (readReg m ys) t ∧
    ∀ x, promises (readReg (m+1) (v::ys)) x t ↔ promises (readReg m ys) x t := by
  have h := rename_facts a s (readReg (m+1) (v::ys)) (readReg m ys) id t
    (fun i inside => reg_old (of_decide_eq_true (List.all_eq_true.mp lt _ inside)) _ _)
  have e : rename id t = t := by cases t <;> rfl
  rw [e] at h
  exact ⟨h.1,h.2.2.1⟩

private theorem extend {a s m ys good seen} (ok : Resident a s m ys good seen)
    {t : Instr} (lt : earlier m t = true) {v : Int} (eval : v = value a s (readReg m ys) t) :
    Resident a s (m+1) (v::ys) (good ∧ promises (readReg m ys) v t) ((m,t)::seen) := by
  intro i op mem
  rcases List.mem_cons.mp mem with e | old
  · cases e
    obtain ⟨eq,same⟩ := unchanged (a:=a) (s:=s) (ys:=ys) lt v
    rw [reg_head,eq,same v]
    exact ⟨by omega,lt,eval,And.right⟩
  · obtain ⟨small,earlierOp,eq,safe⟩ := ok i op old
    have lt' : earlier m op = true := by
      apply List.all_eq_true.mpr
      intro j hj
      have u : j < i := of_decide_eq_true (List.all_eq_true.mp earlierOp j hj)
      exact decide_eq_true (by omega)
    obtain ⟨same,goals⟩ := unchanged (a:=a) (s:=s) (ys:=ys) lt' v
    rw [reg_old small,same,goals]
    exact ⟨by omega,earlierOp,eq,fun h => safe h.1⟩

private theorem restrict {a s m ys good seen} (ok : Resident a s m ys good seen)
    (P : Prop) : Resident a s m ys (good ∧ P) seen := by
  intro j op h
  obtain ⟨l,e,v,p⟩ := ok j op h
  exact ⟨l,e,v,fun g => p g.1⟩

def Aligned (n : Nat) (ids : List Nat) : Option Nat → Option Nat → Prop
  | none,none => True
  | some i,some j => n ≤ i ∧ ids[i-n]? = some j
  | _,_ => False

private theorem skip {n : Nat} {ids : List Nat} {i j : Option Nat}
    (slot : Nat) (ok : Aligned (n+1) ids i j) : Aligned n (slot::ids) i j := by
  cases i <;> cases j <;> simp only [Aligned] at * <;> try assumption
  rename_i a b
  rw [show a-n = (a-(n+1))+1 by omega, List.getElem?_cons_succ]
  exact ⟨by omega,ok.2⟩

private structure Agreement (a s : Values) (n m : Nat) (xs ys : List Int)
    (raw : List Instr) (ids : List Nat) (code : List Instr) (good : Prop) : Prop where
  seed_eq : seeded s raw ↔ seeded s code
  domain_eq : domain a s n xs raw ↔ domain a s m ys code
  writes_eq : ∀ b, writes b a s n xs raw = writes b a s m ys code
  failure_eq : good → Aligned n ids (first a s n xs raw) (first a s m ys code)

private theorem quiet {a s r : Values} {t : Instr} (pure : pureOp t = true) :
    asks a s r t ∧ ∀ b x, record b x t = [] := by
  cases t <;> simp [pureOp] at pure <;> simp [asks,record]

private theorem simulation (a s : Values) (raw : List Instr)
    (n m : Nat) (back : List Nat) (seen : List (Nat × Instr))
    (ids : List Nat) (code : List Instr) (xs ys : List Int) (good : Prop)
    (checked : validate n m back seen raw ids code = true)
    (rel : Related n m back xs ys) (past : Resident a s m ys good seen) :
    Agreement a s n m xs ys raw ids code good := by
  induction raw generalizing n m back seen ids code xs ys good with
  | nil =>
    simp [validate] at checked
    obtain ⟨rfl,rfl⟩ := checked
    exact ⟨Iff.rfl,Iff.rfl,fun _ => rfl,fun _ => True.intro⟩
  | cons op os ih =>
    cases ids with
    | nil => contradiction
    | cons j js =>
      simp only [validate,Bool.and_eq_true] at checked
      obtain ⟨⟨logical,physical⟩,approved⟩ := checked
      let t := rename (index n back) op
      let v := value a s (readReg m ys) t
      obtain ⟨valEq,askEq,promiseEq,writeEq⟩ :=
        rename_facts a s (readReg n xs) (readReg m ys) (index n back) op
          (fun i hin => (rel i (of_decide_eq_true (List.all_eq_true.mp logical i hin))).2)
      change value a s (readReg n xs) op = v at valEq
      by_cases same : j = m
      · subst j
        cases code with
        | nil => simp at approved
        | cons c cs =>
          simp only [beq_self_eq_true,if_true,Bool.and_eq_true,decide_eq_true_eq] at approved
          obtain ⟨rfl,next⟩ := approved
          have step := ih (n+1) (m+1) (m::back) ((m,t)::seen) js cs
            (v::xs) (v::ys) (good ∧ promises (readReg m ys) v t)
            next (keep_related rel v) (extend past physical rfl)
          constructor
          · have seeds := step.seed_eq
            cases op <;> simp [rename,seeded,seeds]
          · rw [domain,domain,valEq,askEq,step.domain_eq]
          · intro b
            rw [writes,writes,valEq,writeEq,step.writes_eq]
          · intro prev
            rw [first,first,valEq]
            by_cases holds : promises (readReg m ys) v t
            · rw [if_pos ((promiseEq v).mpr holds),if_pos holds]
              exact skip _ (step.failure_eq ⟨prev,holds⟩)
            · rw [if_neg (mt (promiseEq v).mp holds),if_neg holds]
              simp [Aligned]
      · simp only [beq_eq_false_iff_ne.mpr same, Bool.false_eq_true, if_false,
          Bool.and_eq_true,decide_eq_true_eq] at approved
        obtain ⟨⟨eligible,mem⟩,next⟩ := approved
        obtain ⟨bound,_,prior,wasSafe⟩ := past j t mem
        have step := ih (n+1) m (j::back) seen js code (v::xs) ys good
          next (reuse_related rel bound prior) past
        obtain ⟨unconditional,silent⟩ :=
          quiet (a:=a) (s:=s) (r:=readReg m ys) eligible
        constructor
        · cases op <;> simp [rename,pureOp] at eligible <;> exact step.seed_eq
        · rw [domain,valEq,askEq,step.domain_eq,and_iff_right unconditional]
        · intro b
          rw [writes,valEq,writeEq,silent, List.nil_append,step.writes_eq]
        · intro prev
          have now : promises (readReg m ys) v t := by
            have safe := wasSafe prev
            rw [prior] at safe
            exact safe
          rw [first,valEq,if_pos ((promiseEq v).mpr now)]
          exact skip _ (step.failure_eq prev)

/-- Admission, checked arithmetic and contracts, ordered writes and the
    first failing slot are observable. The time bound is intentionally not
    part of this relation. It is calculated again from the delivered code. -/
structure Equivalent (p : Expansion) : Prop where
  seed : ∀ s, seeded s p.original ↔ seeded s p.program.code
  admits : ∀ a s, domain a s 0 [] p.original ↔ domain a s 0 [] p.program.code
  safe : ∀ a s, goals a s 0 [] p.original ↔ goals a s 0 [] p.program.code
  output : ∀ a s, returned p.original a s = returned p.program.code a s
  state : ∀ a s, updates p.original a s = updates p.program.code a s
  diagnostic : ∀ a s, Aligned 0 p.numbers (first a s 0 [] p.original)
                                         (first a s 0 [] p.program.code)

private theorem none_iff {n ids i j} (h : Aligned n ids i j) :
    i = none ↔ j = none := by
  cases i <;> cases j <;> simp [Aligned] at *

private theorem first_lt (a s : Values) (code : List Instr) (n : Nat) (rs : List Int)
    {i : Nat} (bad : first a s n rs code = some i) : i < n + code.length := by
  induction code generalizing n rs with
  | nil => contradiction
  | cons op tail ih =>
    simp only [first] at bad
    split at bad
    · have h := ih _ _ bad
      simp only [List.length_cons]
      omega
    · simp only [Option.some.injEq] at bad
      simp only [List.length_cons]
      omega

def check (p : Expansion) : Bool :=
  if p.enabled then validate 0 0 [] [] p.original p.numbers p.program.code
  else decide (p.original = p.program.code ∧ p.numbers = List.range p.original.length)

theorem sound (p : Expansion) (ok : check p = true) : Equivalent p := by
  unfold check at ok
  split at ok
  · have eq (a s : Values) := simulation a s p.original 0 0 [] [] p.numbers
      p.program.code [] [] True ok (by intro i h; omega) (by intro j op h; contradiction)
    have writes_eq (b : Bool) (a s : Values) :=
      (collected b a s 0 [] p.original _ (fun _ _ => rfl)).trans
        (((eq a s).writes_eq b).trans
          (collected b a s 0 [] p.program.code _ (fun _ _ => rfl)).symm)
    refine ⟨fun s => (eq s s).seed_eq,fun a s => (eq a s).domain_eq,?_,writes_eq false,writes_eq true,
      fun a s => (eq a s).failure_eq True.intro⟩
    intro a s
    rw [← all_promises,← all_promises]
    exact none_iff ((eq a s).failure_eq True.intro)
  · obtain ⟨same,slots⟩ := of_decide_eq_true ok
    refine ⟨fun s => by rw [same], ?_, ?_, ?_, ?_, ?_⟩ <;> intro a s <;> try rw [same]
    rw [slots,same]
    cases h : first a s 0 [] p.program.code with
    | none => exact True.intro
    | some i =>
      have bound := first_lt a s p.program.code 0 [] h
      simp [Aligned,List.getElem?_range,show i < p.program.code.length by omega]

/-- Every finite successful execution has exactly the same return stream
    and final state, starting with the same arbitrary state. -/
theorem histories {p : Expansion} (eq : Equivalent p) {s t : Values}
    {xs : List Values} {ys : List Assignments} :
    Completed p.original s xs ys t ↔ Completed p.program.code s xs ys t := by
  constructor
  · intro run
    induction run with
    | done old => exact .done old
    | @call a old _ _ _ dom sat _ ih =>
      rw [eq.state] at ih
      rw [eq.output]
      exact .call ((eq.admits a old).mp dom) ((eq.safe a old).mp sat) ih
  · intro run
    induction run with
    | done old => exact .done old
    | @call a old _ _ _ dom sat _ ih =>
      rw [← eq.state] at ih
      rw [← eq.output]
      exact .call ((eq.admits a old).mpr dom) ((eq.safe a old).mpr sat) ih

#print axioms sound
#print axioms histories

/-- For libraries, independently expand every definition from the original
    bytes, including private helpers and unused specializations. -/
def agrees (source : List Nat) (images : List Image) : Bool :=
  match expandedUnits source with
  | none => false
  | some plans => decide (plans.map Expansion.program = images) && plans.all check

def Certified (source : List Nat) : Prop :=
  ∃ plans, expandedUnits source = some plans ∧ plans ≠ [] ∧
    units source = some (plans.map Expansion.program) ∧
    ∀ p ∈ plans, Sound p.program ∧ Equivalent p ∧
      (∃ a s, seeded s p.original ∧ domain a s 0 [] p.original) ∧
      (∀ a s, domain a s 0 [] p.original → goals a s 0 [] p.original)

theorem certified {source : List Nat} {images : List Image}
    (parsed : units source = some images) (ok : agrees source images = true)
    (proved : Checked source) : Certified source := by
  unfold agrees at ok
  split at ok
  · contradiction
  next plans full =>
    simp only [Bool.and_eq_true] at ok
    obtain ⟨same,approved⟩ := ok
    have same := of_decide_eq_true same
    subst images
    obtain ⟨xs,read,nonempty,verified⟩ := proved
    rw [parsed] at read
    cases read
    refine ⟨_,full,fun e => nonempty (by rw [e]; rfl),parsed,?_⟩
    intro p mem
    have eq := sound p (List.all_eq_true.mp approved _ mem)
    have valid := verified p.program (List.mem_map_of_mem mem)
    obtain ⟨a,s,seed,admissible⟩ := valid.2.2.2
    exact ⟨valid,eq,⟨a,s,(eq.seed s).mpr seed,(eq.admits a s).mpr admissible⟩,
      fun x t h => (eq.safe x t).mpr
        (promise_of_safe x t _ (valid.2.2.1 x t) ((eq.admits x t).mp h))⟩

def entry (source : List Nat) : Option Expansion :=
  (readTask source).map plain <|> selected source

def linked (source : List Nat) (image : Image) : Bool :=
  match entry source with
  | none => false
  | some p => decide (p.program = image) && check p

theorem entry_checked {source : List Nat} {image : Image}
    (ok : linked source image = true) :
    ∃ p, entry source = some p ∧ p.program = image ∧ Equivalent p := by
  unfold linked at ok
  split at ok
  · contradiction
  next p full =>
    simp only [Bool.and_eq_true] at ok
    obtain ⟨same,approved⟩ := ok
    exact ⟨p,full,of_decide_eq_true same,sound p approved⟩

#print axioms certified
#print axioms entry_checked

end ClockwingSharing
