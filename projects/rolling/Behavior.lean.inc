/- The executable contract alone does not state a mathematical result
   on every input history. Append to the function proof for rolling.cw.
   The four-byte entry is definition 2 in source order. -/
namespace Rolling
open ClockwingFront ClockwingContract ClockwingIR ClockwingLower.Logic LibraryProof
open ClockwingFront.Functions
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

abbrev body := Definition2.Scan.program
def byte (x : Int) := 0 ≤ x ∧ x ≤ 255
def valid (a : Values) := byte (a 0)
def stable (s : Values) : Prop :=
  byte (s 0) ∧ byte (s 1) ∧ byte (s 2) ∧ byte (s 3) ∧
  s 4 = s 0 + s 1 + s 2 + s 3
def legal (a s : Values) := valid a ∧ stable s

/-- Recompute the sum from the raw values, independently of the cache. -/
def total (a s : Values) := a 0 + s 0 + s 1 + s 2
def specification (a s : Values) (out next : Assignments) :=
  out = [(0,total a s)] ∧ next = [(0,a 0),(1,s 0),(2,s 1),(3,s 2),(4,total a s)]

def answers (x y z : Int) : List Values → List Assignments
  | [] => []
  | a :: xs => [(0,a 0 + x + y + z)] :: answers (a 0) x y xs

def empty : Values := fun _ => 0

theorem admissible (a s : Values) : domain a s 0 [] body ↔ legal a s := by
  simp only [body,Definition2.Scan.program,domain,asks,true_and,and_true,legal,
    valid,stable,byte,readReg,value,List.getD,Option.getD,List.getElem?_cons_zero,
    List.getElem?_cons_succ,Nat.reduceAdd,Nat.sub_zero,Nat.reduceSub,calculate]
  split <;> omega

theorem implementation (a s : Values) (ok : legal a s) :
    specification a s (returned body a s) (updates body a s) := by
  let v := min (max (s 4 - s 3 + a 0) 0) 1020
  have eq : v = total a s := by
    unfold legal valid stable byte at ok
    unfold total v
    omega
  change [(0,v)] = [(0,total a s)] ∧
    [(0,a 0),(1,s 0),(2,s 1),(3,s 2),(4,v)] =
    [(0,a 0),(1,s 0),(2,s 1),(3,s 2),(4,total a s)]
  rw [eq]
  exact ⟨rfl,rfl⟩

theorem history {s last : Values} {xs : List Values} {ys : List Assignments}
    (run : Completed body s xs ys last) :
    ys = answers (s 0) (s 1) (s 2) xs := by
  induction run with
  | done => rfl
  | @call a old _ _ _ pre _ _ ih =>
    obtain ⟨out,next⟩ := implementation a old ((admissible a old).mp pre)
    rw [out,ih,next]
    rfl

/-- The fourth result after *any* admissible prefix is independent of it.
    This is stronger than what the dependency analysis can infer for
    the cached sum, whose data-flow graph contains a cycle. -/
theorem four_calls {s last a b c d : Values} {ys : List Assignments}
    (run : Completed body s [a,b,c,d] ys last) :
    ys[3]? = some [(0,d 0 + c 0 + b 0 + a 0)] := by
  rw [history run]
  rfl

theorem keeps (a s : Values) (ok : legal a s) :
    stable (commit s (updates body a s)) := by
  rw [(implementation a s ok).2]
  exact ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,rfl⟩

theorem exact_source : Refines source "rolling[4]" legal specification := by
  apply refines verified expanded Definition2.expected (by simp) (by decide +kernel)
  · exact admissible
  · exact implementation

/-- After initialization or a full reset, every finite sequence of bytes is
    admissible. Every reply equals a recomputation using at most four bytes.
    A proof of preservation alone need not imply either of these facts. -/
theorem every_history :
    ClockwingState.Certified source ∧
    ∃ images i, units source = some images ∧ i ∈ images ∧
      i.header.name = key "rolling[4]" ∧ seeded empty i.code ∧
      ∀ seed, seeded seed i.code → ∀ xs : List Values, (∀ a ∈ xs, valid a) →
        ∃ last, Completed i.code seed xs (answers 0 0 0 xs) last ∧ stable last := by
  refine ⟨invariants,_,Definition2.expected,expanded,by simp,by decide +kernel,
    by decide +kernel,?_⟩
  intro seed init xs h
  change seeded seed body at init
  simp only [body,Definition2.Scan.program,seeded,and_true] at init
  have inv : stable seed := by
    unfold stable byte
    omega
  have safe : ∀ a old, valid a → stable old →
      domain a old 0 [] body ∧ goals a old 0 [] body ∧
        stable (commit old (updates body a old)) := by
    intro a old v stableOld
    have pre := (admissible a old).mpr ⟨v,stableOld⟩
    exact ⟨pre,included source verified _ expanded Definition2.expected
      (by simp) a old pre,keeps a old ⟨v,stableOld⟩⟩
  obtain ⟨ys,s,run,ok⟩ := histories valid stable safe xs h seed inv
  have eq := history run
  rw [init.1,init.2.1,init.2.2.1] at eq
  subst ys
  exact ⟨s,run,ok⟩

#print axioms exact_source
#print axioms history
#print axioms four_calls
#print axioms every_history
end Rolling
