/- Append to the standalone library proof for parallel.cw. The assignments
   include all result words and all four committed cells in emission order. -/
namespace Restart
open ClockwingFront ClockwingContract ClockwingIR ClockwingLower.Logic LibraryProof
open ClockwingFront.Functions
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

abbrev body := Definition2.Scan.program
def byte (x : Int) := 0 ≤ x ∧ x ≤ 255
def bitValue (x : Int) := 0 ≤ x ∧ x ≤ 1
def valid (a : Values) := byte (a 0) ∧ byte (a 4) ∧ bitValue (a 8) ∧ bitValue (a 9)
def stable (s : Values) := byte (s 0) ∧ byte (s 1) ∧ byte (s 2) ∧ byte (s 3)
def legal (a s : Values) := valid a ∧ stable s

def result (a : Values) (x y u v : Int) : Assignments :=
  [(0, if a 8 = 1 then 3 else x),
   (4, if a 8 = 1 ∨ a 9 = 1 then 7 else y), (8,u), (12,v)]

def specification (a s : Values) (out next : Assignments) :=
  out = result a (s 0) (s 1) (s 2) (s 3) ∧
  next = [(1,a 0), (0,a 0), (3,a 4), (2,a 4)]

def replies (x y u v : Int) : List Values → List Assignments
  | [] => []
  | a::xs => result a x y u v :: replies (a 0) (a 0) (a 4) (a 4) xs

theorem admissible (a s : Values) : domain a s 0 [] body ↔ legal a s := by
  simp only [body,Definition2.Scan.program,domain,asks,true_and,and_true,legal,
    valid,stable,byte,bitValue]
  omega

theorem implementation (a s : Values) (ok : legal a s) :
    specification a s (returned body a s) (updates body a s) := by
  have flags : max (a 8) (a 9) = 1 ↔ a 8 = 1 ∨ a 9 = 1 := by
    unfold legal valid bitValue at ok
    omega
  change [(0, if a 8 = 1 then 3 else s 0),
    (4, if max (a 8) (a 9) = 1 then 7 else s 1), (8,s 2), (12,s 3)] =
    result a (s 0) (s 1) (s 2) (s 3) ∧
    [(1,a 0), (0,a 0), (3,a 4), (2,a 4)] = _
  simp only [flags,result,and_self]

theorem exact_source : Refines source "parallel" legal specification := by
  apply refines verified expanded Definition2.expected (by simp) (by decide +kernel)
  · exact admissible
  · exact implementation

theorem history {s last : Values} {xs : List Values} {ys : List Assignments}
    (run : Completed body s xs ys last) :
    ys = replies (s 0) (s 1) (s 2) (s 3) xs := by
  induction run with
  | done => rfl
  | @call a old _ _ _ pre _ _ ih =>
    obtain ⟨out,next⟩ := implementation a old ((admissible a old).mp pre)
    rw [out,ih,next]
    rfl

/-- Two arbitrary sequences of restart requests cannot perturb a sibling
    supplied with the same data. The general history theorem also gives
    the exact result for both levels on the left. -/
def right (xs : List Assignments) := xs.map (fun v => v.drop 2)

theorem sibling (xs ys : List Values)
    (same : xs.map (fun a => a 4) = ys.map (fun a => a 4))
    (x y z w u v : Int) :
    right (replies x y u v xs) = right (replies z w u v ys) := by
  induction xs generalizing ys x y z w u v with
  | nil => cases ys <;> simp_all [replies]
  | cons a xs ih =>
    cases ys with
    | nil => simp at same
    | cons b ys =>
      simp only [List.map_cons,List.cons.injEq] at same
      change [(8,u),(12,v)] :: right (replies (a 0) (a 0) (a 4) (a 4) xs) =
             [(8,u),(12,v)] :: right (replies (b 0) (b 0) (b 4) (b 4) ys)
      rw [same.1, ih ys same.2 (a 0) (a 0) (b 0) (b 0) (b 4) (b 4)]

theorem every_history :
    ∃ images i, units source = some images ∧ i ∈ images ∧
      i.header.name = key "parallel" ∧
      ∀ seed, seeded seed i.code → ∀ xs : List Values, (∀ a ∈ xs, valid a) →
        ∃ last, Completed i.code seed xs (replies 3 7 3 7 xs) last ∧ stable last := by
  refine ⟨_,Definition2.expected,expanded,by simp,by decide +kernel,?_⟩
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
    refine ⟨pre,included source verified _ expanded Definition2.expected (by simp) a old pre,?_⟩
    rw [(implementation a old ⟨v,stableOld⟩).2]
    exact ⟨v.1,v.1,v.2.1,v.2.1⟩
  obtain ⟨ys,s,run,ok⟩ := histories valid stable safe xs h seed inv
  have eq := history run
  rw [init.1,init.2.1,init.2.2.1,init.2.2.2] at eq
  subst ys
  exact ⟨s,run,ok⟩

#print axioms exact_source
#print axioms history
#print axioms sibling
#print axioms every_history
end Restart
