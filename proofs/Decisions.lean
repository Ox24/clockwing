/- The independent reader assigns ordinal tags to enum labels. Derive
   coverage from successful parsing, then relate the ordered register
   choice to the unique source arm. Arm semantics are parameters here.
   This does not assume that compiling an arbitrary body is correct. -/
import FunctionCode

set_option autoImplicit false
namespace ClockwingFront.Functions.Decision
open ClockwingIR

private theorem bindSome {α β} {x : Option α} {f : α → Option β} {y : β} :
    (x >>= f) = some y ↔ ∃ a, x = some a ∧ f a = some y := by
  cases x <;> simp

private theorem guardSome {p : Prop} [Decidable p] {x : Unit} :
    (guard p : Option Unit) = some x ↔ p := by
  cases x
  by_cases h : p <;> simp [guard,h]

private theorem origin {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) {y : β} (hy : y ∈ ys) : ∃ x, f x = some y := by
  induction xs generalizing ys with
  | nil => rw [List.mapM_nil] at h; cases h; contradiction
  | cons x xs ih =>
    rw [List.mapM_cons, bindSome] at h
    obtain ⟨a,ha,h⟩ := h
    rw [bindSome] at h
    obtain ⟨as,hs,e⟩ := h
    change some (a::as) = some ys at e
    cases e
    rcases List.mem_cons.mp hy with rfl | rest
    · exact ⟨x,ha⟩
    · exact ih hs rest

def codes (n : Nat) : List Place := (List.range n).map fun (i : Nat) => .lit i

theorem variant_code {m : Table} {t : Nat} {k : Tree} {a : Atom} {labels : List Nat}
    (h : variant m t k = some a) (lookup : m.enums.lookup a.tag = some labels) :
    a.ref ∈ codes labels.length := by
  simp only [variant,bindSome] at h
  obtain ⟨z,_,h⟩ := h
  cases z with
  | one b =>
    simp only [bindSome,guardSome] at h
    obtain ⟨vs,hv,id,_,_,hi,he⟩ := h
    change some (lit (vs.idxOf id) false b.tag) = some a at he
    cases he
    change m.enums.lookup b.tag = some labels at lookup
    rw [hv] at lookup
    cases lookup
    exact List.mem_map.mpr ⟨_,List.mem_range.mpr hi,rfl⟩
  | _ => contradiction

private theorem length_le {xs ys : List Place} (distinct : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp distinct
    have mem : x ∈ ys := sub List.mem_cons_self
    have rest : xs ⊆ ys.erase x := by
      intro a ha
      have ne : a ≠ x := by rintro rfl; exact fresh ha
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ ha))
    have bound := ih tail rest
    rw [List.length_erase_of_mem mem] at bound
    have := List.length_pos_of_mem mem
    rw [List.length_cons]
    omega

private theorem complete {xs ys : List Place} (distinct : xs.Nodup) (sub : xs ⊆ ys)
    (size : xs.length = ys.length) : ys ⊆ xs := by
  intro x mem
  apply Classical.byContradiction
  intro missing
  have fresh := List.nodup_cons.mpr (And.intro missing distinct)
  have incl : x::xs ⊆ ys := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | tail
    · exact mem
    · exact sub tail
  have := length_le fresh incl
  rw [List.length_cons] at this
  omega

variable {α : Type} {m : Table} {readArm : Seq → Option α} {items : Seq}

def keys (pairs : List (Atom × α)) := pairs.map fun p => p.1.ref

theorem coverage {a : Atom} {v : α} {tail : List (Atom × α)}
    (parse : arms m readArm items = some ((a,v)::tail)) :
    ∃ labels, m.enums.lookup a.tag = some labels ∧
      (keys ((a,v)::tail)).Nodup ∧ codes labels.length ⊆ keys ((a,v)::tail) := by
  simp only [arms,bindSome] at parse
  obtain ⟨rows,_,pairs,hp,h⟩ := parse
  cases pairs with
  | nil => contradiction
  | cons first ps =>
    rcases first with ⟨label,value⟩
    simp only [bindSome,guardSome,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
    obtain ⟨labels,lookup,_,⟨size,tags⟩,_,distinct,last⟩ := h
    change some ((label,value)::ps) = some ((a,v)::tail) at last
    cases last
    refine ⟨labels,lookup,distinct,complete distinct ?_ ?_⟩
    · intro x hx
      obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hx
      obtain ⟨row,hr⟩ := origin hp hp'
      have own := tags p hp'
      split at hr
      · simp only [bindSome,guardSome] at hr
        obtain ⟨_,_,id,_,a,hlabel,body,_,hret⟩ := hr
        change some (a,body) = some p at hret
        cases hret
        exact variant_code hlabel (by rw [own]; exact lookup)
      · contradiction
    · simpa only [keys,codes,List.length_map,List.length_range] using size

/-- Denote each body independently. The same choice works for every
    writable cell, return value, and loop transfer. The first arm seeds
    the accumulator before any conditional joins. -/
def take {β : Type} (key : Place) (run : Atom × α → β) (prior : Option β)
    (arm : Atom × α) : Option β :=
  match prior with
  | none => some (run arm)
  | some old => some (if arm.1.ref = key then run arm else old)

private theorem skip {β : Type} {ps : List (Atom × α)} {key : Place} (noneOf : key ∉ keys ps)
    (run : Atom × α → β) (v : β) : ps.foldl (take key run) (some v) = some v := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [keys,List.map_cons,List.mem_cons,not_or] at noneOf
    rw [List.foldl_cons, take,if_neg (Ne.symm noneOf.1)]
    exact ih noneOf.2

private theorem one {ps : List (Atom × α)} {key : Place}
    (nd : (keys ps).Nodup) (mem : key ∈ keys ps) :
    ∃ p ∈ ps, p.1.ref = key ∧
      (∀ q ∈ ps, q.1.ref = key → q = p) ∧
      ∀ {β : Type} (run : Atom × α → β) (start : Option β),
        ps.foldl (take key run) start = some (run p) := by
  induction ps with
  | nil => contradiction
  | cons p ps ih =>
    rw [show keys (p::ps) = p.1.ref :: keys ps by rfl] at nd mem
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp mem with rfl | later
    · refine ⟨p,List.mem_cons_self,rfl,?_,?_⟩
      · intro q h eq
        rcases List.mem_cons.mp h with e|tail
        · exact e
        · exact False.elim (fresh (List.mem_map.mpr ⟨q,tail,eq⟩))
      · intro β run start
        rw [List.foldl_cons]
        cases start <;> simp only [take,if_true] <;> exact skip fresh run _
    · obtain ⟨q,here,eq,unique,selected⟩ := ih nd later
      refine ⟨q,List.mem_cons_of_mem _ here,eq,?_,?_⟩
      · intro r hr eqr
        rcases List.mem_cons.mp hr with rfl | tail
        · exact False.elim (fresh (eqr.symm ▸ later))
        · exact unique r tail eqr
      · intro β run start
        rw [List.foldl_cons]
        exact selected run _

/-- A successful parse and a legal ordinal suffice. No hypothesis
    about the order of the arms or the output of the bodies is needed. -/
theorem selection {a : Atom} {v : α} {tail : List (Atom × α)}
    (parse : arms m readArm items = some ((a,v)::tail))
    {labels : List Nat} (table : m.enums.lookup a.tag = some labels)
    {i : Nat} (legal : i < labels.length) :
    ∃ p ∈ ((a,v)::tail), p.1.ref = .lit i ∧
      (∀ q ∈ ((a,v)::tail), q.1.ref = .lit i → q = p) ∧
      ∀ {β : Type} (run : Atom × α → β),
        ((a,v)::tail).foldl (take (.lit i) run) none = some (run p) := by
  obtain ⟨vs,lookup,nd,cover⟩ := coverage parse
  rw [table] at lookup
  cases lookup
  have found : Place.lit i ∈ codes labels.length :=
    List.mem_map.mpr ⟨i,List.mem_range.mpr legal,rfl⟩
  obtain ⟨p,member,eq,unique,choose⟩ := one nd (cover found)
  exact ⟨p,member,eq,unique,fun run => choose run none⟩

theorem register (i j yes no : Int) :
    (if calculate .eq i j = 0 then no else yes) = (if i = j then yes else no) := by
  by_cases e : i = j <;> simp [calculate,e]

#print axioms coverage
#print axioms selection
#print axioms register

end ClockwingFront.Functions.Decision
