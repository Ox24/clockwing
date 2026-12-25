/- A source prefix is a conservative search rule. The actual authority
   for transferring Sound is a Checked donor and equality of the complete
   images reconstructed at the named positions in both source files. -/
import Library
set_option autoImplicit false
namespace ClockwingReuse
open ClockwingFront ClockwingFront.Functions

/-- Take the same number of lexical tokens on each side. The prefix must
    end after a complete declaration (including the end of a named module)
    and constitute a library with exactly the proposed number of members.
    Whitespace and comments do not contribute tokens. -/
def common (left right : List Nat) (tokens count : Nat) : Bool :=
  ((do
    let xs ← Scan.tokens .blank [] left
    let ys ← Scan.tokens .blank [] right
    guard (tokens ≤ xs.length && tokens ≤ ys.length)
    let head := xs.take tokens
    guard (decide (head = ys.take tokens))
    let parsed ← Scan.tree [] [] head
    let (doc,none) ← declarations 128 {} parsed | none
    guard (doc.functions.length == count)
    return ()) : Option Unit).isSome

/-- The non-deployed header rules out importing a timing assumption. -/
def ordinary (x : Image) : Bool :=
  decide (x.header = ⟨x.header.name,0,0,0,none,.call⟩)

def sameAt (xs ys : List Image) (count index : Nat) : Bool :=
  match xs[index]?, ys[index]? with
  | some a, some b => decide (index < count) && ordinary a && decide (a = b)
  | _, _ => false

def check (a b : List Nat) (xs ys : List Image)
    (tokens count : Nat) (rows : List Nat) : Bool :=
  common a b tokens count && !rows.isEmpty && rows.all (sameAt xs ys count)

/-- The transfer is tied to both sources, to concrete definition indices
    and to the chosen prefix. The recipient may have more definitions. -/
def Certified (a b : List Nat) (tokens count : Nat) (rows : List Nat) : Prop :=
  Checked a ∧ common a b tokens count = true ∧ rows ≠ [] ∧
  ∃ xs ys, units a = some xs ∧ units b = some ys ∧
    ∀ k ∈ rows, k < count ∧ ∃ x,
      xs[k]? = some x ∧ ys[k]? = some x ∧ ordinary x = true ∧ Sound x

theorem certified {a b : List Nat} {xs ys : List Image}
    {tokens count : Nat} {rows : List Nat}
    (donor : Checked a) (readA : units a = some xs) (readB : units b = some ys)
    (ok : check a b xs ys tokens count rows = true) :
    Certified a b tokens count rows := by
  have old := donor
  obtain ⟨zs,read,_,all⟩ := old
  rw [readA] at read
  cases Option.some.inj read
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at ok
  refine ⟨donor,ok.1.1,?_,xs,ys,readA,readB,?_⟩
  · intro empty
    simp [empty] at ok
  · intro k inside
    have same := ok.2 k inside
    unfold sameAt at same
    split at same
    · rename_i x y left right
      simp only [Bool.and_eq_true,decide_eq_true_eq] at same
      cases same.2
      refine ⟨same.1.1,x,left,right,same.1.2,all x ?_⟩
      obtain ⟨h,eq⟩ := List.getElem?_eq_some_iff.mp left
      rw [← eq]
      exact List.getElem_mem h
    · contradiction

/-- Obtain one checked result without running the safety tactic again. -/
theorem transfer {a b : List Nat} {ys : List Image} {tokens count k : Nat}
    {rows : List Nat} {x : Image} (proof : Certified a b tokens count rows)
    (read : units b = some ys) (asked : k ∈ rows) (atIndex : ys[k]? = some x) :
    Sound x := by
  obtain ⟨_,_,_,_,zs,_,r,ok⟩ := proof
  rw [read] at r
  cases Option.some.inj r
  obtain ⟨_,y,_,atY,_,safe⟩ := ok k asked
  rw [atIndex] at atY
  cases Option.some.inj atY
  exact safe

end ClockwingReuse
