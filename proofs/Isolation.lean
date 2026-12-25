/- A concrete isolation condition on the finished instruction list. An
   enclosing call may consume an exported value from a child. It may never
   read or write a storage cell of that child directly. -/
import Functions

namespace ClockwingFront
open ClockwingIR

-- Calls are listed in postorder. The first call covering a program
-- counter is its innermost scope. [] is the task.
def scope (i : Image) (pc : Nat) : List Nat :=
  match i.calls.find? (fun c => c.beginSlot ≤ pc && pc < c.endSlot) with
  | none => []
  | some c => c.path

def address : Instr → Option Nat
  | .old k _ _ _ | .next k _ _ _ => some k
  | _ => none

def touches (i : Image) (pc k : Nat) : Prop :=
  ∃ op, i.code[pc]? = some op ∧ address op = some k

/-- A child cannot add an assumption on its caller's inputs. Its one
    permitted entry requirement is a declared state predicate paired
    with a later staged check in precisely the same instance. The
    separate expression checker excludes dependence on arguments. -/
def internalPair (i : Image) (pc : Nat) (p : Nat × Nat) : Bool :=
  p.1 == pc && decide (pc < p.2) && scope i pc == scope i p.2 &&
    match i.code[p.2]? with
    | some (.ensure _) => true
    | _ => false

def inScope (i : Image) (pc : Nat) : Bool :=
  match i.code[pc]? with
  | none => false
  | some op =>
    match address op with
    | some k => (i.owners[k]?.map Owner.path) == some (scope i pc)
    | none =>
      match op with
      | .input .. | .write .. | .clock .. => scope i pc == []
      | .require .. => scope i pc == [] || i.invariants.any (internalPair i pc)
      | _ => true

def owned (i : Image) : Bool :=
  (List.range i.code.length).all (inScope i) &&
    decide (i.owners.Nodup ∧ i.owners.length = i.states.length)

theorem internal_requirement (i : Image) (ok : owned i = true)
    (pc reg : Nat) (read : i.code[pc]? = some (.require reg))
    (child : scope i pc ≠ []) : ∃ p ∈ i.invariants, internalPair i pc p = true := by
  obtain ⟨inside,_⟩ := List.getElem?_eq_some_iff.mp read
  simp only [owned, Bool.and_eq_true] at ok
  have test := List.all_eq_true.mp ok.1 pc (List.mem_range.mpr inside)
  have nonempty : (scope i pc == []) = false := by
    exact beq_eq_false_iff_ne.mpr child
  apply List.any_eq_true.mp
  simpa only [inScope,read,address,nonempty,Bool.false_or] using test

theorem owner_match (i : Image) (ok : owned i = true)
    (pc k : Nat) (used : touches i pc k) :
    i.owners[k]?.map Owner.path = some (scope i pc) := by
  obtain ⟨op,ho,cell⟩ := used
  obtain ⟨inside,_⟩ := List.getElem?_eq_some_iff.mp ho
  simp only [owned, Bool.and_eq_true] at ok
  have test := List.all_eq_true.mp ok.1 pc (List.mem_range.mpr inside)
  simpa [inScope,ho,cell] using test

def Separate (i : Image) : Prop :=
  ∀ p q a b, touches i p a → touches i q b → scope i p ≠ scope i q → a ≠ b

/-- Different scopes can exchange register values. Their old-state
    reads and staged-state writes use disjoint addresses. -/
theorem isolation (i : Image) (ok : owned i = true) : Separate i := by
  intro p q a b hp hq different same
  subst b
  have h := (owner_match i ok p a hp).symm.trans (owner_match i ok q a hq)
  exact different (Option.some.inj h)

#print axioms internal_requirement
#print axioms isolation
end ClockwingFront
