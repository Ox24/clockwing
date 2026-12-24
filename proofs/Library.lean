/- A program may consist entirely of functions. Check each definition over
   its full declared argument domain, even if no entry reaches it. No time
   claim follows from the sentinel used for non-deployed functions. -/
import Contract
set_option autoImplicit false
namespace ClockwingFront.Functions
open ClockwingIR ClockwingContract ClockwingLower.Logic

def defaultData : Nat → Data → Option Data
  | 0, _ => none
  | _+1, .one a => some (.one (lit (min a.ty.hi (max 0 a.ty.lo)) a.ty.bit a.tag))
  | n+1, .array xs => do return .array (← xs.mapM (defaultData n))
  | n+1, .record t fs => do
    return .record t (← fs.mapM fun (k,x) => do return (k,← defaultData n x))

def units (source : List Nat) : Option (List Image) := do
  let (doc,entry) ← document source
  if let some (h,_) := entry then guard ((resolve h.name doc.functions).isSome)
  doc.functions.reverse.mapM fun f => do
    if let some (h,v) := entry then
      if f.id == h.name then return ← elaborate doc h v
    elaborate doc ⟨f.id,0,0,0,none,.call⟩ (← defaultData 8 f.out)

def Sound (i : Image) : Prop :=
  Separate i ∧ validLayout i.inputs i.outputs i.states i.code = true ∧
  (∀ arg old, Safe i.code arg old) ∧
  (∃ arg old, seeded old i.code ∧ domain arg old 0 [] i.code)

def Checked (source : List Nat) : Prop :=
  ∃ images, units source = some images ∧ images ≠ [] ∧ ∀ i ∈ images, Sound i

theorem included (source : List Nat) (ok : Checked source) (images : List Image)
    (parsed : units source = some images) (i : Image) (mem : i ∈ images) :
    ∀ x s, domain x s 0 [] i.code → goals x s 0 [] i.code := by
  obtain ⟨xs,read,_,all⟩ := ok
  rw [parsed] at read
  cases read
  intro x s pre
  exact promise_of_safe x s _ ((all i mem).2.2.1 x s) pre

#print axioms included
end ClockwingFront.Functions
