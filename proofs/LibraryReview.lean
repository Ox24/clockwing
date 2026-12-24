/- The fixed library checker uses independently parsed images. The starting
   arguments may be supplied by a caller. The kernel checks their shape,
   their admissibility, and a separate proof for every instruction list. -/
import Library

set_option autoImplicit false
namespace ClockwingReview.Library
open ClockwingFront ClockwingContract ClockwingIR ClockwingLower.Logic

def lookup (fields : List Field) (values : List Int) : Values :=
  fun i => ((fields.zip values).find? fun pair => pair.1.addr == i).map Prod.snd |>.getD 0

def initial (i : Image) : Values := lookup i.states (i.states.map Field.seed)

def Cold (i : Image) (xs : List Int) : Prop :=
  owned i = true ∧ validLayout i.inputs i.outputs i.states i.code = true ∧
  xs.length = i.inputs.length ∧ seeded (initial i) i.code ∧
  domain (lookup i.inputs xs) (initial i) 0 [] i.code

instance (i : Image) (xs : List Int) : Decidable (Cold i xs) := by
  unfold Cold
  infer_instance

def Prepared : List Image → List (List Int) → Prop
  | [], [] => True
  | i::tail, xs::xss => Cold i xs ∧ Prepared tail xss
  | _, _ => False

instance decPrepared : (tail : List Image) → (xss : List (List Int)) → Decidable (Prepared tail xss)
  | [], [] => instDecidableTrue
  | i::tail, xs::xss => @instDecidableAnd (Cold i xs) (Prepared tail xss) inferInstance (decPrepared tail xss)
  | [], _::_ => instDecidableFalse
  | _::_, [] => instDecidableFalse

def AllSafe : List (List Instr) → Prop
  | [] => True
  | l::ls => (∀ a s, Safe l a s) ∧ AllSafe ls

theorem sound {images : List Image} {xs : List (List Int)} (ready : Prepared images xs)
    (ok : AllSafe (images.map Image.code)) : ∀ i ∈ images, Functions.Sound i := by
  induction images generalizing xs with
  | nil => simp
  | cons i images ih =>
    cases xs with
    | nil => exact False.elim ready
    | cons arg rest =>
      obtain ⟨⟨own,valid,_,seed,feasible⟩,remaining⟩ := ready
      obtain ⟨safe,others⟩ := ok
      intro j mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact ⟨isolation _ own, valid, safe, _, _, seed, feasible⟩
      · exact ih remaining others j later

theorem checked {src : List Nat} {images : List Image} {xs : List (List Int)}
    {listings : List (List Instr)}
    (parse : Functions.units src = some images) (nonempty : images ≠ [])
    (ready : Prepared images xs) (aligned : images.map Image.code = listings)
    (ok : AllSafe listings) : Functions.Checked src :=
  ⟨images,parse,nonempty,sound ready (aligned.symm ▸ ok)⟩

#print axioms sound
#print axioms checked
end ClockwingReview.Library
