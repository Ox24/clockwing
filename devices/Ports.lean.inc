/- This independent pin specification fixes the physical byte and bit
   numbers. The five Boolean results travel through the generated patch
   using a fresh background image at every step. -/
namespace Tracking
open ClockwingRank ClockwingDomain ClockwingObservation ClockwingLower
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def image (x : Pins) : Nat → Bool
  | 0 => x.1 == 1
  | 8 => x.2.1 == 1
  | 16 => x.2.2.1 == 1
  | 24 => x.2.2.2.1 == 1
  | 32 => x.2.2.2.2 == 1
  | _ => false

def wire (base : Nat → Bool) (x : Pins) : Pins :=
  let sent := patch Device.writes base (image x)
  ((sent 42).toNat,(sent 43).toNat,(sent 48).toNat,(sent 49).toNat,(sent 50).toNat)

def frames (base : Nat → Nat → Bool) (xs : List Pins) : List Pins :=
  xs.mapIdx (fun i y => wire (base i) y)

theorem contract (base : Nat → Bool) (x : Pins) :
    wire base x = ((image x 0).toNat,(image x 8).toNat,(image x 16).toNat,
                   (image x 24).toNat,(image x 32).toNat) := by
  rfl

theorem encoded (base : Nat → Bool) (x : Symbol) :
    wire base (outputs x) = outputs x := by
  rw [contract]
  obtain ⟨b,t⟩ := x
  revert b t
  decide

theorem unchanged (base : Nat → Nat → Bool) (xs : List Symbol) :
    frames base (xs.map outputs) = xs.map outputs := by
  apply List.ext_getElem (by simp [frames])
  intro i hi hj
  simp [frames,encoded]

theorem injective : ∀ a b : Symbol, outputs a = outputs b → a = b := by
  rintro ⟨x,m⟩ ⟨y,n⟩
  revert x m y n
  decide

theorem fallback (base : Nat → Bool) :
    wire base ClockwingRank.fallback.2 = (0,1,1,1,1) := by
  rw [contract]
  rfl

def histories (r : Reading) (rs : List Reading) :=
  catalog outputs startSymbol (following r rs)

/-- Application theorem. For every input sequence and arbitrary other
    process bits, the bytes quoted by Delivery have a run whose five
    outputs, packed at the specified positions, have this exact catalog
    of histories at synchronized latches. The catalog is free of
    duplicates and at least as large as for any other 7-label encoding
    of the same commands in this transport model. -/
theorem device :
    ∃ b, Decode.read Delivery.published = some b ∧
    ∀ k r rs, ∃ mem replies,
      runRaw b (instantiate b) (scans k (r::rs)) = some (mem,replies) ∧
      (∀ base ys, Possible Device.plan 360 5 (frames base (readback replies)) ys ↔
        ys ∈ histories r rs) ∧
      (histories r rs).Nodup ∧
      (∀ (old : Symbol) (others : List Symbol),
        old.1 = false → others.map Prod.fst = commands (ready r) rs →
        (catalog outputs old others).length ≤ (histories r rs).length) := by
  obtain ⟨b,parsed,_,correct⟩ := labels
  refine ⟨b,parsed,?_⟩
  intro k r rs
  obtain ⟨mem,replies,ran,h,best⟩ := correct k r rs
  refine ⟨mem,replies,ran,?_,distinct outputs injective _ _,?_⟩
  · intro base ys
    rw [h,unchanged]
    exact attainable Device.plan 360 5 Device.sound (by decide) Device.configured
      (by decide) outputs startSymbol (following r rs) ys
  · intro old others first same
    simpa [histories,catalog] using best old others first same

#print axioms contract
#print axioms unchanged
#print axioms injective
#print axioms fallback
#print axioms device
end Tracking
