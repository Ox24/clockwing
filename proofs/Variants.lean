/- Constructor and pattern laws for nominal enumerations with data.
   These lemmas use the exact constructor and projection of the reader.
   They make no assumption that a nonselected field contains zero. -/
import FunctionExpr
set_option autoImplicit false
namespace ClockwingFront.Functions.Variant

private theorem bindSome {α β} {x : Option α} {f : α → Option β} {y : β} :
    (x >>= f) = some y ↔ ∃ a, x = some a ∧ f a = some y := by
  cases x <;> simp

private theorem guardSome {p : Prop} [Decidable p] {x : Unit} :
    (guard p : Option Unit) = some x ↔ p := by
  cases x
  by_cases h : p <;> simp [guard,h]

private def initField (k : Nat) (x : Option Data) (field : Nat × Data) :
    Option (Nat × Data) := do
  let (j,ty) := field
  if j == k then
    let some v := x | none
    guard (conforms ty v)
    return (j,v)
  return (j,← defaultData 8 ty)

private theorem component {k j : Nat} {x : Option Data} {ty : Data} {v : Nat × Data}
    (h : initField k x (j,ty) = some v) :
    v.1 = j ∧ (j = k → x = some v.2 ∧ conforms ty v.2) ∧
      (j ≠ k → defaultData 8 ty = some v.2) := by
  by_cases e : j = k
  · subst j
    cases x with
    | none => simp [initField] at h
    | some a =>
      simp only [initField,beq_self_eq_true,if_true,bindSome,guardSome] at h
      obtain ⟨_,ok,done⟩ := h
      change some (k,a) = some v at done
      cases done
      exact ⟨rfl,fun _ => ⟨rfl,ok⟩,fun impossible => (impossible rfl).elim⟩
  · simp only [initField,beq_iff_eq,e,if_false,bindSome] at h
    obtain ⟨_,_,a,ok,done⟩ := h
    change some (j,a) = some v at done
    cases done
    exact ⟨rfl,fun bad => (e bad).elim,fun _ => ok⟩

private theorem field_law {k : Nat} {x : Option Data} {types values : Bind}
    (h : types.mapM (initField k x) = some values) (j : Nat) :
    values.lookup j =
      (types.lookup j >>= fun ty => if j = k then x else defaultData 8 ty) := by
  induction types generalizing values with
  | nil =>
    rw [List.mapM_nil] at h
    cases h
    rfl
  | cons field ts ih =>
    rcases field with ⟨i,t⟩
    rw [List.mapM_cons,bindSome] at h
    obtain ⟨⟨u,v⟩,hv,h⟩ := h
    rw [bindSome] at h
    obtain ⟨vs,tail,eq⟩ := h
    change some ((u,v)::vs) = some values at eq
    cases eq
    obtain ⟨same,yes,no⟩ := component hv
    change u = i at same
    subst u
    by_cases id : j = i
    · subst j
      by_cases active : i = k
      · have present : x = some v := (yes active).1
        simp [List.lookup,active,present]
      · have inactive : defaultData 8 t = some v := no active
        simp [List.lookup,active,inactive]
    · simpa [List.lookup,show (j == i) = false from beq_eq_false_iff_ne.mpr id] using ih tail

/-- The selected argument can be read back unchanged. Every other
    declared case has the value obtained from its own type, independent
    of the argument, even when that type does not contain zero. -/
theorem readback {t : Data} {a : Atom} {x : Option Data} {v : Data}
    (h : inject t a x = some v) :
    discriminant v = some a ∧ payload v a = x ∧
    ∀ b : Atom, b.tag = a.tag → payloadKey b ≠ payloadKey a →
      payload v b = (payload t b >>= defaultData 8) := by
  unfold inject at h
  split at h
  · rename_i tag fields
    simp only [bindSome,guardSome] at h
    obtain ⟨_,physical,k,selected,_,active,values,storage,result⟩ := h
    simp only [Bool.and_eq_true,beq_iff_eq] at physical active
    have same := physical.1
    change fields.mapM (initField k x) = some values at storage
    change some (Data.record 1 ((0,.one a)::values)) = some v at result
    cases result
    refine ⟨rfl,?_,?_⟩
    · simp [payload,selected,field_law storage k]
      cases e : fields.lookup k with
      | none => rw [e] at active; cases x <;> simp_all
      | some ty => rfl
    · intro b hb hne
      rw [selected] at hne
      cases key : payloadKey b with
      | none => simp [payload,key,hb,same]
      | some j =>
        have distinct : j ≠ k := fun e => hne (key.trans (congrArg some e))
        simp [payload,hb,same,key,field_law storage j,distinct]
        rfl
  · contradiction

/-- Data-bearing patterns always bind a name. Nullary cases never do.
    Reading a payload of a different alternative requires another arm. -/
theorem binder {m : Table} {a : Atom} {items tail : Seq} {name : Option Nat}
    (h : patternTail m a items = some (name,tail)) :
    ∃ t, m.types.lookup a.tag = some t ∧ name.isSome = (payload t a).isSome := by
  simp only [patternTail,bindSome] at h
  obtain ⟨ty,decl,h⟩ := h
  refine ⟨ty,decl,?_⟩
  split at h
  · rename_i yes
    split at h
    · simp only [bindSome] at h
      obtain ⟨_,_,id,_,eq⟩ := h
      cases eq
      exact yes.symm
    · simp at h
  · rename_i no
    split at h
    · simp only [bindSome] at h
      obtain ⟨_,_,_,_,eq⟩ := h
      cases eq
      cases e : (payload ty a).isSome with
      | true => exact (no e).elim
      | false => rfl
    · contradiction

/-- Constructor equality is injective on its nominal label and payload. -/
theorem unique {t u v : Data} {a b : Atom} {x y : Option Data}
    (ha : inject t a x = some v) (hb : inject u b y = some v) : a = b ∧ x = y := by
  obtain ⟨ia,xa,_⟩ := readback ha
  obtain ⟨ib,xb,_⟩ := readback hb
  have tags := Option.some.inj (ia.symm.trans ib)
  subst b
  exact ⟨rfl,xa.symm.trans xb⟩

#print axioms readback
#print axioms binder
#print axioms unique
end ClockwingFront.Functions.Variant
