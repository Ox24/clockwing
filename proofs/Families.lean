/- The independent reader expands a bounded size declaration at every
   size in its inclusive interval. This file connects that transformation
   to the universal obligations of a library certificate. -/
import Library

set_option autoImplicit false
namespace ClockwingFront.Functions.Family
open ClockwingIR ClockwingLower.Logic

theorem memberKey_injective {a b i j : Nat} (hi : i ≤ 128) (hj : j ≤ 128)
    (same : memberKey a i = memberKey b j) : a = b ∧ i = j := by
  simp only [memberKey] at same
  split at same <;> split at same <;> try omega
  all_goals split at same <;> try omega
  all_goals split at same <;> omega

theorem closed (a i : Nat) : memberKey a i % 128 = 93 := by
  simp only [memberKey]
  omega

theorem positions {lo hi n : Nat} : n ∈ sizes lo hi ↔ lo ≤ n ∧ n ≤ hi := by
  simp only [sizes,List.mem_range',Nat.one_mul]
  constructor
  · rintro ⟨i,hi,eq⟩
    omega
  · intro h
    exact ⟨n-lo,by omega,by omega⟩

private theorem bindSome {α β} {x : Option α} {f : α → Option β} {y : β} :
    (x >>= f) = some y ↔ ∃ a, x = some a ∧ f a = some y := by
  cases x <;> simp

private theorem guardSome {p : Prop} [Decidable p] {x : Unit} :
    (guard p : Option Unit) = some x ↔ p := by
  cases x
  by_cases h : p <;> simp [guard,h]


private theorem mapTotal {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) {x : α} (mem : x ∈ xs) :
    ∃ y ∈ ys, f x = some y := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.mapM_cons,bindSome] at h
    obtain ⟨b,hb,h⟩ := h
    rw [bindSome] at h
    obtain ⟨bs,hs,e⟩ := h
    change some (b :: bs) = some ys at e
    cases e
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨b,List.mem_cons_self,hb⟩
    · obtain ⟨v,hv,eq⟩ := ih hs tail
      exact ⟨v,List.mem_cons_of_mem _ hv,eq⟩

private theorem named {m : Table} {id : Nat} {xs rest : Seq} {f : Function}
    (h : function m id xs = some (f,rest)) : f.id = id := by
  simp only [function,bindSome,guardSome] at h
  split at h <;> try contradiction
  simp only [bindSome,guardSome] at h
  repeat' (obtain ⟨_,_,h⟩ := h)
  split at h <;> try contradiction
  simp only [bindSome,guardSome] at h
  repeat' (obtain ⟨_,_,h⟩ := h)
  rfl

private def Complete (doc : Module) : Prop :=
  ∀ id lo hi, (id,lo,hi) ∈ doc.table.families →
    ∀ n, lo ≤ n → n ≤ hi → ∃ f ∈ doc.functions, f.id = memberKey id n

private theorem added {doc next : Module} {id : Nat} {spec items tail : Seq}
    (old : Complete doc) (h : expand doc id spec items = some (next,tail)) :
    Complete next := by
  simp only [expand,bindSome,guardSome] at h
  split at h <;> try contradiction
  simp only [bindSome,guardSome] at h
  obtain ⟨k,_,_,_,_,_,lo,_,hi,_,_,_,_,_,rows,all,h⟩ := h
  split at h <;> try contradiction
  simp only [bindSome,guardSome] at h
  obtain ⟨_,_,e⟩ := h
  cases e
  intro tag l u mem n low high
  rcases List.mem_cons.mp mem with eq | previous
  · cases eq
    obtain ⟨⟨f,ts⟩,hf,ok⟩ := mapTotal all (positions.mpr ⟨low,high⟩)
    simp only [member,bindSome] at ok
    obtain ⟨⟨g,rest⟩,hg,he⟩ := ok
    cases he
    refine ⟨_,List.mem_append_left _ (List.mem_reverse.mpr (List.mem_map.mpr ⟨_,hf,rfl⟩)),?_⟩
    have eq := named hg
    exact eq
  · obtain ⟨f,m,eq⟩ := old tag l u previous n low high
    exact ⟨f,List.mem_append_right _ m,eq⟩

private theorem keep {doc next : Module} {tag : Tree} {id : Nat} {xs ts : Seq}
    (old : Complete doc) (h : moduleItem doc tag id xs = some (next,ts)) : Complete next := by
  simp only [moduleItem,pure_bind,bind_pure,bindSome,guardSome] at h
  obtain ⟨_,_,h⟩ := h
  split at h
  · split at h
    · apply added (doc := {doc with names := id::doc.names}) (id := id) old
      exact h
    · simp only [bindSome,guardSome] at h
      obtain ⟨_,_,_,_,h⟩ := h
      cases h
      intro k a b mem i lo hi
      obtain ⟨f,inDoc,e⟩ := old k a b mem i lo hi
      exact ⟨f,List.mem_cons_of_mem _ inDoc,e⟩
  · repeat' first
      | (cases h; exact old)
      | (rw [bindSome] at h; obtain ⟨_,_,h⟩ := h)
      | contradiction
      | split at h


/- Import and visibility operations leave existing size records and
   compiled definitions untouched. New records can only come from the
   same family expander as a top-level declaration. -/
private theorem importKeeps {doc next : Module} {id : Nat} {xs ts : Seq}
    (old : Complete doc) (h : Interfaces.addImport doc id xs = some (next,ts)) : Complete next := by
  simp only [Interfaces.addImport,bindSome] at h
  obtain ⟨⟨_,_,_⟩,_,e⟩ := h
  cases e
  exact old

private theorem defineKeeps {doc next : Module} {owner id : Nat} {xs ts : Seq}
    (old : Complete doc) (h : Interfaces.define doc owner xs = some (next,id,ts)) :
    Complete next := by
  simp only [Interfaces.define,bindSome,guardSome] at h
  split at h <;> try contradiction
  simp only [bindSome,guardSome] at h
  obtain ⟨_,_,localId,_,_,_,⟨m,rest⟩,built,e⟩ := h
  cases e
  exact keep (doc := {doc with names := localId::doc.names}) (next := m) old built

private theorem bodyKeeps {doc result : Module} {owner n : Nat} {xs : Seq} {a b : List Nat}
    (old : Complete doc) (h : Interfaces.body owner n doc a xs = some (result,b)) :
    Complete result := by
  induction n generalizing doc a xs with
  | zero =>
    cases xs with
    | nil => rw [Interfaces.body] at h; split at h <;> cases h; exact old
    | cons => contradiction
  | succ n ih =>
    cases xs with
    | nil => rw [Interfaces.body] at h; split at h <;> cases h; exact old
    | cons x xs =>
      simp only [Interfaces.body] at h
      split at h
      · cases xs with
        | nil => contradiction
        | cons a xs =>
          simp only [bindSome] at h
          obtain ⟨_,_,⟨next,rest⟩,ok,h⟩ := h
          exact ih (importKeeps old ok) h
      · simp only [bindSome] at h
        obtain ⟨⟨next,_,_⟩,ok,h⟩ := h
        exact ih (defineKeeps old ok) h

private theorem itemKeeps {doc next : Module} {tag : Tree} {id : Nat} {xs ts : Seq}
    (old : Complete doc) (h : Interfaces.item doc tag id xs = some (next,ts)) : Complete next := by
  unfold Interfaces.item at h
  split at h
  · simp only [Interfaces.library,bindSome,guardSome] at h
    split at h <;> try contradiction
    simp only [bindSome,guardSome] at h
    obtain ⟨_,_,_,_,⟨m,ys⟩,parsed,e⟩ := h
    cases e
    exact bodyKeeps (result := m) old parsed
  · split at h
    · exact importKeeps old h
    · exact keep old h

private theorem preserved {doc result : Module} {n : Nat} {xs : Seq} {entry : Option (Header × Data)}
    (old : Complete doc) (h : declarations n doc xs = some (result,entry)) :
    Complete result := by
  induction n generalizing doc xs with
  | zero =>
    cases xs with
    | nil => rw [declarations] at h; split at h <;> cases h; exact old
    | cons => change none = some (result,entry) at h; contradiction
  | succ n ih =>
    match xs with
    | [] =>
      rw [declarations] at h
      split at h <;> cases h
      exact old
    | [_] => change none = some (result,entry) at h; contradiction
    | t :: k :: ts =>
      rw [declarations,bindSome] at h
      obtain ⟨id,_,h⟩ := h
      simp only [pure_bind] at h
      split at h
      · split at h <;> simp only [bindSome] at h <;>
          obtain ⟨_,_,_,_,h⟩ := h <;> cases h <;> exact old
      · rw [bindSome] at h
        obtain ⟨⟨next,rest⟩,ok,h⟩ := h
        apply ih (itemKeeps old ok)
        exact h

theorem declared {src : List Nat} {doc : Module} {entry : Option (Header × Data)}
    (read : document src = some (doc,entry))
    {base lo hi : Nat} (family : (base,lo,hi) ∈ doc.table.families)
    {n : Nat} (lower : lo ≤ n) (upper : n ≤ hi) :
    ∃ f ∈ doc.functions, f.id = memberKey base n := by
  rw [document,bindSome] at read
  obtain ⟨_,_,h⟩ := read
  have empty : Complete {} := by intro a l r mem; contradiction
  exact preserved empty h base lo hi family n lower upper

private theorem built {doc : Module} {h : Header} {v : Data} {i : Image}
    (ok : elaborate doc h v = some i) : i.header.name = h.name := by
  rw [elaborate,bindSome] at ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := ok
  dsimp only at ok
  split at ok
  · cases ok; rfl
  · contradiction

private theorem checked {src : List Nat} {doc : Module} {entry : Option (Header × Data)}
    (read : document src = some (doc,entry)) (cert : Checked src)
    {f : Function} (member : f ∈ doc.functions) :
    ∃ i : Image, i.header.name = f.id ∧ Sound i := by
  obtain ⟨images,h,_,good⟩ := cert
  rw [units,bindSome] at h
  obtain ⟨docAndEntry,parsed,h⟩ := h
  rw [read] at parsed
  cases parsed
  have mf := List.mem_reverse.mpr member
  cases entry with
  | none =>
    simp only [pure_bind] at h
    obtain ⟨i,hi,ok⟩ := mapTotal h mf
    simp only [bindSome] at ok
    obtain ⟨_,_,checkedImage⟩ := ok
    have eq := built checkedImage
    exact ⟨i,eq,good i hi⟩
  | some pair =>
    rcases pair with ⟨header,fallback⟩
    simp only [bind_pure,bindSome] at h
    obtain ⟨_,_,h⟩ := h
    obtain ⟨i,hi,ok⟩ := mapTotal h mf
    refine ⟨i,?_,good i hi⟩
    split at ok
    · rename_i e
      exact (built ok).trans (beq_iff_eq.mp e).symm
    · simp only [pure_bind,bindSome] at ok
      obtain ⟨_,_,h⟩ := ok
      have eq := built h
      exact eq

/-- Every size in an accepted family's interval gets its own sound
    image and functional theorem, whether used by the entry or not.
    A certificate for a single deployed file alone is insufficient. -/
theorem every_size {src : List Nat} (cert : Checked src)
    {doc : Module} {entry : Option (Header × Data)}
    (read : document src = some (doc,entry))
    {base lo hi : Nat} (family : (base,lo,hi) ∈ doc.table.families)
    {n : Nat} (lower : lo ≤ n) (upper : n ≤ hi) :
    ∃ i : Image, i.header.name = memberKey base n ∧ Sound i ∧
      ∀ arg old, domain arg old 0 [] i.code → goals arg old 0 [] i.code := by
  obtain ⟨f,mem,eq⟩ := declared read family lower upper
  obtain ⟨i,name,sound⟩ := checked read cert mem
  refine ⟨i,name.trans eq,sound,?_⟩
  intro arg old pre
  exact ClockwingLower.Logic.promise_of_safe arg old _ (sound.2.2.1 arg old) pre

#print axioms memberKey_injective
#print axioms closed
#print axioms declared
#print axioms every_size

end ClockwingFront.Functions.Family
