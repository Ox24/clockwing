/- Relate time-stamped selections in a physical register to the finite
   loss model. An observation contains the first, known delivered value.
   A fixed controller emits a word independently of the delivery mask. -/
import Latch
import Labels

namespace ClockwingObservation
open ClockwingLatch ClockwingRegister ClockwingLabels

variable {α β : Type}

def Observed (p : Plan) (s : Stream) (xs ys : List α) : Prop :=
  ys.length = xs.length ∧
  ∀ i, i < xs.length → ∃ j, Selected p s j i ∧ ys[i]? = xs[j]?

def Mask (s : Stream) (bs : List Bool) : Prop :=
  s.delivered 0 ∧ ∀ i, i < bs.length → (s.delivered (i+1) ↔ bs[i]? = some true)

theorem size (old : α) (xs : List α) (bs : List Bool) (len : bs.length = xs.length) :
    (seen old xs bs).length = xs.length := by
  induction xs generalizing old bs with
  | nil => simp [seen]
  | cons x xs ih =>
    cases bs with
    | nil => simp at len
    | cons b bs => simp [seen,ih _ bs (by simpa using len)]

theorem step (old : α) (xs : List α) (bs : List Bool) (i : Nat)
    (len : bs.length = xs.length) (h : i < xs.length) :
    (old :: seen old xs bs)[i+1]? =
      if bs[i]? = some true then xs[i]? else (old :: seen old xs bs)[i]? := by
  induction i generalizing old xs bs with
  | zero =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      cases bs with
      | nil => simp at len
      | cons b bs => cases b <;> rfl
  | succ i ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      cases bs with
      | nil => simp at len
      | cons b bs =>
        simpa only [seen,List.getElem?_cons_succ] using
          ih (if b then x else old) xs bs (by simpa using len) (by simpa using h)

theorem unique (p : Plan) (s : Stream) (t u : Int) (hp : Sound p) (hu : 0 ≤ u)
    (ok : Protects p t u) (valid : Valid p s t u)
    (xs a b : List α) (ha : Observed p s xs a) (hb : Observed p s xs b) : a = b := by
  apply List.ext_getElem (ha.1.trans hb.1.symm)
  intro i hi hj
  have bound : i < xs.length := ha.1 ▸ hi
  obtain ⟨j,aj,eq⟩ := ha.2 i bound
  obtain ⟨k,bk,e⟩ := hb.2 i bound
  have ja := (association p s t u hp hu ok valid j i).mp aj
  have kb := (association p s t u hp hu ok valid k i).mp bk
  have same := Nat.le_antisymm (kb.2.2 j ja.1 ja.2.1) (ja.2.2 k kb.1 kb.2.1)
  subst k
  exact Option.some.inj (by rw [← List.getElem?_eq_getElem hi,← List.getElem?_eq_getElem hj,eq,e])

/-- Every sample comes from the same write as in the hold model. -/
theorem observed (p : Plan) (s : Stream) (t u : Int) (hp : Sound p) (hu : 0 ≤ u)
    (ok : Protects p t u) (valid : Valid p s t u) (old : α) (xs : List α) (bs : List Bool)
    (len : bs.length = xs.length) (mask : Mask s bs) :
    Observed p s (old :: xs) (old :: seen old xs bs) := by
  refine ⟨by simp [size old xs bs len], ?_⟩
  have link := association p s t u hp hu ok valid
  intro i
  induction i with
  | zero =>
    intro _
    exact ⟨0,(link 0 0).mpr ⟨mask.1,by omega,fun _ _ h => h⟩,rfl⟩
  | succ i ih =>
    intro h
    have short : i < xs.length := by simpa using h
    have delivered := mask.2 i (by omega)
    rw [step old xs bs i len short]
    split
    · next yes =>
      exact ⟨i+1,(link _ _).mpr ⟨delivered.mpr yes,by omega,fun _ _ a => a⟩,rfl⟩
    · next no =>
      obtain ⟨j,sel,eq⟩ := ih (by simp; omega)
      obtain ⟨sent,before,last⟩ := (link j i).mp sel
      refine ⟨j,(link _ _).mpr ⟨sent,by omega,?_⟩,eq⟩
      intro k hk hk'
      have different : k ≠ i+1 := fun e => no (delivered.mp (e ▸ hk))
      exact last k hk (by omega)

theorem writes (f : α → β) (old : α) (xs : List α) (bs : List Bool) :
    seen (f old) (xs.map f) bs = (seen old xs bs).map f := by
  induction xs generalizing old bs with
  | nil => rfl
  | cons x xs ih =>
    cases bs with
    | nil => rfl
    | cons b bs => cases b <;> simp [seen,ih]

theorem projected (p : Plan) (s : Stream) (t u : Int) (hp : Sound p) (hu : 0 ≤ u)
    (ok : Protects p t u) (valid : Valid p s t u) (f : α → β)
    (old : α) (xs : List α) (bs : List Bool) (ys : List β)
    (len : bs.length = xs.length) (mask : Mask s bs) :
    Observed p s ((old::xs).map f) ys ↔ ys = (old :: seen old xs bs).map f := by
  have a := observed p s t u hp hu ok valid (f old) (xs.map f) bs (by simpa using len) mask
  rw [writes] at a
  exact ⟨fun h => unique p s t u hp hu ok valid _ _ _ h a,fun e => e.symm ▸ a⟩

/-- A witness for every mask. Use admissible endpoint times, including
    for writes that are subsequently erased. -/
def witness (p : Plan) (t : Int) (bs : List Bool) : Stream where
  epoch := 0
  sample k := (k : Int) * (p.period*1000) + p.oldest*1000
  transfer k := (k : Int) * (p.period*1000) + (p.phase+p.response)*1000
  arrival k := (k : Int) * (p.period*1000) + (p.phase+p.response+p.early)*1000
  latch k := (k : Int) * (p.period*1000) + t*1000
  delivered k := k = 0 ∨ bs[k-1]? = some true

theorem realizes (p : Plan) (t u : Int) (hp : Sound p) (hu : 0 ≤ u)
    (sample : p.oldest ≤ p.phase + p.response) (bs : List Bool) :
    Valid p (witness p t bs) t u ∧ Mask (witness p t bs) bs := by
  constructor
  · intro k
    unfold Sound at hp
    simp only [Transfer,base,witness]
    omega
  · simp [Mask,witness]

theorem record (s : Stream) (initial : s.delivered 0) (n : Nat) :
    ∃ bs, bs.length = n ∧ Mask s bs := by
  classical
  refine ⟨List.ofFn (fun k : Fin n => decide (s.delivered (k.val+1))),by simp,initial,?_⟩
  intro i hi
  simp at hi
  simp [List.getElem?_ofFn,hi]

def Possible (p : Plan) (t u : Int) (xs ys : List β) : Prop :=
  ∃ s, Valid p s t u ∧ s.delivered 0 ∧ Observed p s xs ys

def presentation (f : α → β) (h : History α) := (values h).reverse.map f

theorem different (f : α → β) (hf : ∀ a b, f a = f b → a = b) (h k : History α)
    (eq : presentation f h = presentation f k) : h = k := by
  have preserve (a b : List α) (e : a.map f = b.map f) : a = b := by
    induction a generalizing b with
    | nil => simpa using e.symm
    | cons x a ih =>
      cases b with
      | nil => simp at e
      | cons y b =>
        obtain ⟨head,tail⟩ := List.cons.inj e
        rw [hf _ _ head,ih b tail]
  exact inj (List.reverse_inj.mp (preserve _ _ eq))

variable [DecidableEq α]

def catalog (f : α → β) (old : α) (xs : List α) :=
  (ClockwingLabels.all old xs).map (presentation f)

theorem distinct (f : α → β) (hf : ∀ a b, f a = f b → a = b) (old : α) (xs : List α) :
    (catalog f old xs).Nodup := by
  unfold catalog List.Nodup
  rw [List.pairwise_map]
  exact List.Pairwise.imp (fun h eq => h (different f hf _ _ eq)) (no_duplicates old xs)

/-- Includes the known first sample. The catalog is sound and complete
    for the physical timing model. No actuator physics enter the model. -/
theorem attainable (p : Plan) (t u : Int) (hp : Sound p) (hu : 0 ≤ u) (ok : Protects p t u)
    (sample : p.oldest ≤ p.phase + p.response) (f : α → β)
    (old : α) (xs : List α) (ys : List β) :
    Possible p t u ((old::xs).map f) ys ↔ ys ∈ catalog f old xs := by
  rw [catalog,List.mem_map]
  constructor
  · rintro ⟨s,valid,initial,reading⟩
    obtain ⟨bs,len,mask⟩ := record s initial xs.length
    have e := (projected p s t u hp hu ok valid f old xs bs ys len mask).mp reading
    obtain ⟨a,l,h⟩ : ∃ a l, (seen old xs bs).reverse ++ [old] = a :: l := by
      cases (seen old xs bs).reverse with
      | nil => exact ⟨old,[],rfl⟩
      | cons y ys => exact ⟨y,ys ++ [old],rfl⟩
    have eq : values (a,l) = (seen old xs bs).reverse ++ [old] := h.symm
    refine ⟨(a,l),(exactly old xs _).mpr ⟨bs,len,eq⟩,?_⟩
    simp [presentation,eq,e]
  · rintro ⟨h,mem,rfl⟩
    obtain ⟨bs,len,eq⟩ := (exactly old xs h).mp mem
    obtain ⟨valid,mask⟩ := realizes p t u hp hu sample bs
    refine ⟨witness p t bs,valid,mask.1,?_⟩
    apply (projected p _ t u hp hu ok valid f old xs bs _ len mask).mpr
    simp [presentation,eq]

#print axioms observed
#print axioms projected
#print axioms realizes
#print axioms distinct
#print axioms attainable

/-- Counting histories is different from minimizing the number of
    undetermined delivery decisions under a distribution. For this
    three-slot example a lost frame has weight 9 and a delivery 1.
    Each compatible trace has 2^k masks with k undetermined choices. -/
def unknowns (old : α) : List α → List Bool → Nat
  | x :: xs, b :: bs =>
    unknowns (if b then x else old) xs bs + if x = old then 1 else 0
  | _, _ => 0

theorem choices (old : α) (xs : List α) (bs : List Bool) (len : bs.length = xs.length) :
    ways old xs (seen old xs bs) = 2 ^ unknowns old xs bs := by
  induction xs generalizing old bs with
  | nil => simp [seen,ways,unknowns]
  | cons x xs ih =>
    cases bs with
    | nil => simp at len
    | cons b bs =>
      have h := fun a => ih a bs (by simpa using len)
      by_cases e : x = old
      · subst x
        cases b <;> simp [seen,ways,h,unknowns,Nat.pow_succ,Nat.mul_comm]
      · cases b <;> simp [seen,ways,e,Ne.symm e,h,unknowns]

#print axioms choices

def weighted (xs : List Bool) : Nat :=
  let bits := [false,true]
  let masks := bits.flatMap fun i => bits.flatMap fun j => bits.map fun k => [i,j,k]
  (masks.map fun bs =>
    9^(bs.count false) * unknowns false xs bs).sum

theorem tradeoff :
    (ClockwingLabels.all false [true,false,true]).length = 5 ∧
    (ClockwingLabels.all false [true,true,true]).length = 4 ∧
    weighted [true,false,true] = 990 ∧ weighted [true,true,true] = 290 := by
  decide

#print axioms tradeoff
end ClockwingObservation
