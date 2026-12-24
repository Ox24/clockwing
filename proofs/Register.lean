/- One completed write per slot at most. A receiver samples one register
   once per event. No extra arrivals, reordering or independent overrides. -/
import Std
namespace ClockwingRegister

variable {α : Type} [DecidableEq α]

/-- true means the write arrived. On loss, hold the old register. -/
def seen (old : α) : List α → List Bool → List α
  | x :: xs, b :: bs =>
    let value := if b then x else old
    value :: seen value xs bs
  | _, _ => []

/-- A repeated value admits two delivery choices. A change must arrive. -/
def silent (old : α) : List α → List (List Bool)
  | [] => [[]]
  | x :: xs =>
    let tail := silent x xs
    let delivered := tail.map (true :: ·)
    if x = old then delivered ++ tail.map (false :: ·) else delivered

def repeats (old : α) : List α → Nat
  | [] => 0
  | x :: xs => repeats x xs + if x = old then 1 else 0

/-- The enumeration includes all and only masks consistent with the
    complete expected output stream. -/
theorem characterize (old : α) (xs : List α) (bs : List Bool) :
    bs ∈ silent old xs ↔ bs.length = xs.length ∧ seen old xs bs = xs := by
  induction xs generalizing old bs with
  | nil => cases bs <;> simp [silent,seen]
  | cons x xs ih =>
    cases bs with
    | nil => by_cases e : x = old <;> simp [silent,e]
    | cons b bs =>
      by_cases e : x = old
      · subst old
        cases b <;> simp [silent, seen, ih]
      · have rev : old ≠ x := Ne.symm e
        cases b <;> simp [silent, seen, e, rev, ih]

theorem unique_entries (old : α) (xs : List α) :
    (silent old xs).Nodup := by
  induction xs generalizing old with
  | nil => simp [silent]
  | cons x xs ih =>
    have extend (b : Bool) : ((silent x xs).map (b :: ·)).Nodup := by
      unfold List.Nodup
      rw [List.pairwise_map]
      simpa using ih x
    by_cases e : x = old
    · subst old
      simp only [silent, ↓reduceIte]
      unfold List.Nodup
      rw [List.pairwise_append]
      refine ⟨extend true, extend false, ?_⟩
      intro a ha b hb
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
      simp
    · simpa only [silent,e,↓reduceIte] using extend true

theorem count (old : α) (xs : List α) :
    (silent old xs).length = 2 ^ repeats old xs := by
  induction xs generalizing old with
  | nil => simp [silent,repeats]
  | cons x xs ih =>
    by_cases e : x = old
    · subst old
      simp [silent,repeats,ih,Nat.pow_succ,Nat.mul_two]
    · simp [silent,repeats,e,ih]

/-- Mark the command atomically with the opposite of the previous bit,
    regardless of the command, including a fallback. -/
def mark (prior : Bool) : List α → List (α × Bool)
  | [] => []
  | x :: xs => (x,!prior) :: mark (!prior) xs

theorem no_repeats (old : α) (prior : Bool) (xs : List α) :
    repeats (old, prior) (mark prior xs) = 0 := by
  induction xs generalizing old prior with
  | nil => rfl
  | cons x xs ih =>
    rw [mark,repeats,ih]
    cases prior <;> simp

omit [DecidableEq α] in
theorem detects (old : α) (prior : Bool) (xs : List α) (bs : List Bool)
    (len : bs.length = xs.length) :
    seen (old,prior) (mark prior xs) bs = mark prior xs ↔ bs = List.replicate xs.length true := by
  induction xs generalizing old prior bs with
  | nil => cases bs <;> simp_all [seen,mark]
  | cons x xs ih =>
    cases bs with
    | nil => simp at len
    | cons b bs =>
      have h : bs.length = xs.length := by simpa using len
      cases b
      · cases prior <;> simp [seen,mark,List.replicate_succ]
      · simp only [mark, seen, ↓reduceIte, List.length_cons,List.replicate_succ,List.cons.injEq,
                   true_and]
        exact ih x (!prior) bs h

theorem parity (k : Nat) :
    decide ((k+1)%2 = 1) = !(decide (k%2 = 1)) := by
  by_cases a : k%2=1
  · have b : (k+1)%2 ≠ 1 := by omega
    simp [a,b]
  · have b : (k+1)%2 = 1 := by omega
    simp [a,b]

/-- A single isolated read can still agree after two consecutive losses. -/
theorem alias_two : seen (false,false) (mark false [true,false]) [false,false] =
    [(false,false),(false,false)] ∧ (mark false [true,false]).getLast? = some (false,false) := by
  decide

/-- Reconstruct every delivery history compatible with an arbitrary
    observation. An impossible reading, or mismatched length, gives none. -/
def decode (old : α) : List α → List α → List (List Bool)
  | [], [] => [[]]
  | x :: xs, y :: ys =>
    let tail := decode y xs ys
    (if x = y then tail.map (true :: ·) else []) ++
    (if old = y then tail.map (false :: ·) else [])
  | _, _ => []

/-- A scalar recurrence avoids materializing exponentially many masks. -/
def ways (old : α) : List α → List α → Nat
  | [], [] => 1
  | x :: xs, y :: ys =>
    ((if x = y then 1 else 0) + (if old = y then 1 else 0)) * ways y xs ys
  | _, _ => 0

theorem decoded (old : α) (xs ys : List α) (bs : List Bool) :
    bs ∈ decode old xs ys ↔ bs.length = xs.length ∧ seen old xs bs = ys := by
  induction xs generalizing old ys bs with
  | nil => cases bs <;> cases ys <;> simp [decode, seen]
  | cons x xs ih =>
    cases ys with
    | nil => cases bs <;> simp [decode,seen]
    | cons y ys =>
      cases bs with
      | nil => by_cases e : x = y <;> by_cases f : old = y <;> simp [decode,e,f]
      | cons b bs =>
        by_cases e : x = y <;> by_cases f : old = y <;> cases b <;>
          simp [decode,seen,e,f,ih]

theorem unambiguous (old : α) (xs ys : List α) :
    (decode old xs ys).Nodup := by
  induction xs generalizing old ys with
  | nil => cases ys <;> simp [decode]
  | cons x xs ih =>
    cases ys with
    | nil => simp [decode]
    | cons y ys =>
      have extend (b : Bool) : ((decode y xs ys).map (b :: ·)).Nodup := by
        unfold List.Nodup
        rw [List.pairwise_map]
        simpa using ih y ys
      have disjoint : ((decode y xs ys).map (true :: ·) ++
          (decode y xs ys).map (false :: ·)).Nodup := by
        unfold List.Nodup
        rw [List.pairwise_append]
        refine ⟨extend true, extend false, ?_⟩
        intro a ha b hb
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
        simp
      by_cases e : x = y <;> by_cases f : old = y <;>
        simp only [decode,e,f,↓reduceIte,List.nil_append,List.append_nil] <;>
        first | exact disjoint | apply extend | exact List.nodup_nil

theorem multiplicity (old : α) (xs ys : List α) :
    (decode old xs ys).length = ways old xs ys := by
  induction xs generalizing old ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      by_cases e : x = y <;> by_cases f : old = y <;>
        simp [decode,ways,e,f,ih,Nat.two_mul]

theorem expected (old : α) (xs : List α) :
    decode old xs xs = silent old xs := by
  induction xs generalizing old with
  | nil => rfl
  | cons x xs ih =>
    by_cases e : x = old
    · subst old
      simp [decode,silent,ih]
    · simp [decode,silent,ih,e,Ne.symm e]

/-- Reading a modular counter in isolation suffices only inside its horizon.
    Translation by a nonzero lag under the modulus cannot fix a residue. -/
theorem inside (old lag modulus : Nat) (short : lag < modulus) :
    (old + lag) % modulus = old % modulus ↔ lag = 0 := by
  rw [Nat.add_mod, Nat.mod_eq_of_lt short]
  have lt := Nat.mod_lt old (show modulus > 0 by omega)
  by_cases small : old % modulus + lag < modulus
  · rw [Nat.mod_eq_of_lt small]
    omega
  · rw [Nat.mod_eq_sub_mod (show modulus ≤ old % modulus + lag by omega),
        Nat.mod_eq_of_lt (by omega)]
    omega

theorem alias_iff (old lag modulus : Nat) (pos : 0 < modulus) :
    (old + lag) % modulus = old % modulus ↔ lag % modulus = 0 := by
  have h := inside old (lag % modulus) modulus (Nat.mod_lt lag pos)
  simpa only [Nat.add_mod_mod] using h

theorem wrap (old modulus : Nat) : (old + modulus) % modulus = old % modulus :=
  Nat.add_mod_right old modulus

/-- Separating the perfect history is weaker than identifying every
    admissible mask from a sequence of register observations. -/
def Identifies (old : α) (xs : List α) : Prop :=
  ∀ a b, a.length = xs.length → b.length = xs.length →
    seen old xs a = seen old xs b → a = b

omit [DecidableEq α] in
theorem repeated_start (old : α) (xs : List α) (mem : old ∈ xs) :
    ¬ Identifies old xs := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with e|tail
    · subst x
      intro unique
      let rest := List.replicate xs.length true
      have h := unique (true :: rest) (false :: rest) (by simp [rest]) (by simp [rest])
        (by simp [seen])
      simp at h
    · intro unique
      apply ih tail
      intro a b ha hb eq
      have h := unique (false :: a) (false :: b) (by simp [ha]) (by simp [hb])
        (by simp [seen,eq])
      exact (List.cons.inj h).2

omit [DecidableEq α] in
/-- For unrestricted losses on a finite run, recovering the entire mask
    is possible exactly when no pair of issued symbols can coincide,
    including the known initial register. -/
theorem identifies_iff (old : α) (xs : List α) :
    Identifies old xs ↔ (old :: xs).Nodup := by
  induction xs generalizing old with
  | nil =>
    simp [Identifies]
  | cons x xs ih =>
    constructor
    · intro unique
      refine List.nodup_cons.mpr ⟨fun h => repeated_start old (x::xs) h unique, (ih x).mp ?_⟩
      intro a b ha hb eq
      have h := unique (true :: a) (true :: b) (by simp [ha]) (by simp [hb])
        (by simp [seen,eq])
      exact (List.cons.inj h).2
    · intro nd a b ha hb eq
      obtain ⟨ne,dx⟩ := List.nodup_cons.mp nd
      simp only [List.mem_cons,not_or] at ne
      have next := (ih x).mpr dx
      have stay := (ih old).mpr (List.nodup_cons.mpr ⟨ne.2,(List.nodup_cons.mp dx).2⟩)
      cases a with
      | nil => simp at ha
      | cons a as =>
        cases b with
        | nil => simp at hb
        | cons b bs =>
          have ha' : as.length = xs.length := by simpa using ha
          have hb' : bs.length = xs.length := by simpa using hb
          cases a <;> cases b <;> simp [seen,ne.1,Ne.symm ne.1] at eq ⊢
          · exact stay _ _ ha' hb' eq
          · exact next _ _ ha' hb' eq

/-- Spend one available value of the diagnostic field on each occurrence
    of a fixed command. The bound also applies to nonperiodic encodings. -/
theorem capacity (x : α) (items : List (α × Nat)) (tags : List Nat)
    (nd : items.Nodup) (bound : ∀ t, (x,t) ∈ items → t ∈ tags) :
    (items.map Prod.fst).count x ≤ tags.length := by
  induction items generalizing tags with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨y,k⟩ := p
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    by_cases h : y = x
    · subst y
      have hk := bound k (by simp)
      have small := ih (tags.erase k) tail (by
        intro t ht
        have neq : t ≠ k := fun eq => fresh (eq ▸ ht)
        exact (List.mem_erase_of_ne neq).mpr (bound t (List.mem_cons_of_mem _ ht)))
      rw [List.length_erase_of_mem hk] at small
      have nz : tags.length ≠ 0 := by
        intro e
        have z : tags = [] := List.length_eq_zero_iff.mp e
        simp [z] at hk
      simp [List.count_cons]
      omega
    · have small := ih tags tail (fun t ht => bound t (List.mem_cons_of_mem _ ht))
      simpa [List.count_cons,h] using small

/-- Count each command's previous occurrences separately. The bound is
    on a finite run and includes the initial register. -/
def number (counts : α → Nat) : List α → List (α × Nat)
  | [] => []
  | x :: xs => (x,counts x) ::
      number (fun y => counts y + if x = y then 1 else 0) xs

theorem numbered (counts : α → Nat) (xs : List α) :
    (number counts xs).map Prod.fst = xs ∧ (number counts xs).Nodup ∧
    ∀ x t, (x,t) ∈ number counts xs → counts x ≤ t ∧ t < counts x + xs.count x := by
  induction xs generalizing counts with
  | nil => simp [number]
  | cons y ys ih =>
    let more := fun x => counts x + if y = x then 1 else 0
    obtain ⟨mapping,unique,bound⟩ := ih more
    rw [number,List.map_cons,List.nodup_cons]
    refine ⟨congrArg (y :: ·) mapping, ⟨?_,unique⟩, ?_⟩
    · intro present
      have imp := (bound y (counts y) present).1
      simp [more] at imp
      omega
    · intro x t h
      rw [List.count_cons]
      rcases List.mem_cons.mp h with e|tail
      · simp at e
        obtain ⟨rfl,rfl⟩ := e
        simp
      · have result := bound x t tail
        by_cases ey : y = x <;> simp [more,ey] at result ⊢ <;> omega

/-- Tight size of a diagnostic alphabet for identifying every loss. -/
theorem minimal (xs : List α) (q : Nat) :
    (∃ symbols : List (α × Nat), symbols.map Prod.fst = xs ∧ symbols.Nodup ∧
      ∀ x t, (x,t) ∈ symbols → t < q) ↔ ∀ x, xs.count x ≤ q := by
  constructor
  · rintro ⟨symbols,rfl,nd,bound⟩ x
    simpa using capacity x symbols (List.range q) nd
      (fun t ht => List.mem_range.mpr (bound x t ht))
  · intro limit
    obtain ⟨a,b,c⟩ := numbered (fun _ => 0) xs
    refine ⟨_,a,b,?_⟩
    intro x t ht
    have result := (c x t ht).2
    simpa using Nat.lt_of_lt_of_le result (Nat.add_le_add_left (limit x) 0)

def run := [false,true,true,true,false,false,false,true,true,true,false,false]

theorem twelve : run.length = 12 ∧ repeats false run = 8 ∧
    (silent false run).length = 256 ∧ (silent (false,false) (mark false run)).length = 1 := by
  rw [count,count,no_repeats]
  decide

/-- The example admits a seven-symbol diagnostic field, and no smaller
    field can identify all masks using the same two commands. -/
theorem seven (q : Nat) :
    (∃ start : Bool × Nat, ∃ rest : List (Bool × Nat),
      (start :: rest).map Prod.fst = false :: run ∧ Identifies start rest ∧
      ∀ x t, (x,t) ∈ (start :: rest) → t < q) ↔ 7 ≤ q := by
  simp only [identifies_iff]
  have equivalence := minimal (false :: run) q
  have limit : (∀ x, (false :: run).count x ≤ q) ↔ 7 ≤ q := by
    constructor
    · intro h
      exact h false
    · intro h x
      cases x
      · exact h
      · change 6 ≤ q
        omega
  rw [←limit,←equivalence]
  constructor
  · rintro ⟨start,rest,h⟩
    exact ⟨start :: rest,h⟩
  · rintro ⟨xs,h⟩
    cases xs with
    | nil => simp at h
    | cons x xs => exact ⟨x,xs,h⟩

#print axioms characterize
#print axioms unique_entries
#print axioms count
#print axioms no_repeats
#print axioms detects
#print axioms parity
#print axioms alias_two
#print axioms decoded
#print axioms unambiguous
#print axioms multiplicity
#print axioms expected
#print axioms inside
#print axioms alias_iff
#print axioms wrap
#print axioms repeated_start
#print axioms identifies_iff
#print axioms capacity
#print axioms numbered
#print axioms minimal
#print axioms seven
#print axioms twelve
end ClockwingRegister
