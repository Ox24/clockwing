/- Count distinct histories when a single latched register either takes
   the current symbol or retains its previous value. The observer knows
   the initial symbol and all attempted commands. No feedback, reordering,
   mid-run reset, corruption, missing samples or third writer. -/
import Register

namespace ClockwingLabels
open ClockwingRegister

abbrev History (σ : Type) := σ × List σ
abbrev Histories (σ : Type) := List (History σ)
variable {σ : Type} [DecidableEq σ]

/-- The nonempty register history, newest first. -/
def values (p : History σ) := p.1 :: p.2
def push (x : σ) (p : History σ) : History σ := (x,values p)
def keep (p : History σ) := push p.1 p
def other (x : σ) (l : Histories σ) := l.filter (fun p => decide (p.1 ≠ x))

/-- Include the hold branch only when its visible value differs. -/
def extend (l : Histories σ) (x : σ) : Histories σ :=
  l.map (push x) ++ (other x l).map keep

def all (old : σ) (xs : List σ) : Histories σ := xs.foldl extend [(old,[])]

omit [DecidableEq σ] in
theorem inj {p r : History σ} (eq : values p = values r) : p = r := by
  cases p
  cases r
  simpa [values] using eq

theorem member (l : Histories σ) (x : σ) (t : History σ) :
    t ∈ extend l x ↔ ∃ p ∈ l, ∃ b : Bool, push (if b then x else p.1) p = t := by
  simp only [extend, List.mem_append, List.mem_map, other,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro (⟨p,h,e⟩|⟨p,⟨h,_⟩,e⟩)
    · exact ⟨p,h,true,e⟩
    · exact ⟨p,h,false,e⟩
  · rintro ⟨p,h,b,rfl⟩
    cases b
    · by_cases eq : p.1 = x
      · exact Or.inl ⟨p,h,by simp [eq]⟩
      · exact Or.inr ⟨p,⟨h,eq⟩,rfl⟩
    · exact Or.inl ⟨p,h,rfl⟩

theorem reachable (l : Histories σ) (xs : List σ) (t : History σ) :
    t ∈ xs.foldl extend l ↔ ∃ p ∈ l, ∃ bs : List Bool, bs.length = xs.length ∧
      values t = (seen p.1 xs bs).reverse ++ values p := by
  induction xs generalizing l with
  | nil =>
    constructor
    · intro h
      exact ⟨t,h,[],rfl,rfl⟩
    · rintro ⟨p,h,bs,len,eq⟩
      have empty : bs = [] := List.length_eq_zero_iff.mp len
      have e : t = p := inj (by simpa [empty,seen] using eq)
      exact e.symm ▸ h
  | cons x xs ih =>
    rw [List.foldl_cons,ih]
    constructor
    · rintro ⟨q,h,bs,len,eq⟩
      obtain ⟨p,hp,b,rfl⟩ := (member l x q).mp h
      refine ⟨p,hp,b::bs,by simp [len],?_⟩
      simpa [seen,push,values] using eq
    · rintro ⟨p,h,bs,len,eq⟩
      cases bs with
      | nil => simp at len
      | cons b bs =>
        refine ⟨push (if b then x else p.1) p,(member _ _ _).mpr ⟨p,h,b,rfl⟩,
                bs,by simpa using len,?_⟩
        simpa [seen,push,values] using eq

theorem exactly (old : σ) (xs : List σ) (t : History σ) :
    t ∈ all old xs ↔ ∃ bs : List Bool, bs.length = xs.length ∧
      values t = (seen old xs bs).reverse ++ [old] := by
  simp only [all,reachable,List.mem_singleton,exists_eq_left,values]

theorem fresh (l : Histories σ) (x : σ) (h : l.Nodup) : (extend l x).Nodup := by
  have sub : (other x l).Nodup := List.Nodup.sublist (List.filter_sublist) h
  unfold extend List.Nodup
  rw [List.pairwise_append,List.pairwise_map,List.pairwise_map]
  refine ⟨List.Pairwise.imp ?_ h,List.Pairwise.imp ?_ sub,?_⟩
  · intro a b ne eq
    exact ne (inj (congrArg Prod.snd eq))
  · intro a b ne eq
    exact ne (inj (congrArg Prod.snd eq))
  · intro a ha b hb eq
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
    have ne := of_decide_eq_true (List.mem_filter.mp hq).2
    exact ne (congrArg Prod.fst eq.symm)

theorem no_duplicates (old : σ) (xs : List σ) : (all old xs).Nodup := by
  have preserve (l : Histories σ) (h : l.Nodup) : (xs.foldl extend l).Nodup := by
    induction xs generalizing l with
    | nil => exact h
    | cons x xs ih => exact ih _ (fresh _ x h)
  exact preserve _ (by simp)

/-- Number of prefixes that will split into two choices when x is issued. -/
def room (l : Histories σ) (x : σ) := (other x l).length

theorem length_step (l : Histories σ) (x : σ) :
    (extend l x).length = l.length + room l x := by simp [extend,room]

theorem room_step (l : Histories σ) (x y : σ) :
    room (extend l x) y = room l y + if y = x then 0 else room l x := by
  induction l with
  | nil => simp [room,other,extend]
  | cons p l ih =>
    simp only [room,extend,other,List.map_cons,List.filter_cons,List.filter_append,
               List.length_append,List.length_cons] at *
    by_cases h : p.1 = x <;> by_cases k : p.1 = y <;> by_cases e : y = x <;>
      simp [push,keep,h,k,e,Ne.symm, List.filter_cons] at * <;> omega

def swap (a b x : σ) : σ := if x = a then b else if x = b then a else x

theorem swap_twice (a b x : σ) : swap a b (swap a b x) = x := by
  by_cases e : x = a <;> by_cases f : x = b <;> simp [swap,e,f] at * <;>
    split <;> simp_all

variable {α β : Type} [DecidableEq α] [DecidableEq β]

theorem same (a b x : α × β) (eq : a.1 = b.1) : (swap a b x).1 = x.1 := by
  unfold swap
  split
  · subst x
    exact eq.symm
  · split
    · subst x
      exact eq
    · rfl

/-- Assign each competing label an equally good or better label for
    the same command. Labels for unrelated commands cannot be traded. -/
def Dominates (l r : Histories (α × β)) : Prop :=
  r.length ≤ l.length ∧ ∃ f : α × β → α × β,
    (∀ x y, f x = f y → x = y) ∧ (∀ x, (f x).1 = x.1) ∧
    ∀ x, room r x ≤ room l (f x)

theorem initial (g c : α × β) (cmd : g.1 = c.1) :
    Dominates [(g,[])] [(c,[])] := by
  refine ⟨Nat.le_refl _,swap c g,?_,fun x => same _ _ x cmd.symm,?_⟩
  · intro x y h
    simpa [swap_twice] using congrArg (swap c g) h
  · intro x
    by_cases h : x = c
    · subst x
      simp [room,other]
    · have h' : swap c g x ≠ g := by
        intro e
        have e' : swap c g x = swap c g c := by simpa [swap] using e
        exact h (by simpa [swap_twice] using congrArg (swap c g) e')
      simp [room,other,Ne.symm h', Ne.symm h]

def Best (l : Histories (α × β)) (g : α × β) : Prop :=
  ∀ a : α × β, a.1 = g.1 → room l a ≤ room l g

/-- A single label exchange suffices. If the competitor uses c and our
    best label is g, pair c with g. Its former partner takes the only
    other displaced place. All other comparisons gain the same margin. -/
theorem advance (l r : Histories (α × β)) (g c : α × β) (cmd : g.1 = c.1)
    (dom : Dominates l r) (pick : Best l g) :
    Dominates (extend l g) (extend r c) := by
  obtain ⟨size,f,injf,pres,m⟩ := dom
  have within : (f c).1 = g.1 := (pres c).trans cmd.symm
  have more := Nat.le_trans (m c) (pick (f c) within)
  refine ⟨by rw [length_step,length_step]; omega,fun x => swap (f c) g (f x),?_,?_,?_⟩
  · intro x y h
    apply injf
    simpa [swap_twice] using congrArg (swap (f c) g) h
  · intro x
    exact (same _ _ _ within).trans (pres x)
  · intro x
    have hx := m x
    have hc := m c
    dsimp only
    rw [room_step,room_step]
    by_cases e : x = c
    · subst x
      simpa [swap] using more
    · have ne : f x ≠ f c := fun eq => e (injf _ _ eq)
      by_cases target : f x = g
      · have diff : f c ≠ g := fun eq => ne (target.trans eq.symm)
        rw [target] at hx
        simp [swap,ne,e,target,diff,Ne.symm diff]
        omega
      · simp [swap,ne,e,target]
        omega

variable {q : Nat}
abbrev Bank (α : Type) (q : Nat) := Histories (α × Fin q)

def tag (hq : 0 < q) (n : Nat) : Fin q := ⟨n % q,Nat.mod_lt _ hq⟩
def tick (n : α → Nat) (x y : α) := n y + if x = y then 1 else 0

def Sorted (hq : 0 < q) (l : Bank α q) (n : α → Nat) : Prop :=
  ∀ y i j, i ≤ j → j < q →
    room l (y,tag hq (n y + j)) ≤ room l (y,tag hq (n y + i))

/-- The order visits every possible label once in a rotation. -/
theorem rotation (hq : 0 < q) (n : Nat) (t : Fin q) : ∃ j < q, tag hq (n + j) = t := by
  have bound := Nat.mod_lt n hq
  have ht := t.isLt
  by_cases e : n % q ≤ t.val
  · refine ⟨t.val - n%q, by omega, Fin.ext ?_⟩
    change (n + (t.val - n%q)) % q = t.val
    rw [←Nat.mod_add_mod, Nat.add_sub_of_le e, Nat.mod_eq_of_lt ht]
  · refine ⟨t.val + q - n%q, by omega, Fin.ext ?_⟩
    change (n + (t.val + q - n%q)) % q = t.val
    rw [←Nat.mod_add_mod, Nat.add_sub_of_le (by omega),Nat.add_mod_right,Nat.mod_eq_of_lt ht]

theorem maximum (hq : 0 < q) (l : Bank α q) (n : α → Nat)
    (sorted : Sorted hq l n) (x : α) : Best l (x,tag hq (n x)) := by
  rintro ⟨y,t⟩ rfl
  obtain ⟨k,hk,eq⟩ := rotation hq (n y) t
  simpa [eq] using sorted y 0 k (Nat.zero_le _) hk

theorem once (hq : 0 < q) (n i : Nat) (h : i < q) :
    tag hq (n + 1 + i) = tag hq n ↔ i+1 = q := by
  rw [show n + 1 + i = n + (i+1) by omega]
  by_cases e : i+1 = q
  · simp [e,tag,Nat.add_mod_right]
  · have ne := inside n (i+1) q (by omega)
    simp [tag,ne,e]

theorem rotated (hq : 0 < q) (l : Bank α q) (n : α → Nat) (x : α)
    (sorted : Sorted hq l n) :
    Sorted hq (extend l (x,tag hq (n x))) (tick n x) := by
  intro y i j e bound
  rw [room_step,room_step]
  by_cases he : x = y
  · subst y
    have ib : i < q := by omega
    by_cases hj : j+1 = q
    · have eq := (once hq (n x) j bound).mpr hj
      by_cases hi : i+1 = q
      · rw [show i=j by omega]
        exact Nat.le_refl _
      · simp [tick,eq,(once hq (n x) i ib),hi]
    · have hi : i+1 ≠ q := by omega
      simp [tick,once hq (n x) j bound,once hq (n x) i ib,hi,hj]
      simpa [Nat.add_assoc,Nat.add_comm 1] using sorted x (i+1) (j+1) (by omega) (by omega)
  · simpa [tick,he,Ne.symm he] using sorted y i j e bound

theorem first_sorted (hq : 0 < q) (x : α) :
    Sorted hq [((x,tag hq 0),[])] (tick (fun _ => 0) x) := by
  intro y i j e bound
  by_cases he : x = y
  · subst y
    have ib : i < q := by omega
    by_cases hi : i+1 = q
    · rw [show i=j by omega]
      exact Nat.le_refl _
    · have diff := Ne.symm (mt (once hq 0 i ib).mp hi)
      simp only [tick, ↓reduceIte, room, other,List.filter_cons]
      simp only [ne_eq,Prod.mk.injEq,true_and,diff,not_false_eq_true,
                 decide_true,↓reduceIte]
      split <;> simp
  · simp [room,other,he]

/-- Number each command independently. Reuse label zero after q uses. -/
def ranked (hq : 0 < q) (n : α → Nat) : List α → List (α × Fin q)
  | [] => []
  | x :: xs => (x,tag hq (n x)) :: ranked hq (tick n x) xs

theorem agrees (hq : 0 < q) (n : α → Nat) (xs : List α) :
    ranked hq n xs = (number n xs).map (fun p => (p.1,tag hq p.2)) := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih => rw [ranked,number,List.map_cons,ih]; rfl

theorem onward (hq : 0 < q) (l r : Bank α q) (n : α → Nat) (zs : List (α × Fin q))
    (sorted : Sorted hq l n) (dom : Dominates l r) :
    Dominates ((ranked hq n (zs.map Prod.fst)).foldl extend l) (zs.foldl extend r) := by
  induction zs generalizing n l r with
  | nil => exact dom
  | cons z zs ih =>
    rw [List.map_cons,ranked,List.foldl_cons,List.foldl_cons]
    exact ih _ _ _ (rotated hq l n z.1 sorted)
        (advance _ _ _ z rfl dom (maximum hq l n sorted z.1))

/-- For any fixed sequence of commands and any finite nonempty diagnostic
    alphabet, number the uses of each command, starting from the known
    initial value. Reduction modulo q maximizes the number of observable
    histories against every fixed labeling of the same commands, even
    one chosen with knowledge of the entire command sequence.

    This concerns an unweighted count. It gives no guarantee of unique
    identification when two issued command/tag pairs coincide. -/
theorem optimal (hq : 0 < q) (old : α × Fin q) (zs : List (α × Fin q)) :
    (all old zs).length ≤
    (all (old.1,tag hq 0)
      (ranked hq (tick (fun _ => 0) old.1) (zs.map Prod.fst))).length :=
  (onward hq _ _ _ zs (first_sorted hq old.1) (initial _ old rfl)).1

#print axioms exactly
#print axioms no_duplicates
#print axioms length_step
#print axioms room_step
#print axioms advance
#print axioms agrees
#print axioms optimal

end ClockwingLabels
