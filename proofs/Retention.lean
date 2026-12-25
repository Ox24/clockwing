/- A history bound is a relational property. Prove that the actual
   mathematical result fields agree after a common suffix, even for
   different prior states. Admission, fault codes and successor state
   are not observations in this claim. -/
import Library
set_option autoImplicit false

namespace ClockwingHorizon
open ClockwingIR ClockwingContract ClockwingLower.Logic
open ClockwingFront.Functions

def Agree (ks : Known) (a b : Values) := ∀ i, ks i = true → a i = b i

private theorem equal_operands (op : Binary) (x y : Int) (ok : cancels op = true) :
    calculate op x x = calculate op y y := by
  cases op <;> simp [cancels] at ok <;> simp [calculate]

private theorem fixed_value {old r : Known} {left right x y : Values}
    (a : Values) (op : Instr) (cells : Agree old left right) (regs : Agree r x y)
    (ok : fixed old r op = true) :
    value a left x op = value a right y op := by
  cases op <;> simp only [fixed, Bool.and_eq_true, value] at ok ⊢
  case old k _ _ _ => exact cells k ok
  case binary op i j =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ok
    rcases ok with ⟨rfl,used⟩ | ⟨h,k⟩
    · exact equal_operands op _ _ used
    · rw [regs i h, regs j k]
  case select c i j => rw [regs c ok.1.1, regs i ok.1.2, regs j ok.2]
  case inv i => rw [regs i ok]
  all_goals exact regs _ ok

def readFlag (pc : Nat) (rs : List Bool) : Known := fun i => rs.getD (pc-1-i) false

def Matched (flags : List Bool) (x y : List Int) : Prop :=
  ∀ k, flags.getD k false = true → x.getD k 0 = y.getD k 0

private theorem cons_match {flags : List Bool} {x y : List Int} {flag : Bool} {a b : Int}
    (tail : Matched flags x y) (head : flag = true → a = b) :
    Matched (flag :: flags) (a :: x) (b :: y) := by
  intro i
  cases i with
  | zero => simpa [List.getD] using head
  | succ i => simpa [List.getD] using tail i

private theorem update_agree {next : Known} {s t : Values}
    {flag : Bool} {a b : Int} (k : Nat)
    (cells : Agree next s t) (head : flag = true → a = b) :
    Agree (fun j => if j = k then flag else next j)
      (fun j => if j = k then a else s j) (fun j => if j = k then b else t j) := by
  intro j
  by_cases same : j = k
  · simpa [same] using head
  · simpa [same] using cells j

/-- The flags cover both the staged state and every write of a result.
    The code list includes both branches, even if a predicate is constant. -/
private theorem sound (old next : Known) (a l r s t left right : Values)
    (pc : Nat) (flags : List Bool) (x y : List Int) (code : List Instr)
    (cells : Agree old l r) (staged : Agree next s t)
    (regs : Matched flags x y)
    (lx : ∀ i ≥ pc, left i = actual a l pc x code i)
    (ry : ∀ i ≥ pc, right i = actual a r pc y code i) :
    Agree (propagate old next pc flags code).1
      (commit s (collect true left pc code)) (commit t (collect true right pc code)) ∧
    ((propagate old next pc flags code).2 = true →
      collect false left pc code = collect false right pc code) := by
  induction code generalizing next s t pc flags x y with
  | nil => exact ⟨staged,fun _ => rfl⟩
  | cons op os ih =>
    let flag := fixed old (readFlag pc flags) op
    let u := value a l (readReg pc x) op
    let v := value a r (readReg pc y) op
    have hu : left pc = u := by rw [lx pc (Nat.le_refl pc)]; simp [actual,u]
    have hv : right pc = v := by rw [ry pc (Nat.le_refl pc)]; simp [actual,v]
    have eq : flag = true → u = v :=
      fixed_value a op cells (fun i => regs (pc-1-i))
    have same : flag = true → left pc = right pc := fun b => hu.trans ((eq b).trans hv.symm)
    have restX : ∀ i ≥ pc+1, left i = actual a l (pc+1) (u::x) os i := by
      intro i later
      rw [lx i (by omega)]
      simp only [actual,if_neg (show i ≠ pc by omega),u]
    have restY : ∀ i ≥ pc+1, right i = actual a r (pc+1) (v::y) os i := by
      intro i later
      rw [ry i (by omega)]
      simp only [actual,if_neg (show i ≠ pc by omega),v]
    have tail := fun ns ls rs good =>
      ih ns ls rs (pc+1) (flag::flags) (u::x) (v::y) good (cons_match regs eq) restX restY
    have unchanged := tail next s t staged
    cases op with
    | next k i lo hi =>
      have written := tail _ _ _ (update_agree k staged same)
      simpa only [propagate, save, publishes, collect, Bool.true_and, if_true,
        Bool.false_eq_true, if_false, commit, List.foldl_cons, flag, readFlag] using written
    | write k i lo hi bit fallback =>
      constructor
      · exact unchanged.1
      · intro all
        have both := Bool.and_eq_true _ _ |>.mp all
        simp only [collect, Bool.false_eq_true, if_false]
        rw [same both.1, unchanged.2 both.2]
    | _ => exact unchanged

theorem invocation (code : List Instr) (old : Known) (a l r : Values)
    (cells : Agree old l r) :
    Agree (step code old).1 (commit l (updates code a l)) (commit r (updates code a r)) ∧
    ((step code old).2 = true → returned code a l = returned code a r) := by
  apply sound old old a l r l r _ _ 0 [] [] [] code cells cells
  · intro k; simp [List.getD]
  · intros; rfl
  · intros; rfl

/-- With the indicated agreement on entry, an identical input suffix
    determines the complete last result, including every packed field. -/
private theorem window (code : List Instr) (a : Values) (xs : List Values)
    (ks : Known) {l r l' r' : Values} {ys zs : List Assignments}
    (cells : Agree ks l r)
    (out : (step code (advance code xs.length ks)).2 = true)
    (left : Completed code l (xs ++ [a]) ys l')
    (right : Completed code r (xs ++ [a]) zs r') :
    ys.getLast? = zs.getLast? := by
  induction xs generalizing ks l r ys zs with
  | nil =>
    cases left with
    | call _ _ tail =>
      cases tail
      cases right with
      | call _ _ rest =>
        cases rest
        exact congrArg some ((invocation code ks a l r cells).2 out)
  | cons x xs ih =>
    cases left with
    | call _ _ tail =>
      cases right with
      | call _ _ rest =>
        have eq := ih _ (invocation code ks x l r cells).1 out tail rest
        have nonempty : ∀ {s w : Values} {ps : List Assignments},
            Completed code s (xs ++ [a]) ps w → ps ≠ [] := by
          intro s w ps h e
          subst ps
          have inv : ∀ {us : List Values}, Completed code s us [] w → us = [] := by
            intro us run; cases run; rfl
          simpa using inv h
        have skip {ys : List Assignments} (ne : ys ≠ []) (z : Assignments) :
            (z::ys).getLast? = ys.getLast? := by
          cases ys
          · contradiction
          · rfl
        rw [skip (nonempty tail), skip (nonempty rest)]
        exact eq

def Forgets (code : List Instr) (n : Nat) : Prop :=
  ∀ (a : Values) (xs : List Values) (l r l' r' : Values) (ys zs : List Assignments),
    xs.length = n → Completed code l (xs ++ [a]) ys l' → Completed code r (xs ++ [a]) zs r' →
    ys.getLast? = zs.getLast?

theorem forgets (code : List Instr) (n : Nat) (ok : accepts n code = true) :
    Forgets code n := by
  intro a xs l r l' r' ys zs size left right
  subst n
  exact window code a xs unknown (fun _ h => by contradiction)
    (Bool.and_eq_true _ _ |>.mp ok).2 left right

/-- Tie the relational statement to the history clause actually selected
    by the independent source reader, including size instantiation. -/
theorem declared {doc : ClockwingFront.Functions.Module} {h : ClockwingFront.Header}
    {v : Data} {i : ClockwingFront.Image} {n : Nat}
    (read : elaborate doc h v = some i) (clause : historyOf doc h = some n) :
    Forgets i.code n := by
  unfold elaborate at read
  have bindSome : ∀ {α β} {x : Option α} {f : α → Option β} {y : β},
      (x >>= f) = some y → ∃ t, x = some t ∧ f t = some y := by
    intro α β x f y
    cases x <;> simp
  obtain ⟨⟨_,_⟩,_,result⟩ := bindSome read
  dsimp only at result
  rw [clause] at result
  split at result
  · rename_i ok
    cases result
    exact forgets _ n ok
  · contradiction

open ClockwingFront

private theorem bindSome {α β} {x : Option α} {f : α → Option β} {y : β} :
    (x >>= f) = some y ↔ ∃ t, x = some t ∧ f t = some y := by
  cases x <;> simp

private theorem mapped {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) {y : β} (mem : y ∈ ys) : ∃ x ∈ xs, f x = some y := by
  induction xs generalizing ys with
  | nil =>
    change some [] = some ys at h
    cases h
    contradiction
  | cons a xs ih =>
    rw [List.mapM_cons,bindSome] at h
    obtain ⟨b,hb,h⟩ := h
    rw [bindSome] at h
    obtain ⟨bs,hs,e⟩ := h
    change some (b :: bs) = some ys at e
    cases e
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨a,List.mem_cons_self,hb⟩
    · obtain ⟨v,hv,eq⟩ := ih hs tail
      exact ⟨v,List.mem_cons_of_mem _ hv,eq⟩

def Respects (doc : Functions.Module) (i : Image) : Prop :=
  ∀ n, historyOf doc i.header = some n → Forgets i.code n

private theorem result {doc : Functions.Module} {h : Header} {v : Data} {i : Image}
    (built : Functions.elaborate doc h v = some i) : Respects doc i := by
  have name : i.header = h := by
    rw [Functions.elaborate,bindSome] at built
    obtain ⟨⟨_,_⟩,_,built⟩ := built
    dsimp only at built
    split at built
    · cases built; rfl
    · contradiction
  intro n clause
  rw [name] at clause
  exact declared built clause

/-- The same images are covered by the new relation and by the ordinary
    library claim. This includes every private helper and every size. -/
def Certified (source : List Nat) : Prop :=
  ∃ doc entry images,
    document source = some (doc,entry) ∧ units source = some images ∧ images ≠ [] ∧
    ∀ i ∈ images, Sound i ∧ Respects doc i

theorem certified {source : List Nat} (valid : Checked source) : Certified source := by
  obtain ⟨images,h,ne,all⟩ := valid
  have linked := h
  rw [units,bindSome] at linked
  obtain ⟨⟨doc,entry⟩,parsed,linked⟩ := linked
  refine ⟨doc,entry,images,parsed,h,ne,fun i mem => ⟨all i mem,?_⟩⟩
  cases entry with
  | none =>
    simp only [pure_bind] at linked
    obtain ⟨_,_,ok⟩ := mapped linked mem
    simp only [bindSome] at ok
    obtain ⟨_,_,image⟩ := ok
    exact result image
  | some pair =>
    rcases pair with ⟨header,fallback⟩
    simp only [bind_pure,bindSome] at linked
    obtain ⟨_,_,todo⟩ := linked
    obtain ⟨_,_,ok⟩ := mapped todo mem
    split at ok
    · exact result ok
    · simp only [pure_bind,bindSome] at ok
      obtain ⟨_,_,image⟩ := ok
      exact result image

#print axioms certified
#print axioms invocation
#print axioms forgets
#print axioms declared
end ClockwingHorizon
