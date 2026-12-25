/- The byte reader uses natural numbers as names. Show that retaining the
   owner and local spelling in the key does not conflate ordinary names,
   module members or size specializations. Then follow the reader's actual
   import and close operations. -/
import Families

set_option autoImplicit false
namespace ClockwingFront.Functions.Interfaces

/-- A word of at most n base-128 bytes, excluding the two separators
    used in qualified names and size indices. This is a superset of
    the nonempty identifiers accepted by the scanner. -/
inductive Spelling : Nat → Nat → Prop
  | start {n} : Spelling n 1
  | more {n k c} : Spelling n k → c < 128 → c ≠ 46 → c ≠ 93 → Spelling (n+1) (128*k+c)

namespace Spelling

theorem word {xs : List Nat} (valid : ∀ c ∈ xs, c < 128 ∧ c ≠ 46 ∧ c ≠ 93)
    {n : Nat} (fits : xs.length ≤ n) : Spelling n (packWord xs) := by
  suffices ∀ {k d : Nat}, Spelling d k →
      Spelling (d + n) (xs.foldl (fun w c => 128*w+c) k) from
    by simpa [packWord] using this (d := 0) .start
  induction xs generalizing n with
  | nil =>
    intro k d h
    induction h with
    | start => exact .start
    | more _ lt dot bracket ih =>
      rw [Nat.succ_add]
      exact .more ih lt dot bracket
  | cons c xs ih =>
    cases n with
    | zero => simp at fits
    | succ n =>
      intro k d h
      obtain ⟨small,dot,bracket⟩ := valid c (by simp)
      rw [show d + (n+1) = (d+1)+n by omega]
      exact ih (fun x mem => valid x (by simp [mem])) (n := n) (by simpa using fits)
        (.more h small dot bracket)

theorem positive {n k : Nat} (h : Spelling n k) : 0 < k := by
  induction h <;> omega

end Spelling

private theorem next (n a : Nat) {k c : Nat} (old : Spelling n k) (lt : c < 128) :
    appendName (n+1) a (128*k+c) = 128 * appendName n a k + c := by
  have pos := old.positive
  rw [appendName,if_neg (by omega),show (128*k+c)/128=k by omega,
      show (128*k+c)%128=c by omega]

private theorem marker (n a : Nat) : appendName n a 1 = a := by
  cases n <;> simp [appendName]

private theorem splitKey {n a b x y : Nat} (p : Spelling n x) (q : Spelling n y)
    (eq : appendName n (128*a+46) x = appendName n (128*b+46) y) :
    a = b ∧ x = y := by
  induction p generalizing y with
  | start =>
    rw [marker] at eq
    cases q with
    | start => rw [marker] at eq; omega
    | more old lt => rw [next _ _ old lt] at eq; omega
  | more old lt _ _ ih =>
    rw [next _ _ old lt] at eq
    cases q with
    | start => rw [marker] at eq; omega
    | more old' lt' =>
      rw [next _ _ old' lt'] at eq
      obtain ⟨_,_⟩ := ih old' (by omega)
      omega

theorem qualify_injective {a b x y : Nat} (p : Spelling 48 x) (q : Spelling 48 y)
    (eq : qualify a x = qualify b y) : a = b ∧ x = y :=
  splitKey p q eq

private theorem dot {n a x y : Nat} (p : Spelling n x) (q : Spelling n y) :
    appendName n (128*a+46) x ≠ y := by
  intro eq
  induction p generalizing y with
  | start => rw [marker] at eq; cases q <;> omega
  | more old lt _ _ ih =>
    rw [next _ _ old lt] at eq
    cases q with
    | start =>
      have gt : ∀ {m k : Nat}, Spelling m k → 0 < appendName m (128*a+46) k := by
        intro m k h
        induction h with
        | start => rw [marker]; omega
        | more h lt => rw [next _ _ h lt]; omega
      have := gt old
      omega
    | more old' lt' => exact ih old' (by omega)

theorem separate {a x y : Nat} (p : Spelling 48 x) (q : Spelling 48 y) :
    qualify a x ≠ y := dot p q

theorem separateSize {a x : Nat} (p : Spelling 48 x) (b i : Nat) :
    qualify a x ≠ Family.memberKey b i := by
  intro eq
  have ends := Family.closed b i
  rw [← eq] at ends
  unfold qualify at ends
  cases p with
  | start => rw [marker] at ends; omega
  | more old lt => rw [next _ _ old lt] at ends; omega

private theorem bindSome {α β} {x : Option α} {f : α → Option β} {y : β} :
    (x >>= f) = some y ↔ ∃ a, x = some a ∧ f a = some y := by
  cases x <;> simp

private theorem guardSome {p : Prop} [Decidable p] {x : Unit} :
    (guard p : Option Unit) = some x ↔ p := by
  cases x
  by_cases h : p <;> simp [guard,h]

/-- Every import resolves to an explicit member of the requested interface
    and cannot shadow any previous declaration in the importing scope. -/
theorem exported {doc : Module} {owner alias target : Nat} {xs tail : Seq}
    (read : imported doc owner xs = some (alias,target,tail)) :
    (∃ members, doc.interfaces.lookup owner = some members ∧ target ∈ members) ∧
    alias ∉ doc.names := by
  unfold imported at read
  split at read <;> try contradiction
  simp only [bindSome,guardSome] at read
  obtain ⟨_,_,_,_,members,found,_,ok,read⟩ := read
  split at read <;> try split at read
  all_goals simp only [pure_bind,bindSome,guardSome] at read
  case isTrue =>
    obtain ⟨_,_,_,fresh,_,_,eq⟩ := read
    cases eq
    exact ⟨⟨members,found,by simpa using ok⟩,by simpa using fresh⟩
  all_goals
    obtain ⟨_,fresh,_,_,eq⟩ := read
    cases eq
    exact ⟨⟨members,found,by simpa using ok⟩,by simpa using fresh⟩

theorem resolve (doc : Module) (alias target : Nat) :
    (bindCall doc alias target).table.callee alias = target := by
  simp [bindCall,Table.callee,List.lookup]

theorem unchanged (doc : Module) {alias other : Nat} (target : Nat) (ne : other ≠ alias) :
    (bindCall doc alias target).table.callee other = doc.table.callee other := by
  have eq : (other == alias) = false := by simp [ne]
  simp [bindCall,Table.callee,List.lookup,eq]

theorem closed {doc nextDoc : Module} {owner : Nat} {xs tail : Seq}
    (read : library doc owner xs = some (nextDoc,tail)) :
    nextDoc.names = doc.names ∧ ∀ k, nextDoc.table.callee k = k := by
  unfold library at read
  split at read <;> try contradiction
  simp only [bindSome,guardSome] at read
  obtain ⟨_,_,_,_,⟨_,_⟩,_,eq⟩ := read
  cases eq
  exact ⟨rfl,fun _ => rfl⟩

/-- A path through the original module body. Each step consumes an
    actual import or definition with the same scope as the reader.
    Only a definition preceded by the export marker can be the end. -/
inductive DeclaredExport (owner target : Nat) : Module → Seq → Prop where
  | here {doc nextDoc tag xs rest}
      (mark : same (kw "export") tag = true)
      (defined : define doc owner xs = some (nextDoc,target,rest)) :
      DeclaredExport owner target doc (tag :: xs)
  | afterImport {doc nextDoc tag k xs rest id}
      (mark : same (kw "import") tag = true) (fromName : name k = some id)
      (read : addImport doc id xs = some (nextDoc,rest))
      (later : DeclaredExport owner target nextDoc rest) :
      DeclaredExport owner target doc (tag :: k :: xs)
  | afterFunction {doc nextDoc tag xs rest id}
      (ordinary : ¬same (kw "import") tag = true)
      (read : define doc owner (if same (kw "export") tag then xs else tag::xs) =
        some (nextDoc,id,rest))
      (later : DeclaredExport owner target nextDoc rest) :
      DeclaredExport owner target doc (tag :: xs)

private theorem introduced {owner target n : Nat} {doc result : Module}
    {xs : Seq} {old names : List Nat}
    (read : body owner n doc old xs = some (result,names))
    (fresh : target ∉ old) (present : target ∈ names) :
    DeclaredExport owner target doc xs := by
  induction n generalizing doc old xs with
  | zero =>
    cases xs with
    | nil => rw [body] at read; split at read <;> cases read; contradiction
    | cons => contradiction
  | succ n ih =>
    cases xs with
    | nil => rw [body] at read; split at read <;> cases read; contradiction
    | cons t xs =>
      simp only [body] at read
      split at read
      next marked =>
        cases xs with
        | nil => contradiction
        | cons k ys =>
          simp only [bindSome] at read
          obtain ⟨_,hk,⟨_,_⟩,ok,h⟩ := read
          exact .afterImport marked hk ok (ih h fresh)
      next ordinary =>
        simp only [bindSome] at read
        obtain ⟨⟨m,id,rest⟩,ok,h⟩ := read
        by_cases mark : same (kw "export") t = true ∧ target = id
        · rcases mark with ⟨marked,rfl⟩
          rw [if_pos marked] at ok
          exact .here marked ok
        · apply DeclaredExport.afterFunction ordinary ok
          apply ih h
          split
          · simp only [List.mem_cons]
            exact fun alt => alt.elim (fun eq => mark ⟨by assumption,eq⟩) fresh
          · exact fresh

/-- The newly published interface contains only names introduced by
    explicit export declarations in *this* source body. In particular
    closing a library cannot publish a private import by accident. -/
theorem published {doc nextDoc : Module} {owner target : Nat} {xs tail : Seq}
    {members : List Nat} (read : library doc owner xs = some (nextDoc,tail))
    (lookup : nextDoc.interfaces.lookup owner = some members) (mem : target ∈ members) :
    ∃ items, xs = .body items :: tail ∧ DeclaredExport owner target doc items := by
  unfold library at read
  split at read <;> try contradiction
  simp only [bindSome,guardSome] at read
  obtain ⟨_,_,_,_,⟨m,ys⟩,h,eq⟩ := read
  cases eq
  simp [List.lookup] at lookup
  subst members
  exact ⟨_,rfl,introduced h (by simp) mem⟩

theorem origin {doc nextDoc : Module} {owner alias target : Nat} {xs tail use rest : Seq}
    (close : library doc owner xs = some (nextDoc,tail))
    (read : imported nextDoc owner use = some (alias,target,rest)) :
    ∃ items, xs = .body items :: tail ∧ DeclaredExport owner target doc items := by
  obtain ⟨⟨_,look,mem⟩,_⟩ := exported read
  exact published close look mem

/-- A path from the start of the outer source, through complete
    declarations and into a specific module body. -/
inductive ExportPath (owner target : Nat) : Module → Seq → Prop where
  | here {doc tag k items tail}
      (mark : same (kw "module") tag = true) (fromName : name k = some owner)
      (inside : DeclaredExport owner target doc items) :
      ExportPath owner target doc (tag :: k :: .body items :: tail)
  | later {doc tag k id xs items nextDoc rest}
      (ordinary : ¬same (kw "entry") tag = true)
      (fromName : declarationName tag k xs = some (id,items))
      (read : item doc tag id items = some (nextDoc,rest))
      (following : ExportPath owner target nextDoc rest) :
      ExportPath owner target doc (tag :: k :: xs)

private theorem ordinaryKeeps {doc out : Module} {id : Nat} {tag : Tree} {xs ts : Seq}
    (read : moduleItem doc tag id xs = some (out,ts)) : out.interfaces = doc.interfaces := by
  simp only [moduleItem,pure_bind,bind_pure,bindSome,guardSome] at read
  obtain ⟨_,_,read⟩ := read
  split at read
  · split at read
    · simp only [Family.expand,bindSome,guardSome] at read
      split at read <;> try contradiction
      simp only [bindSome,guardSome] at read
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,read⟩ := read
      split at read <;> try contradiction
      simp only [bindSome,guardSome] at read
      obtain ⟨_,_,e⟩ := read
      cases e
      rfl
    · simp only [bindSome,guardSome] at read
      obtain ⟨_,_,_,_,e⟩ := read
      cases e
      rfl
  · repeat' first
      | (cases read; rfl)
      | (rw [bindSome] at read; obtain ⟨_,_,read⟩ := read)
      | contradiction
      | split at read

private theorem fromItem {doc out : Module} {id owner target : Nat} {tag k : Tree}
    {xs ts raw : Seq} {members : List Nat} (fromName : declarationName tag k raw = some (id,xs))
    (read : item doc tag id xs = some (out,ts))
    (lookup : out.interfaces.lookup owner = some members) (mem : target ∈ members) :
    ExportPath owner target doc (tag::k::raw) ∨ doc.interfaces.lookup owner = some members := by
  unfold item at read
  split at read
  next mark =>
    simp only [declarationName,mark,if_true,bindSome] at fromName
    obtain ⟨_,fromName,e⟩ := fromName
    cases e
    by_cases sameName : owner = id
    · subst id
      obtain ⟨items,rfl,inside⟩ := published read lookup mem
      exact .inl (.here mark fromName inside)
    · right
      unfold library at read
      split at read <;> try contradiction
      simp only [bindSome,guardSome] at read
      obtain ⟨_,_,_,_,⟨_,_⟩,_,eq⟩ := read
      cases eq
      have ne : (owner == id) = false := by simp [sameName]
      simpa only [List.lookup,ne] using lookup
  next =>
    right
    split at read
    · simp only [addImport,bindSome] at read
      obtain ⟨⟨_,_,_⟩,_,eq⟩ := read
      cases eq
      exact lookup
    · rwa [← ordinaryKeeps read]

private theorem walk {doc out : Module} {owner target n : Nat} {xs : Seq}
    {entry : Option (Header × Data)} {members : List Nat}
    (read : declarations n doc xs = some (out,entry))
    (lookup : out.interfaces.lookup owner = some members) (mem : target ∈ members) :
    ExportPath owner target doc xs ∨ doc.interfaces.lookup owner = some members := by
  induction n generalizing doc xs with
  | zero =>
    cases xs with
    | nil => rw [declarations] at read; split at read <;> cases read; exact .inr lookup
    | cons => contradiction
  | succ n ih =>
    match xs with
    | [] =>
      rw [declarations] at read
      split at read <;> cases read
      exact .inr lookup
    | [_] => change none = some (out,entry) at read; contradiction
    | t :: k :: ts =>
      rw [declarations,bindSome] at read
      obtain ⟨⟨id,_⟩,fromName,read⟩ := read
      simp only [pure_bind] at read
      split at read
      · split at read <;> simp only [bindSome] at read <;>
          obtain ⟨_,_,_,_,eq⟩ := read <;> cases eq <;> exact .inr lookup
      next ordinary =>
        rw [bindSome] at read
        obtain ⟨⟨m,rest⟩,ok,h⟩ := read
        rcases ih h with path | prev
        · exact .inl (.later ordinary fromName ok path)
        · exact fromItem fromName ok prev mem

/-- Every public member of a successfully parsed document has an
    explicit export site reachable from the original token stream. -/
theorem source_export {source : List Nat} {doc : Module} {entry : Option (Header × Data)}
    {owner target : Nat} {members : List Nat} (parsed : document source = some (doc,entry))
    (lookup : doc.interfaces.lookup owner = some members) (mem : target ∈ members) :
    ∃ xs, Scan.read source = some xs ∧ ExportPath owner target {} xs := by
  rw [document,bindSome] at parsed
  obtain ⟨xs,read,h⟩ := parsed
  refine ⟨xs,read,?_⟩
  rcases walk h lookup mem with ok | impossible
  · exact ok
  · contradiction

#print axioms source_export
#print axioms published
#print axioms origin
#print axioms qualify_injective
#print axioms separate
#print axioms separateSize
#print axioms exported
#print axioms resolve
#print axioms unchanged
#print axioms closed
end ClockwingFront.Functions.Interfaces
