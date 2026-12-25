/- Append to the grouped proof for programs/varint.cw and decode.cw.
   The encoder and decoder have separate entry images and stores. -/
namespace Codec
open ClockwingFront ClockwingContract ClockwingIR ClockwingLower.Logic
open ClockwingFront.Functions
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

namespace E
open GroupProof.Document1.LibraryProof
abbrev code := Definition0.Scan.program
def word (n : Int) := 0 ≤ n ∧ n < 65536

def pack (x y z count : Int) : Assignments := [(0,x),(4,y),(8,z),(12,count)]
def canonical (n : Int) : Assignments :=
  if n < 128 then pack n 0 0 1
  else if n < 16384 then pack (128+n%128) (n/128) 0 2
  else pack (128+n%128) (128+(n/128)%128) (n/128/128) 3

private def quotient (n : Int) := truncDiv (max n 128) 128
private def digit (n : Int) :=
  128 + min (max (max n 128 - quotient n * 128) 0) 127
private abbrev large (n : Int) := (if n ≥ 128 then (1:Int) else 0) = 1
private abbrev same (x y : Int) := (if x = y then (1:Int) else 0) = 1

private def record (n : Int) :=
  let n₁ := if large n then quotient n else n
  let k := if large n then 1 else (0:Int)
  let b := if large n then digit n else 0
  let n₂ := if large n₁ then quotient n₁ else n₁
  let j := if large n₁ then k+1 else k
  let x := if large n₁ then (if same k 0 then digit n₁ else b) else b
  let y := if large n₁ then (if same k 1 then digit n₁ else 0) else 0
  let z := if large n₁ then (if same k 2 then digit n₁ else 0) else 0
  pack (if same j 0 then min n₂ 127 else x)
       (if same j 1 then min n₂ 127 else y)
       (if same j 2 then min n₂ 127 else z) (j+1)

private theorem div_eq (n : Int) (h : 128 ≤ n) : quotient n = n/128 := by
  have pos : ¬ n < 0 := by omega
  simp [quotient,truncDiv,show max n 128 = n by omega,pos]

private theorem digit_eq (n : Int) (h : 128 ≤ n) : digit n = 128 + n%128 := by
  unfold digit
  rw [div_eq n h]
  omega

private theorem high (n : Int) : large n ↔ 128 ≤ n := by
  unfold large
  split <;> omega
private theorem same_iff (x y : Int) : same x y ↔ x = y := by
  unfold same
  split <;> omega

theorem encoded (a s : Values) (ok : word (a 0)) :
    returned code a s = canonical (a 0) ∧ updates code a s = [] := by
  change record (a 0) = canonical (a 0) ∧ ([] : Assignments) = []
  refine ⟨?_,rfl⟩
  generalize a 0 = n at ok ⊢
  unfold word at ok
  by_cases small : n < 128
  · have h : ¬ 128 ≤ n := by omega
    simp [record,canonical,small,h,high,same_iff,show min (n) 127 = n by omega]
  have big : 128 ≤ n := by omega
  by_cases mid : n < 16384
  · have h : ¬ 128 ≤ n/128 := by omega
    simp [record,canonical,small,mid,high,same_iff,big,div_eq _ big,digit_eq _ big,h,
      show min (n/128) 127 = n/128 by omega]
  have big' : 128 ≤ n/128 := by omega
  simp [record,canonical,small,mid,high,same_iff,big,big',div_eq _ big,digit_eq _ big,
    digit_eq _ big',div_eq _ big',show min (n/128/128) 127 = n/128/128 by omega]

theorem admitted (a s : Values) : domain a s 0 [] code ↔ word (a 0) := by
  simp only [code,Definition0.Scan.program,domain,asks,and_true,true_and,word]
  omega
end E

namespace D
open GroupProof.Document2.LibraryProof
abbrev code := Definition1.Scan.program
def input (x f : Int) : Values := fun i => if i = 0 then x else f
def byte (x : Int) := 0 ≤ x ∧ x < 256
def digit (x : Int) := 0 ≤ x ∧ x ≤ 127
def bitValue (x : Int) := 0 ≤ x ∧ x ≤ 1
def stable (s : Values) := bitValue (s 0) ∧ (0 ≤ s 1 ∧ s 1 ≤ 2) ∧ digit (s 2) ∧ digit (s 3)
def valid (a : Values) := byte (a 0) ∧ bitValue (a 4)
def legal (a s : Values) := valid a ∧ stable s

structure Step where
  tag : Int
  payload : Int
  used : Int
  low : Int
  mid : Int

def token (k n : Int) : Assignments := [(0,k),(4,n)]
def more := token 1 0
def done (x : Int) := token 2 x

/-- Shortest unsigned base-128 words in a sixteen-bit field. -/
def parse (x k l m : Int) : Step :=
  if k = 0 then
    if x < 128 then ⟨2,x,0,l,m⟩ else ⟨1,0,1,x-128,m⟩
  else if x = 0 then ⟨3,0,k,l,m⟩
  else if k = 1 then
    if x < 128 then ⟨2,l+128*x,1,l,m⟩ else ⟨1,0,2,l,x-128⟩
  else if 3 < x then ⟨4,0,2,l,m⟩ else ⟨2,l+128*m+16384*x,2,l,m⟩

def launch (a s : Values) :=
  if a 4 = 1 then parse (a 0) 0 0 0 else parse (a 0) (s 1) (s 2) (s 3)
def result (a s : Values) :=
  let r := launch a s
  if s 0 = 1 ∨ a 4 = 1 then token r.tag r.payload else token 0 0
def changed (a s : Values) : Assignments :=
  let r := launch a s
  [(1,r.used),(2,r.low),(3,r.mid),(0,if (s 0 = 1 ∨ a 4 = 1) ∧ r.tag = 1 then 1 else 0)]

private abbrev test (x y : Int) := (if x = y then (1:Int) else 0) = 1
private abbrev lt (x y : Int) := (if x < y then (1:Int) else 0) = 1
private def raw (x k l m : Int) : Step :=
  let pos := max k 1
  let b := max x 1
  let u := if test k 0 then (if lt x 128 then 0 else 1)
    else if test x 0 then pos else if test pos 1 then (if lt b 128 then 1 else 2) else 2
  let lo := if test k 0 then (if lt x 128 then l else max x 128 - 128) else l
  let mid := if test k 0 then m else if test x 0 then m
    else if test pos 1 then (if lt b 128 then m else max b 128 - 128) else m
  let tag := if test k 0 then (if lt x 128 then 2 else 1)
    else if test x 0 then 3 else if test pos 1 then (if lt b 128 then 2 else 1)
    else if (if b > 3 then (1:Int) else 0) = 1 then 4 else 2
  let val := if test k 0 then (if lt x 128 then min x 127 else 0)
    else if test x 0 then 0 else if test pos 1 then (if lt b 128 then l + 128 * min b 127 else 0)
    else if (if b > 3 then (1:Int) else 0) = 1 then 0 else l + 128 * m + 16384 * min b 3
  ⟨tag,val,u,lo,mid⟩
private theorem test_iff (x y : Int) : test x y ↔ x = y := by unfold test; split <;> omega
private theorem lt_iff (x y : Int) : lt x y ↔ x < y := by unfold lt; split <;> omega

private theorem agrees (x k l m : Int) (vx : byte x) (vk : 0 ≤ k ∧ k ≤ 2) :
    raw x k l m = parse x k l m := by
  unfold byte at vx
  by_cases start : k = 0
  · subst k
    by_cases small : x < 128
    · simp [raw,parse,test_iff,lt_iff,small,show min x 127 = x by omega]
    · simp [raw,parse,test_iff,lt_iff,small,show max x 128 = x by omega]
  have pos : max k 1 = k := by omega
  by_cases over : x = 0
  · simp [raw,parse,test_iff,lt_iff,start,over,pos]
  have b : max x 1 = x := by omega
  by_cases mid : k = 1
  · by_cases small : x < 128
    · simp [raw,parse,test_iff,lt_iff,start,over,pos,b,mid,small,show min x 127 = x by omega]
    · simp [raw,parse,test_iff,lt_iff,start,over,pos,b,mid,small,show max x 128 = x by omega]
  by_cases overflow : 3 < x
  · simp [raw,parse,test_iff,lt_iff,start,over,pos,b,mid,overflow]
  · simp [raw,parse,test_iff,lt_iff,start,over,pos,b,mid,overflow,show min x 3 = x by omega]

private def loaded (a s : Values) :=
  let start := fun i => if a 4 = 1 then 0 else s i
  raw (a 0) (start 1) (start 2) (start 3)
private def armed (r : Step) :=
  min (if r.tag = 1 then (1:Int) else 0)
    (max (if r.tag ≠ 2 then 1 else 0) (if r.payload = 0 then 1 else 0))
private def out (on_ : Int) (r : Step) :=
  token (if on_ = 1 then r.tag else 0) (if on_ = 1 then r.payload else 0)
private def writes (on_ : Int) (r : Step) : Assignments :=
  [(1,r.used),(2,r.low),(3,r.mid),(0,min on_ (armed r))]

theorem admitted (a s : Values) : domain a s 0 [] code ↔ legal a s := by
  simp only [code,Definition1.Scan.program,domain,asks,and_true,true_and,
      legal,valid,stable,bitValue,byte,digit]
  omega

theorem computed (a s : Values) (ok : legal a s) :
    returned code a s = result a s ∧ updates code a s = changed a s := by
  change out (max (s 0) (a 4)) (loaded a s) = result a s ∧
    writes (max (s 0) (a 4)) (loaded a s) = changed a s
  have act : loaded a s = launch a s := by
    unfold loaded launch
    by_cases first : a 4 = 1
    · simp only [first,if_true]
      exact agrees _ _ _ _ ok.1.1 (by decide)
    · simp only [if_neg first]
      exact agrees _ _ _ _ ok.1.1 ok.2.2.1
  rw [act]
  have level : max (s 0) (a 4) = if s 0 = 1 ∨ a 4 = 1 then 1 else 0 := by
    unfold legal valid stable bitValue at ok
    split <;> omega
  have arm : ∀ r, armed r = if r.tag = 1 then 1 else 0 := by
    intro r
    unfold armed
    repeat' first | omega | split
  simp only [level,result,changed,out,writes,arm]
  by_cases ready : s 0 = 1 ∨ a 4 = 1 <;> by_cases tag : (launch a s).tag = 1 <;>
    simp [ready,tag] <;> decide
end D

namespace D

def closed (s : Values) := s 0 = 0 ∧ stable s
def receives (s : Values) (xs : List Values) (ys : List Assignments) :=
  ∃ last, Completed code s xs ys last ∧ closed last
def store (s : Values) (r : Step) :=
  commit s [(1,r.used),(2,r.low),(3,r.mid),(0,if r.tag = 1 then 1 else 0)]

def Correct := ∀ a s, domain a s 0 [] code → goals a s 0 [] code

theorem emit (ok : Correct) (a s : Values) (r : Step) (xs : List Values) (ys : List Assignments)
    (va : valid a) (ss : stable s) (active : s 0 = 1 ∨ a 4 = 1)
    (action : launch a s = r)
    (later : receives (store s r) xs ys) :
    receives s (a :: xs) (token r.tag r.payload :: ys) := by
  obtain ⟨last,tail,good⟩ := later
  have pre := (admitted a s).mpr ⟨va,ss⟩
  have step := computed a s ⟨va,ss⟩
  have out := step.1
  simp only [result,action,if_pos active] at out
  have saved : commit s (updates code a s) = store s r := by
    rw [step.2]
    simp only [changed,action,active,true_and,store]
  refine ⟨last,?_,good⟩
  rw [← out]
  exact .call pre (ok a s pre) (by rwa [saved])

theorem last (s : Values) (x k l m : Int) (pos : 0 ≤ k ∧ k ≤ 2)
    (lo : digit l) (mid : digit m) :
    receives (store s ⟨2,x,k,l,m⟩) [] [] := by
  exact ⟨_,.done _,rfl,show bitValue 0 by unfold bitValue; decide,pos,lo,mid⟩

private theorem continuation (s : Values) (k l m : Int) (pos : 0 ≤ k ∧ k ≤ 2)
    (lo : digit l) (mid : digit m) : stable (store s ⟨1,0,k,l,m⟩) :=
  ⟨show bitValue 1 by unfold bitValue; decide,pos,lo,mid⟩

private theorem zero : digit 0 := by unfold digit; decide
private theorem fresh (x : Int) (ok : byte x) : valid (input x 1) :=
  ⟨ok,show bitValue 1 by unfold bitValue; decide⟩
private theorem following (x : Int) (ok : byte x) : valid (input x 0) :=
  ⟨ok,show bitValue 0 by unfold bitValue; decide⟩

theorem single (ok : Correct) (s : Values) (ss : stable s) (x : Int) (hx : digit x) :
    receives s [input x 1] [done x] := by
  unfold digit at hx
  apply emit ok _ _ ⟨2,x,0,0,0⟩ _ _ (fresh x (by unfold byte; omega)) ss (.inr rfl)
  · change parse x 0 0 0 = _
    simp [parse,show x < 128 by omega]
  · exact last s x 0 0 0 (by decide) zero zero

theorem double (ok : Correct) (s : Values) (ss : stable s) (x y : Int)
    (hx : digit x) (hy : 1 ≤ y ∧ y ≤ 127) :
    receives s [input (128+x) 1,input y 0] [more,done (x+128*y)] := by
  have dx := hx
  unfold digit at hx
  apply emit ok _ _ ⟨1,0,1,x,0⟩ _ _ (fresh (128+x) (by unfold byte; omega)) ss (.inr rfl)
  · change parse (128+x) 0 0 0 = _
    simp [parse,show ¬ 128+x < 128 by omega,show 128+x-128=x by omega]
  · apply emit ok _ _ ⟨2,x+128*y,1,x,0⟩ _ _ (following y (by unfold byte; omega))
      (continuation s 1 x 0 (by decide) dx zero) (.inl rfl)
    · change parse y 1 x 0 = _
      simp [parse,show y ≠ 0 by omega,show y < 128 by omega]
    · exact last _ _ _ _ _ (by decide) dx zero

theorem triple (ok : Correct) (s : Values) (ss : stable s) (x y z : Int)
    (hx : digit x) (hy : digit y) (hz : 1 ≤ z ∧ z ≤ 3) :
    receives s [input (128+x) 1,input (128+y) 0,input z 0]
      [more,more,done (x+128*y+16384*z)] := by
  have dx := hx
  have dy := hy
  unfold digit at hx hy
  apply emit ok _ _ ⟨1,0,1,x,0⟩ _ _ (fresh (128+x) (by unfold byte; omega)) ss (.inr rfl)
  · change parse (128+x) 0 0 0 = _
    simp [parse,show ¬ 128+x < 128 by omega,show 128+x-128=x by omega]
  · apply emit ok _ _ ⟨1,0,2,x,y⟩ _ _ (following (128+y) (by unfold byte; omega))
      (continuation s 1 x 0 (by decide) dx zero) (.inl rfl)
    · change parse (128+y) 1 x 0 = _
      simp [parse,show 128+y ≠ 0 by omega,show ¬ 128+y < 128 by omega,show 128+y-128=y by omega]
    · apply emit ok _ _ ⟨2,x+128*y+16384*z,2,x,y⟩ _ _ (following z (by unfold byte; omega))
        (continuation _ 2 x y (by decide) dx dy) (.inl rfl)
      · change parse z 2 x y = _
        simp [parse,show z ≠ 0 by omega,show ¬ 3 < z by omega]
      · exact last _ _ _ _ _ (by decide) dx dy
end D

/-- Feed exactly the reported bytes in increasing offset order.
    Begin a new word at the first byte only. -/
def payload (n : Int) : Assignments → List Values → List Assignments → Prop
  | p,[a],ys => p = E.pack (a 0) 0 0 1 ∧ a 4 = 1 ∧ ys = [D.done n]
  | p,[a,b],ys => p = E.pack (a 0) (b 0) 0 2 ∧ a 4 = 1 ∧ b 4 = 0 ∧
                   ys = [D.more,D.done n]
  | p,[a,b,c],ys => p = E.pack (a 0) (b 0) (c 0) 3 ∧ a 4 = 1 ∧ b 4 = 0 ∧ c 4 = 0 ∧
                   ys = [D.more,D.more,D.done n]
  | _,_,_ => False

theorem recovers (ok : D.Correct) (s : Values) (hs : D.stable s) (n : Int) (good : E.word n) :
    ∃ xs ys, payload n (E.canonical n) xs ys ∧ D.receives s xs ys := by
  unfold E.word at good
  unfold E.canonical
  split
  · refine ⟨_,_,?_,D.single ok s hs n (by unfold D.digit; omega)⟩
    exact ⟨rfl,rfl,rfl⟩
  · split
    · have h := D.double ok s hs (n%128) (n/128) (by unfold D.digit; omega) (by omega)
      rw [show n%128+128*(n/128)=n by omega] at h
      refine ⟨_,_,?_,h⟩
      exact ⟨rfl,rfl,rfl,rfl⟩
    · have h := D.triple ok s hs (n%128) ((n/128)%128) (n/128/128)
        (by unfold D.digit; omega) (by unfold D.digit; omega) (by omega)
      rw [show n%128+128*((n/128)%128)+16384*(n/128/128)=n by omega] at h
      refine ⟨_,_,?_,h⟩
      exact ⟨rfl,rfl,rfl,rfl,rfl⟩

section
open GroupProof.Document1.LibraryProof
theorem encoder : Refines source "encode" (fun a _ => E.word (a 0))
    (fun a _ out next => out = E.canonical (a 0) ∧ next = []) := by
  apply refines verified expanded Definition0.expected (by simp) (by decide +kernel)
  · exact E.admitted
  · exact E.encoded

theorem encoded_word (a s : Values) (ok : E.word (a 0)) :
    Completed E.code s [a] [E.canonical (a 0)] s := by
  have pre := (E.admitted a s).mpr ok
  have post := included source verified _ expanded Definition0.expected (by simp) a s pre
  obtain ⟨sent,nothing⟩ := E.encoded a s ok
  rw [← sent]
  apply Completed.call pre post
  rw [nothing]
  exact .done _
end

section
open GroupProof.Document2.LibraryProof
theorem decoder : Refines source "decode" D.legal
    (fun a s out next => out = D.result a s ∧ next = D.changed a s) := by
  apply refines verified expanded Definition1.expected (by simp) (by decide +kernel)
  · exact D.admitted
  · exact D.computed

theorem safe : D.Correct :=
  included source verified _ expanded Definition1.expected (by simp)
end

/-- All 16-bit integers and every legal prior decoder state, including
    unfinished prefixes. Both source texts are reconstructed in this proof.
    The host must pass exactly the returned bytes and mark only the first.
    This theorem makes no assumption that the host actually does so. -/
theorem round_trip :
    ∃ srcs enc dests dec,
      units GroupProof.Document1.LibraryProof.source = some srcs ∧ enc ∈ srcs ∧
      enc.header.name = key "encode" ∧
      units GroupProof.Document2.LibraryProof.source = some dests ∧ dec ∈ dests ∧
      dec.header.name = key "decode" ∧
      ∀ a old s : Values, E.word (a 0) → D.stable s →
       ∃ p xs ys last, Completed enc.code old [a] [p] old ∧
         payload (a 0) p xs ys ∧ Completed dec.code s xs ys last ∧ D.closed last := by
  refine ⟨_,GroupProof.Document1.LibraryProof.Definition0.expected,
    _,GroupProof.Document2.LibraryProof.Definition1.expected,
    GroupProof.Document1.LibraryProof.expanded,by simp,by decide +kernel,
    GroupProof.Document2.LibraryProof.expanded,by simp,by decide +kernel,?_⟩
  intro a old s word stable
  obtain ⟨xs,ys,shape,last,run,good⟩ := recovers safe s stable (a 0) word
  exact ⟨_,xs,ys,last,encoded_word a old word,shape,run,good⟩

#print axioms encoder
#print axioms decoder
#print axioms encoded_word
#print axioms recovers
#print axioms round_trip
end Codec
