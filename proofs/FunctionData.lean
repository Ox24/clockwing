/- Types and values use the same tree. A blank leaf describes a declared
   type. Constants keep their mathematical values until an instruction
   needs to read a register. No address arithmetic is performed by a guest. -/
import FunctionTree
set_option autoImplicit false
namespace ClockwingFront.Functions
open ClockwingIR

inductive Place where
  | blank
  | lit (n : Int)
  | reg (slot : Nat)
deriving DecidableEq

structure Atom where
  ty : Ty
  ref : Place
  tag : Nat
deriving DecidableEq

inductive Data where
  | one (a : Atom)
  | array (xs : List Data)
  | record (tag : Nat) (fields : List (Nat × Data))

abbrev Bind := List (Nat × Data)

def leaf (ty : Ty) : Data := .one ⟨ty,.blank,0⟩
def lit (i : Int) (flag : Bool := false) (tag : Nat := 0) : Atom :=
  ⟨if flag then bit else ⟨false,i,i⟩, .lit i,tag⟩
def truth := lit 1 true
def atom : Data → Option Atom
  | .one a => some a
  | _ => none

def number (a : Atom) : Option Int := do
  let .lit i := a.ref | none
  return i
def integral (v : Data) : Option Int := do
  let a ← atom v
  guard (!a.ty.bit && a.tag == 0)
  number a

def named (n : Nat) : Option Data :=
  if n == key "bool" then some (leaf bit)
  else if n == key "i8" then some (leaf ⟨false,-128,127⟩)
  else if n == key "u8" then some (leaf ⟨false,0,255⟩)
  else if n == key "i16" then some (leaf ⟨false,-32768,32767⟩)
  else if n == key "u16" then some (leaf ⟨false,0,65535⟩)
  else if n == key "i32" then some (leaf ⟨false,-2147483648,2147483647⟩)
  else none

def flatten : Nat → Data → Option (List Atom)
  | 0, _ => none
  | _+1, .one a => some [a]
  | d+1, .array xs => do return (← xs.mapM (flatten d)).flatten
  | d+1, .record _ fields => do return (← fields.mapM fun v => flatten d v.2).flatten

def atoms := flatten 8

def bounded (v : Data) : Option Data := do
  let xs ← atoms v
  guard (!xs.isEmpty && xs.length ≤ 128)
  return v

def fits : Nat → Bool → Data → Data → Bool
  | 0, _, _, _ => false
  | _+1, full, .one a, .one b =>
    a.tag == b.tag && (if full then accepts a.ty b.ty else a.ty.bit == b.ty.bit)
  | d+1, full, .array a, .array b =>
    a.length == b.length && (a.zip b).all fun p => fits d full p.1 p.2
  | d+1, full, .record t a, .record u b =>
    t == u && a.length == b.length &&
      (a.zip b).all fun p => p.1.1 == p.2.1 && fits d full p.1.2 p.2.2
  | _, _, _, _ => false

def conforms := fits 8 true
def like := fits 8 false

def array (xs : List Data) : Option Data := do
  let a :: _ := xs | none
  guard (xs.length ≤ 128 && xs.all (like a))
  bounded (.array xs)

def copies (a : Data) (n : Nat) : Option Data := do
  guard (0 < n && n ≤ 128 && n * (← atoms a).length ≤ 128)
  bounded (.array (List.replicate n a))

def record (t : Data) (fields : Bind) : Option Data := do
  let .record tag shape := t | none
  guard (fields.length == shape.length)
  let xs ← shape.mapM fun (k,ty) => do
    let x ← fields.lookup k
    guard (conforms ty x)
    return (k,x)
  return .record tag xs

def field (x : Data) (n : Nat) : Option Data := do
  let .record _ xs := x | none
  xs.lookup n

structure Table where
  types : Bind := []
  consts : Bind := []
  enums : List (Nat × List Nat) := []
  families : List (Nat × Nat × Nat) := []
  /-- Call aliases are resolved while reading the body. Bindings never
      participate in value or field lookup. -/
  bindings : List (Nat × Nat) := []

def Table.callee (m : Table) (k : Nat) : Nat := (m.bindings.lookup k).getD k

namespace Interfaces

/-- Append the base-128 spelling of a name (at most 48 ASCII bytes)
    without duplicating its leading marker. -/
def appendName : Nat → Nat → Nat → Nat
  | 0, acc, _ => acc
  | n+1, acc, k =>
    if k ≤ 1 then acc else 128 * appendName n acc (k / 128) + k % 128

/-- A dot separates two names. Neither source identifier can contain it. -/
def qualify (owner id : Nat) := appendName 48 (128 * owner + 46) id

end Interfaces

/-- Size arguments and ordinary terms must agree on constant names. -/
def localName (m : Table) (k : Tree) : Option Nat := do
  let id ← name k
  guard (m.consts.lookup id).isNone
  return id

/-- Only records with private tag 1 encode a data-bearing enumeration.
    Field zero is its ordinary nominal tag. Field i+1, when present,
    carries the payload declared by the case of ordinal i (at most 31).
    Source record and field names start above all of these identifiers. -/
def discriminant : Data → Option Atom
  | .one a => if a.tag == 0 then none else some a
  | .record 1 ((0,.one a) :: _) => some a
  | _ => none

def variant (m : Table) (t : Nat) (k : Tree) : Option Atom := do
  let a ← discriminant (← m.types.lookup t)
  let values ← m.enums.lookup a.tag
  let i := values.idxOf (← name k)
  guard (i < values.length)
  return lit i false a.tag

/- The static grammar is deliberately smaller than the expression
   language. There is no invocation, lookup through state or data-dependent
   iteration. Static operands are mathematical integers during checking. -/
namespace Static

inductive Op where
  | add | sub | mul | div | rem
  deriving DecidableEq

inductive Expr where
  | numeral (value : Int)
  | binary (op : Op) (a b : Expr)

def operation (op : Op) (a b : Int) : Int :=
  match op with
  | .add => a+b
  | .sub => a-b
  | .mul => a*b
  | .div => a.tdiv b
  | .rem => a.tmod b

def allowed (op : Op) (b : Int) : Bool :=
  if op == .div || op == .rem then b != 0 else true

def checked (n : Int) : Option Int := do
  guard (-2147483648 ≤ n && n ≤ 2147483647)
  return n

def evaluate : Expr → Option Int
  | .numeral n => checked n
  | .binary op x y => do
    let a ← evaluate x
    let b ← evaluate y
    guard (allowed op b)
    checked (operation op a b)

def lengthOf (m : Table) (k : Nat) : Option Expr := do
  let .array xs ← m.consts.lookup k | none
  return .numeral xs.length

abbrev Read := Seq → Option (Expr × Seq)

def factor (m : Table) (nested unary : Read) : Read
  | .tok (.num n) :: rest => some (.numeral n, rest)
  | .tok (.word k) :: rest => do
    if k == key "len" then
      let .par [x] :: tail := rest | none
      return (← lengthOf m (← name x),tail)
    let v ← integral (← m.consts.lookup k)
    return (.numeral v,rest)
  | .par items :: rest => do
    let (x,[]) ← nested items | none
    return (x,rest)
  | k :: tail => do
    guard (same (sym "-") k)
    if let .tok (.num n) :: rest := tail then return (.numeral (-(Int.ofNat n)),rest)
    let (x,rest) ← unary tail
    return (.binary .sub (.numeral 0) x,rest)
  | [] => none

def operator (add : Bool) (x : Tree) : Option Op :=
  if add then
    if same (sym "+") x then some .add else if same (sym "-") x then some .sub else none
  else
    if same (sym "*") x then some .mul else if same (sym "/") x then some .div
    else if same (sym "%") x then some .rem else none

def more (add : Bool) (sub : Read) : Nat → Expr → Read
  | 0, _, _ => none
  | _+1, x, [] => some (x,[])
  | n+1, x, k :: tail => do
    if let some op := operator add k then
      let (y,rest) ← sub tail
      more add sub n (.binary op x y) rest
    else return (x,k::tail)

def layer (add : Bool) (sub : Read) : Read := fun xs => do
  let (x,rest) ← sub xs
  more add sub 33 x rest

def terms (m : Table) : Nat → Bool → Read
  | 0 => fun _ _ => none
  | n+1 => fun simple =>
    let sub := factor m (terms m n false) (terms m n true)
    if simple then sub else layer true (layer false sub)

def integer (m : Table) (xs : Seq) : Option Int := do
  let (x,[]) ← terms m 33 false xs | none
  evaluate x

/-- An isolated unsigned count keeps the full 32-bit range of a duration
    or budget. Any compound expression must fit signed arithmetic. -/
def digits : Seq → Option (Nat × Seq)
  | .tok (.num n) :: tail =>
    let continued := tail.head?.any fun k => (operator true k).isSome || (operator false k).isSome
    if !continued && n ≤ 4294967295 then some (n,tail) else none
  | _ => none

def count (m : Table) (xs : Seq) : Option (Nat × Seq) := do
  if let some raw := digits xs then return raw
  let (x,rest) ← terms m 33 false xs
  let value ← evaluate x
  guard (value ≥ 0)
  return (value.toNat,rest)

def natural (m : Table) (xs : Seq) : Option Nat := do
  let (n,[]) ← count m xs | none
  return n

end Static

namespace Family

/-- Canonical source spelling base[n] encoded in the same base 128
    representation as identifiers. The parameter is between 1 and 128.
    Brackets cannot occur in an unqualified name. -/
def memberKey (base n : Nat) : Nat :=
  let openBracket := 128 * base + 91
  let digits :=
    if n < 10 then 128 * openBracket + (48 + n)
    else if n < 100 then
      128 * (128 * openBracket + (48 + n/10)) + (48 + n%10)
    else
      128 * (128 * (128 * openBracket + 49) + (48 + n%100/10)) + (48 + n%10)
  128 * digits + 93

def sizes (lo hi : Nat) : List Nat := List.range' lo (hi + 1 - lo)

/-- The table contains only completed families. Hence no member
    can call another member of its own family, even at a smaller size. -/
def target (m : Table) (base : Nat) (size : Seq) : Option Nat := do
  let (lo,hi) ← m.families.lookup base
  let n ← Static.natural m size
  guard (lo ≤ n && n ≤ hi)
  return memberKey base n

end Family

/-- No source record can use tag zero or fields zero and one.
    This private representation is inaccessible through field selection. -/
def optionValue (tag payload : Data) := bounded (.record 0 [(0,tag),(1,payload)])

def defaultData : Nat → Data → Option Data
  | 0, _ => none
  | _+1, .one a => some (.one (lit (min a.ty.hi (max 0 a.ty.lo)) a.ty.bit a.tag))
  | n+1, .array xs => do return .array (← xs.mapM (defaultData n))
  | n+1, .record t fs => do
    return .record t (← fs.mapM fun (k,x) => do return (k,← defaultData n x))

def payloadKey (a : Atom) : Option Nat := do
  let n ← number a
  guard (0 ≤ n && n < 32)
  return n.toNat + 1

def payload (value : Data) (label : Atom) : Option Data := do
  let .record 1 ((0,.one tag) :: fields) := value | none
  guard (tag.tag == label.tag)
  fields.lookup (← payloadKey label)

/-- Declaration order fixes storage. A constructor supplies exactly the
    selected field. All other fields start with a value of their own type. -/
def inject (t : Data) (a : Atom) (x : Option Data) : Option Data := do
  let .record 1 ((0,.one tag) :: fields) := t | none
  guard (tag.tag == a.tag && accepts tag.ty a.ty)
  let k ← payloadKey a
  guard ((fields.lookup k).isSome == x.isSome)
  let values ← fields.mapM fun (j,ty) => do
    if j == k then
      let some v := x | none
      guard (conforms ty v)
      return (j,v)
    return (j,← defaultData 8 ty)
  return .record 1 ((0,.one a)::values)

def optionalTypes (ty : Data) : Seq → Option (Data × Seq)
  | k::rest => do
    if same (sym "?") k then optionalTypes (← optionValue (leaf bit) ty) rest
    else return (ty,k::rest)
  | [] => some (ty,[])

def typeOf (m : Table) : Nat → Seq → Option (Data × Seq)
  | 0, _ => none
  | d+1, .arr parts :: rest => do
    let (a,sep::ns) ← typeOf m d parts | none
    guard (same (sym ";") sep)
    optionalTypes (← copies a (← Static.natural m ns)) rest
  | _+1, .tok (.word k) :: xs => do
    if k == key "int" then
      let .arr range :: rest := xs | none
      let (l,r) ← cut (sym "..=") [] range
      let ty ← signed (← Static.integer m l) (← Static.integer m r)
      return ← optionalTypes (leaf ty) rest
    let t ← named k <|> m.types.lookup k
    optionalTypes t xs
  | _, _ => none

def typed (m : Table) (args : Seq) : Option Bind := do
  let pairs ← (← pieces args).mapM fun xs => do
    let k :: col :: tail := xs | none
    guard (same (sym ":") col)
    let (ty,[]) ← typeOf m 8 tail | none
    return (← name k,ty)
  guard (pairs.map Prod.fst).Nodup
  guard ((← pairs.mapM (fun x => atoms x.2)).flatten.length ≤ 128)
  return pairs

def annotation (m : Table) (args : Seq) : Option (Option Data × Seq) := do
  if let col :: tail := args then
    if same (sym ":") col then
      let (ty,rest) ← typeOf m 8 tail
      return (some ty,rest)
  return (none,args)

end ClockwingFront.Functions
