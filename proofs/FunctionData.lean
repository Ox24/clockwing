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

/-- Size arguments and ordinary terms must agree on constant names. -/
def localName (m : Table) (k : Tree) : Option Nat := do
  let id ← name k
  guard (m.consts.lookup id).isNone
  return id

def variant (m : Table) (t : Nat) (k : Tree) : Option Atom := do
  let .one a ← m.types.lookup t | none
  let values ← m.enums.lookup a.tag
  let i := values.idxOf (← name k)
  guard (i < values.length)
  return lit i false a.tag

def uint (m : Table) : Tree → Option Nat
  | .tok (.num n) => some n
  | .tok (.word k) => do
    let v ← integral (← m.consts.lookup k)
    guard (0 ≤ v)
    return v.toNat
  | _ => none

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
def target (m : Table) (base : Nat) (size : Tree) : Option Nat := do
  let (lo,hi) ← m.families.lookup base
  let n ← uint m size
  guard (lo ≤ n && n ≤ hi)
  return memberKey base n

end Family

def int (m : Table) : Seq → Option Int
  | [x] => do return Int.ofNat (← uint m x)
  | [s,x] => do
    guard (same (sym "-") s)
    return -(Int.ofNat (← uint m x))
  | _ => none

/-- No source record can use tag zero or fields zero and one.
    This private representation is inaccessible through field selection. -/
def optionValue (tag payload : Data) := bounded (.record 0 [(0,tag),(1,payload)])

def defaultData : Nat → Data → Option Data
  | 0, _ => none
  | _+1, .one a => some (.one (lit (min a.ty.hi (max 0 a.ty.lo)) a.ty.bit a.tag))
  | n+1, .array xs => do return .array (← xs.mapM (defaultData n))
  | n+1, .record t fs => do
    return .record t (← fs.mapM fun (k,x) => do return (k,← defaultData n x))

def optionalTypes (ty : Data) : Seq → Option (Data × Seq)
  | k::rest => do
    if same (sym "?") k then optionalTypes (← optionValue (leaf bit) ty) rest
    else return (ty,k::rest)
  | [] => some (ty,[])

def typeOf (m : Table) : Nat → Seq → Option (Data × Seq)
  | 0, _ => none
  | d+1, .arr parts :: rest => do
    let (a,[sep,n]) ← typeOf m d parts | none
    guard (same (sym ";") sep)
    optionalTypes (← copies a (← uint m n)) rest
  | _+1, .tok (.word k) :: xs => do
    if k == key "int" then
      let .arr range :: rest := xs | none
      let (l,r) ← cut (sym "..=") [] range
      let ty ← signed (← int m l) (← int m r)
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
