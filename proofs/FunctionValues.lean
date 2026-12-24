/- Dynamic indices are expanded to constant-address alternatives. Each
   aggregate operation has a checked shape. Assignment returns a new value,
   so siblings in a branch cannot observe one another's updates. -/
import FunctionSyntax
set_option autoImplicit false
namespace ClockwingFront.Functions
open ClockwingIR

def spend : Emit Unit := do
  let g ← get
  guard (g.steps < 8192)
  set {g with steps := g.steps + 1}

def emit (ty : Ty) (op : Instr) : Emit Atom := do
  return ⟨ty,.reg (← push op),0⟩

def slot (a : Atom) : Emit Nat :=
  match a.ref with
  | .lit v => push (.literal v)
  | .reg i => pure i
  | .blank => failure

def bool (x : Atom) : Emit Unit := guard (accepts bit x.ty)
def scalar (v : Data) : Emit Atom := need (atom v)
def binaryOp (op : Binary) (a b : Atom) : Emit Atom := do
  guard (a.tag == b.tag)
  if a.tag != 0 then guard (op == .eq || op == .ne)
  let ty ← need (combine op a.ty b.ty)
  if let (.lit x,.lit y) := (a.ref,b.ref) then return lit (calculate op x y) ty.bit
  let l ← slot a
  let r ← slot b
  emit ty (.binary op l r)

def invert (a : Atom) : Emit Atom := do
  bool a
  match a.ref with
  | .lit v => return lit (1-v) true
  | .reg i => emit bit (.inv i)
  | .blank => failure

def paths (g c : Atom) : Emit (Atom × Atom) := do
  let no ← invert c
  if g == truth then return (c,no)
  let yes ← binaryOp .and g c
  return (yes,← binaryOp .and g no)

def obligation (make : Nat → Instr) (g c : Atom) : Emit Unit := do
  bool c
  let test ← match g.ref with
    | .lit 1 => pure c
    | .lit _ => pure truth
    | _ => do binaryOp .or (← invert g) c
  let _ ← push (make (← slot test))
  pure ()

/-- Visit leaves in declaration order. The first argument supplies field
    names even when the initializer used a different order. -/
def zipData (f : Atom → Atom → Emit Atom) : Nat → Data → Data → Emit Data
  | 0, _, _ => failure
  | _+1, .one a, .one b => do
    guard (a.tag == b.tag)
    return .one {(← f a b) with tag := a.tag}
  | n+1, .array xs, .array ys => do
    guard (xs.length == ys.length)
    let zs ← (xs.zip ys).mapM fun (a,b) => zipData f n a b
    return .array zs
  | n+1, .record t xs, .record u ys => do
    guard (t == u && xs.length == ys.length)
    let zs ← (xs.zip ys).mapM fun ((k,a),(j,b)) => do
      guard (k == j)
      return (k,← zipData f n a b)
    return .record t zs
  | _, _, _ => failure

def select (c a b : Atom) : Emit Atom := do
  guard (a.ty.bit == b.ty.bit)
  if a == b || c.ref == .lit 1 then return a
  if c.ref == .lit 0 then return b
  let test ← slot c
  let yes ← slot a
  let no ← slot b
  let t := ⟨a.ty.bit,min a.ty.lo b.ty.lo,max a.ty.hi b.ty.hi⟩
  emit t (.select test yes no)

def choose (c : Atom) (a b : Data) : Emit Data := do
  bool c
  zipData (select c) 8 a b

def indexOK (i : Atom) (xs : List Data) : Emit Unit :=
  guard (!i.ty.bit && i.tag == 0 && 0 ≤ i.ty.lo && i.ty.hi < xs.length)

def indexed (v : Data) (i : Atom) : Emit Data := do
  let .array xs := v | failure
  indexOK i xs
  if let .lit k := i.ref then return ← need xs[k.toNat]?
  let some x := xs.head? | failure
  xs.zipIdx.tail.foldlM (fun acc (item,j) => do
    let eq ← binaryOp .eq i (lit j)
    choose eq item acc) x

inductive Position where
  | field (name : Nat)
  | index (i : Atom)

def updated (m : Table) (op : Option Binary) (v : Data) : List Position → Data → Emit Data
  | [], old => do
    if let some k := op then
      return .one (← binaryOp k (← scalar old) (← scalar v))
    guard (like old v)
    return v
  | .field k :: ks, .record tag fields => do
    guard ((fields.lookup k).isSome)
    let items ← fields.mapM fun (j,x) => do
      if j == k then return (j,← updated m op v ks x)
      return (j,x)
    let val := Data.record tag items
    guard (conforms (← need (m.types.lookup tag)) val)
    return val
  | .index i :: ks, .array xs => do
    indexOK i xs
    let ys ← xs.zipIdx.mapM fun (x,j) => do
      if let .lit idx := i.ref then
        if idx.toNat == j then return ← updated m op v ks x
        return x
      let test ← binaryOp .eq i (lit j)
      let val ← updated m op v ks x
      choose test val x
    return .array ys
  | _, _ => failure

structure Binding where
  id : Nat
  value : Data
  writable : Bool
  ty : Option Data

abbrev Scope := List Binding
def lookup (env : Scope) (n : Nat) : Option Data :=
  (env.find? fun b => b.id == n).map Binding.value

def insert (env : Scope) (id : Nat) (v : Data) (writable : Bool) (ty : Option Data) : Emit Scope := do
  guard (env.length < 256 && (lookup env id).isNone)
  if let some t := ty then guard (conforms t v)
  return env ++ [⟨id,v,writable,ty⟩]

def join (c : Atom) (base a b : Scope) : Emit Scope := do
  guard (a.length == b.length && base.length == a.length)
  (base.zip (a.zip b)).mapM fun (original,l,r) => do
    guard (l.id == r.id && original.id == l.id)
    if !l.writable then return original
    return {l with value := ← choose c l.value r.value}

/-- A distinct internal key for the value of a state variable after the
    transaction. Negative or zero packed names cannot occur in the source.
    Packed identifier bytes have their top bit clear and are nonzero. -/
def staged (k : Nat) := k * 128
end ClockwingFront.Functions
