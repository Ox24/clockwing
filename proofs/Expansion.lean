/- Independent static semantics. Calls elaborate by interpreting the body
   under fresh, lexical bindings. In particular no template register offsets
   from the Rust implementation are consulted. -/
import Syntax
import Templates

namespace ClockwingFront
open ClockwingIR

def accepts (t u : Ty) : Bool :=
  t.bit == u.bit && t.lo ≤ u.lo && u.hi ≤ t.hi

def combine (op : Binary) (a b : Ty) : Option Ty := do
  guard (a.bit == b.bit)
  match op with
  | .eq | .ne => return bit
  | .and | .or => guard a.bit; return bit
  | _ =>
    guard (!a.bit)
    match op with
    | .lt | .gt | .le | .ge => return bit
    | _ =>
      if let .div := op then guard (b.hi < 0 || 0 < b.lo)
      let f := calculate op
      let x := f a.lo b.lo
      let y := f a.hi b.lo
      let z := f a.lo b.hi
      let w := f a.hi b.hi
      signed (min (min x y) (min z w)) (max (max x y) (max z w))

structure Value where
  slot : Nat
  ty : Ty

inductive Target
  | state (cell : Nat)
  | output (addr : Nat) (fallback : Int)
  | port

structure Destination where
  target : Target
  ty : Ty

abbrev Bindings := List (Nat × Value)

/-- No field has key zero. Parent frames are unavailable in a callee. -/
structure Frame where
  path : List Nat := []
  arguments : Bindings := []
  names : List Nat := []
  values : List ((Nat × Nat) × Value) := []
  destinations : List (Nat × Destination) := []
  staged : Bindings := []
  inputs : List Nat := []
  exports : List Nat := []
  started : Bool := false
  post : Bool := false

def Frame.claim (f : Frame) (key : Nat) : Option Frame :=
  if f.names.contains key then none else some { f with names := key::f.names }

def Frame.bind (f : Frame) (name : Nat) (v : Value) : Frame :=
  { f with values := ((name,0),v)::f.values }

def Frame.output (f : Frame) (name : Nat) (t : Target) (ty : Ty) : Frame :=
  { f with destinations := (name,⟨t,ty⟩)::f.destinations }

/-- Scalar cells carry their source scope and role. Roles 1, 2 and 3
    denote an edge history, a delay count and its first sample offset. -/
structure Owner where
  path : List Nat
  name : Nat
  role : Nat
deriving DecidableEq

structure Call where
  path : List Nat
  block : Nat
  beginSlot : Nat
  endSlot : Nat
  beginCell : Nat
  endCell : Nat
  inputs : List (Nat × Nat)
  outputs : List (Nat × Nat)
deriving DecidableEq

structure Delay where
  start : Nat
  source : Nat
  cell : Nat
  duration : Nat
  cap : Nat
  limit : Option Nat
deriving DecidableEq

/-- Writer slot and its required (tag writer, case value) pairs, outermost first.
    This is derived from source types and the stored value, never supplied
    by a caller. The guest layout and instruction stream do not use it. -/
abbrev TagTest := Nat × Int
abbrev Payloads := List (Nat × List TagTest)

structure Graph where
  payloads : Payloads := []
  ops : List Instr := []
  size : Nat := 0
  inputs : List Field := []
  outputs : List Field := []
  cells : List Field := []
  owners : List Owner := []
  calls : List Call := []
  delays : List Delay := []
  invariants : List (Nat × Nat) := []
  steps : Nat := 0
  invoked : Nat := 0
  literals : List (Int × Nat) := []
  nextIndex : Nat := 0
  outIndex : Nat := 0

abbrev Emit := StateT Graph Option

def need {α : Type} : Option α → Emit α
  | none => failure
  | some a => pure a

def push (op : Instr) : Emit Nat := do
  let g ← get
  guard (g.size < 256)
  set { g with ops := op::g.ops, size := g.size+1 }
  return g.size

def cell (h : Header) (owner : Owner) (ty : Ty) (seed : Int) : Emit Nat := do
  let g ← get
  let n := g.cells.length
  guard (n < if h.jitter.isSome then 14 else 16)
  set { g with cells := ⟨n,1,ty.lo,ty.hi,seed⟩::g.cells, owners := owner::g.owners }
  return n

def evaluate (f : Frame) : Expr → Emit Value
  | .const ty n => do return ⟨← push (.literal n), ty⟩
  | .read n port => need (f.values.lookup (n,port))
  | .staged n => do
    guard f.post
    need (f.staged.lookup n)
  | .invert x => do
    let a ← evaluate f x
    guard a.ty.bit
    return ⟨← push (.inv a.slot),bit⟩
  | .apply op x y => do
    let a ← evaluate f x
    let b ← evaluate f y
    let ty ← need (combine op a.ty b.ty)
    return ⟨← push (.binary op a.slot b.slot), ty⟩
  | .mux c x y => do
    let test ← evaluate f c
    let a ← evaluate f x
    let b ← evaluate f y
    guard (test.ty.bit && a.ty.bit == b.ty.bit)
    let ty : Ty := ⟨a.ty.bit, min a.ty.lo b.ty.lo, max a.ty.hi b.ty.hi⟩
    return ⟨← push (.select test.slot a.slot b.slot), ty⟩

def field (ty : Ty) (addr : Nat) (seed : Int) : Field :=
  ⟨addr,if ty.bit then 1 else 4,ty.lo,ty.hi,seed⟩

def input (f : Frame) (name : Nat) (ty : Ty) (addr : Option Nat) : Emit Frame := do
  let s ← need (f.claim name)
  if f.path.isEmpty then
    let a ← need addr
    let k ← push (.input a ty.lo ty.hi ty.bit)
    modify fun g => {g with inputs := field ty a 0 :: g.inputs}
    return s.bind name ⟨k,ty⟩
  else
    guard (addr.isNone && f.inputs.length < 32)
    let v ← need (f.arguments.lookup name)
    guard (accepts ty v.ty)
    return {s.bind name ⟨v.slot,ty⟩ with inputs := name::f.inputs}

def output (f : Frame) (name : Nat) (ty : Ty) (port : Option (Nat × Int)) : Emit Frame := do
  let s ← need (f.claim name)
  if f.path.isEmpty then
    let (a,seed) ← need port
    modify fun g => {g with outputs := field ty a seed :: g.outputs}
    return s.output name (.output a seed) ty
  else
    guard (port.isNone && f.exports.length < 32)
    return {s.output name .port ty with exports := name::f.exports}

def assign (f : Frame) (write : Bool) (name : Nat) (e : Expr) : Emit Frame := do
  let d ← need (f.destinations.lookup name)
  guard (f.staged.lookup name).isNone
  let v ← evaluate f e
  guard (accepts d.ty v.ty)
  let t := d.ty
  let slot ← match d.target with
    | .port => do guard write; pure v.slot
    | .output a seed => do guard write; push (.write a v.slot t.lo t.hi t.bit seed)
    | .state c => do guard (!write); push (.next c v.slot t.lo t.hi)
  return {f with started := true, staged := (name,⟨slot,t⟩)::f.staged}

def test (f : Frame) (e : Expr) (req post : Bool) : Emit Frame := do
  guard (!req || !f.started)
  let a ← evaluate {f with post} e
  guard a.ty.bit
  -- Block requirements become checks at the call, never assumptions.
  let op : Instr := if req && f.path.isEmpty then .require a.slot
    else if post then .ensure a.slot else .check a.slot
  let _ ← push op
  return {f with post, started := f.started || !req}

end ClockwingFront

namespace ClockwingFront
open ClockwingIR ClockwingBlocks

def edge (h : Header) (f : Frame) (rise : Bool) (n : Nat) (expr : Expr) : Emit Frame := do
  let s ← need (f.claim n)
  guard h.jitter.isSome
  let v ← evaluate f expr
  guard v.ty.bit
  let k ← cell h ⟨f.path,n,1⟩ bit 0
  let b := (← get).size
  let _ ← (edgeTemplate rise b v.slot k).mapM push
  return {s.bind n ⟨b+2,bit⟩ with started := true}

def delay (h : Header) (f : Frame) (n : Nat) (expr : Expr) (d : Nat)
    (lim : Option Nat) : Emit Frame := do
  let s ← need (f.claim n)
  let j ← need h.jitter
  let v ← evaluate f expr
  guard (v.ty.bit && d > 0)
  let q := (d+j+h.period-1)/h.period
  guard (q+1 ≤ 2147483647 && q*h.period+j ≤ 2147483647)
  let k ← cell h ⟨f.path,n,2⟩ ⟨false,0,q⟩ 0
  let _ ← cell h ⟨f.path,n,3⟩ ⟨false,0,j⟩ 0
  let b := (← get).size
  let _ ← (delayTemplate b v.slot k h.period j d q).mapM push
  modify fun g => {g with delays := ⟨b,v.slot,k,d,q,lim⟩::g.delays}
  return {s.bind n ⟨b+13,bit⟩ with started := true}

def actual (f : Frame) (args : Bindings) (arg : Nat × Expr) : Emit Bindings := do
  guard (args.lookup arg.1).isNone
  let v ← evaluate f arg.2
  return (arg.1,v)::args

/-- Declarations are searched newest first. Only earlier definitions are
    visible from inside a definition. This also excludes mutual recursion. -/
def resolve (name : Nat) : Library → Option (Body × Library)
  | [] => none
  | (key,body) :: rest => if name == key then some (body,rest) else resolve name rest

def ordered (names : List Nat) (values : Bindings) : Option (List (Nat × Nat)) :=
  names.reverse.mapM fun k => do return (k,(← values.lookup k).slot)

def Frame.complete (f : Frame) : Bool :=
  f.staged.length == f.destinations.length && f.arguments.length == f.inputs.length &&
    (f.path.isEmpty || !f.exports.isEmpty)

abbrev Run := Library → Frame → Body → Emit Frame

def applyBlock (run : Run) (defs : Library) (f : Frame) (name block : Nat)
    (args : List (Nat × Expr)) : Emit Frame := do
  let s ← need (f.claim name)
  let (body,visible) ← need (resolve block defs)
  let arguments ← args.foldlM (actual f) []
  let before ← get
  let path := f.path ++ [name]
  let sub ← run visible {path,arguments} body
  let after ← get
  guard (sub.complete && after.calls.length < 64)
  let inputs ← need (ordered sub.inputs sub.arguments)
  let outputs ← need (ordered sub.exports sub.staged)
  let call : Call := ⟨path,block,before.size,after.size,
                      before.cells.length,after.cells.length,inputs,outputs⟩
  set {after with calls := call::after.calls}
  let exposed ← need (sub.exports.mapM fun k => do return ((name,k), ← sub.staged.lookup k))
  return {s with started := true, values := exposed ++ s.values}

def lower (h : Header) (run : Run) (defs : Library) (f : Frame) (stmt : Statement) : Emit Frame := do
  if let .ensure e := stmt then return ← test f e false true
  guard (!f.post)
  match stmt with
  | .input n t a => input f n t a
  | .output n t a => output f n t a
  | .state n ty seed =>
    let s ← need (f.claim n)
    let k ← cell h ⟨f.path,n,0⟩ ty seed
    let r ← push (.old k ty.lo ty.hi seed)
    return (s.bind n ⟨r,ty⟩).output n (.state k) ty
  | .letVal n e =>
    let s ← need (f.claim n)
    return s.bind n (← evaluate f e)
  | .assign write n e => assign f write n e
  | .require e => test f e true false
  | .check e => test f e false false
  | .ensure _ => failure
  | .edge rising n e => edge h f rising n e
  | .delay n e d limit => delay h f n e d limit
  | .use n block args => applyBlock run defs f n block args

def expand (h : Header) : Nat → Run
  | 0 => fun _ _ _ => failure
  | depth+1 => fun defs f body => body.foldlM (lower h (expand h depth) defs) f

/-- Check each definition in isolation, including unreachable declarations.
    Dummy arguments have their full declared types. Their slots count
    against the independent bound on a definition, never the task budget. -/
def checkDefinition (h : Header) (visible : Library) (d : Nat × Body) : Emit Unit := do
  if let some j := h.jitter then
    let _ ← push (.clock j)
    pure ()
  let args ← d.2.foldlM (fun (xs : Bindings) row => do
    if let .input name ty none := row then
      let k ← push (.input xs.length ty.lo ty.hi ty.bit)
      return (name,⟨k,ty⟩)::xs
    return xs) []
  let frame ← expand h 13 visible {path := [d.1], arguments := args} d.2
  guard frame.complete

def definitions (h : Header) : Library → Bool
  | [] => true
  | d :: earlier => ((checkDefinition h earlier d).run {}).isSome && definitions h earlier

def run (doc : Document) : Emit Unit := do
  guard (definitions doc.header doc.defs.reverse)
  if let some j := doc.header.jitter then
    let _ ← push (.clock j)
    pure ()
  let f ← expand doc.header 13 doc.defs.reverse {} doc.body
  guard (f.complete && !(← get).outputs.isEmpty)

/-- The part of the expansion used for translation validation. Calls appear
    in postorder. The order of the physical fields is declaration order. -/
structure Image where
  header : Header
  code : List Instr
  inputs : List Field
  outputs : List Field
  states : List Field
  owners : List Owner
  calls : List Call
  delays : List Delay
  payloads : Payloads
  invariants : List (Nat × Nat)
deriving DecidableEq

def elaborate (doc : Document) : Option Image := do
  let (_,g) ← (run doc).run {}
  return ⟨doc.header,g.ops.reverse,g.inputs.reverse,g.outputs.reverse,g.cells.reverse,
          g.owners.reverse,g.calls.reverse,g.delays.reverse,[],[]⟩

def readTask (source : List Nat) : Option Image := lex source >>= parse >>= elaborate

end ClockwingFront
