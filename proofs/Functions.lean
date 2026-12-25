/- Turn a selected function and its activation contract into an Image.
   Layout, operation order, lexical scope, arithmetic bounds, state and
   the fallback all follow from source bytes alone. -/
import FunctionCode
import Horizon
set_option autoImplicit false
namespace ClockwingFront
namespace Functions
open ClockwingIR

def port (fs : List Field) (ty : Ty) (seed : Int) : Option Field := do
  let addr := match fs with
    | [] => 0
    | f :: _ => f.addr + f.width
  let width := if ty.bit then 1 else 4
  guard (addr + width ≤ 128)
  return ⟨addr,width,ty.lo,ty.hi,seed⟩

def input (t _ : Atom) : Emit Atom := do
  let g ← get
  let f ← need (port g.inputs t.ty 0)
  set {g with inputs := f::g.inputs}
  emit t.ty (.input f.addr f.low f.high t.ty.bit)

def output (t init : Atom) : Emit Atom := do
  let g ← get
  let seed ← need (number init)
  let f ← need (port g.outputs t.ty seed)
  set {g with outputs := f::g.outputs}
  return init

def saved (h : Header) (path : List Nat) (t init : Atom) : Emit Atom := do
  let g ← get
  let seed ← need (number init)
  let k ← cell h ⟨path,g.cells.length,0⟩ t.ty seed
  emit t.ty (.old k t.ty.lo t.ty.hi seed)

def nextCell (t a : Atom) : Emit Atom := do
  let g ← get
  set {g with nextIndex := g.nextIndex+1}
  emit t.ty (.next g.nextIndex (← slot a) t.ty.lo t.ty.hi)

def publish (t a : Atom) : Emit Atom := do
  let g ← get
  let f ← need g.outputs.reverse[g.outIndex]?
  set {g with outIndex := g.outIndex+1}
  emit t.ty (.write f.addr (← slot a) t.ty.lo t.ty.hi t.ty.bit f.seed)

/-- A stored optional has a presence flag followed by the payload.
    Its flag belongs under the outer flags but not under itself. -/
def guards : Nat → Data → List TagTest → Option Payloads
  | 0,_,_ => none
  | _+1,.one a,tags => do
    let .reg i := a.ref | none
    return if tags.isEmpty then [] else [(i,tags)]
  | d+1,.array xs,tags => do return (← xs.mapM fun x => guards d x tags).flatten
  | d+1,.record 0 [(0,.one a),(1,x)],tags => do
    let .reg i := a.ref | none
    let inner ← guards d x (tags ++ [(i,1)])
    return if tags.isEmpty then inner else (i,tags) :: inner
  | d+1,.record 1 ((0,.one a)::xs),tags => do
    let .reg i := a.ref | none
    let inner ← xs.mapM fun (k,x) => do
      guard (0 < k && k ≤ 32)
      guards d x (tags ++ [(i,Int.ofNat (k-1))])
    return if tags.isEmpty then inner.flatten else (i,tags) :: inner.flatten
  | d+1,.record _ xs,tags => do return (← xs.mapM fun e => guards d e.2 tags).flatten

def recordWriters (v : Data) : Emit Unit := do
  let fields ← need (guards 8 v [])
  let log := (← get).reuse
  let mapped := if log.enabled then
      let locate := Reuse.index log.count log.slots
      fields.map fun (i,tags) => (locate i,tags.map fun (j,k) => (locate j,k))
    else fields
  modify fun r => {r with payloads := r.payloads ++ mapped}

def initCells (h : Header) (path : List Nat) (f : Function) (scope : Scope) : Emit Scope :=
  f.cells.foldlM (fun env (k,t,v) => do
    let current ← zipData (saved h path) 8 t v
    insert env k current true (some t)) scope

def stage (f : Function) (env checks : Scope) (base : Nat) : Emit Scope := do
  let g ← get
  set {g with nextIndex := base}
  let next ← f.cells.foldlM (fun vars (k,t,_) => do
    let x ← need (lookup env k)
    let after ← zipData nextCell 8 t x
    recordWriters after
    insert vars (staged k) after false none) checks
  let last ← get
  set {last with nextIndex := last.cells.length}
  return next

/-- Resolving a name discards all later declarations and the callee
    itself. The body can only invoke strictly earlier definitions. -/
def resolve (id : Nat) : List Function → Option (Function × List Function)
  | [] => none
  | f :: fs => if f.id == id then some (f,fs) else resolve id fs

def parameter (t a : Atom) : Emit Atom := do
  if t.ty == a.ty then return a
  match a.ref with
  | .lit v => emit t.ty (.literal v)
  | .reg _ => return {a with ty := t.ty}
  | .blank => failure

/-- A pure call has no storage capability. Some [] is the entry.
    A named step extends the parent's lexical path exactly once. -/
abbrev Apply := Nat → List Data → Atom → Option (List Nat) → Option Atom → Emit Data

/-- A restart applies to the whole instance tree. A child's own predicate
    can request another restart but cannot cancel one from an ancestor. -/
def restartAt : Option Atom → Option Atom → Emit (Option Atom)
  | none, flag | flag, none => pure flag
  | some p, some q => do return some (← binaryOp .or p q)

/-- Check the invariant on the physical store before projecting this
    activation. Never overwrite an old register or change a sibling. -/
def onRestart (f : Function) (frame stored : Scope) : Option Atom → Emit Scope
  | none => pure stored
  | some c => f.cells.foldlM (fun acc (k,t,v) => do
      let old ← need (lookup stored k)
      insert acc k (← choose c v old) true (some t)) frame

-- Keep this continuation separate. Inlining the remainder of the
-- function in each of the staging and publication cases multiplies
-- the work done by Lean's native compiler on a stand-alone certificate.
def completeCall (ev : Evaluation) (f : Function) (g : Atom) (path : Option (List Nat))
    (before : Graph) (vars old : Scope) (res : Data) : Emit Data := do
  let root := path == some []
  let start := if root then 0 else before.size
  -- Path refinement can change a local's static range. The postcondition
  -- receives the original child return, never the projected alias.
  let exports ← vars.foldlM (fun env b => do
    if let some x := b.returned then
      insert env (produced b.id) x false none
    else pure env) old
  let post ← insert exports (key "result") res false none
  for x in f.post do
    let c ← scalar (← ev post g x)
    obligation (if root then .ensure else .check) g c
  let current ← get
  if let some cap := f.cap then guard (current.size - start ≤ cap)
  if path.isSome && !root then
    guard (before.cells.length < current.cells.length)
    let node : Call := ⟨path.getD [],f.id,before.size,current.size,
      before.cells.length,current.cells.length,[],[]⟩
    set {current with calls := node::current.calls}
  let last ← get
  let reuse := {last.reuse with active := before.reuse.active, scopeId := before.reuse.scopeId}
  set {last with literals := before.literals, reuse}
  return res

/-- Rebuild the predicate environment at each boundary. Only local cells,
    the size parameter, earlier constants and builtins are available. -/
def invariantChecks (f : Function) (scope : Scope) (post : Bool) : Emit (List Nat) := do
  if f.invariants.isEmpty then return []
  let fixed ← match f.dimension with
    | none => pure []
    | some (k,n) => insert [] k (.one (lit n)) false none
  let env ← f.cells.foldlM (fun acc (k,_,_) => do
    let x ← need (lookup scope (if post then staged k else k))
    insert acc k x false none) fixed
  f.invariants.mapM fun t => do
    let c ← scalar (← eval f.declared (fun _ _ _ => failure) env 64 truth t)
    obligation (if post then .ensure else .require) truth c
    return (← get).size - 1

def publishCall (ev : Evaluation) (f : Function) (g : Atom) (path : Option (List Nat))
    (entering : List Nat)
    (before : Graph) (vars scope : Scope) (v : Data) : Emit Data := do
  let root := path == some []
  guard (conforms f.out v)
  let old ← if path.isSome then stage f vars scope before.cells.length else pure scope
  let leaving ← invariantChecks f old true
  modify fun r => {r with invariants := (entering.zip leaving).reverse ++ r.invariants}
  let res ← if root then zipData publish 8 f.out v else pure v
  if root then recordWriters res
  completeCall ev f g path before vars old res

def operandKey (a : Atom) : Option (Bool × Int) :=
  match a.ref with
  | .lit v => some (false,v)
  | .reg i => some (true,Int.ofNat i)
  | .blank => none

def context (before : Graph) (f : Function) (g : Atom) (args : List Data)
    (instanceCall : Bool) : Option Reuse.Log := do
  let log := before.reuse
  let owner := if instanceCall then before.invoked else log.scopeId
  let active ← if f.shared then do
      let terms ← args.mapM atoms
      let values ← (g :: terms.flatten).mapM operandKey
      pure (some (⟨owner,f.id,values⟩ : Reuse.Key))
    else pure none
  return {log with scopeId := owner, active}

def applyFunction (h : Header) (applyEarlier : Apply) (f : Function)
    (args : List Data) (g : Atom) (path : Option (List Nat)) (restart : Option Atom) : Emit Data := do
  let m := f.declared
  let before ← get
  let root := path == some []
  guard (before.invoked < 128 && (path.isSome || f.cells.isEmpty))
  let reuse ← need (context before f g args path.isSome)
  set {before with invoked := before.invoked + 1, literals := [], reuse}
  guard (args.length == f.args.length)
  let fixed ← match f.dimension with
    | none => pure []
    | some (k,n) => insert [] k (.one (lit n)) false none
  let frame ← (f.args.zip args).foldlM (fun acc ((k,ty),v) => do
    guard (conforms ty v)
    insert acc k (← zipData parameter 8 ty v) false (some ty)) fixed
  let scope ← initCells h (path.getD []) f frame
  let call : Invoke := fun id xs on => applyEarlier id xs on none none
  let step : Option Step := if f.shared then none else path.map fun here => fun name id xs flag => do
    let active ← restartAt restart flag
    applyEarlier id xs truth (some (here ++ [name])) active
  let ev : Evaluation := fun env => eval m call env 64
  let entering ← invariantChecks f scope false
  let scope ← onRestart f frame scope restart
  for x in f.pre do
    let c ← scalar (← ev scope g x)
    obligation (if root then .require else .check) g c
  let scope ← (f.invariants ++ f.pre).foldlM (fun acc x => refinePath m acc x true) scope
  let code ← need (Flow.lower f)
  let (vars,some v) ← block m ev step 32 scope g true code | failure
  publishCall ev f g path entering before vars scope v

def invoke (h : Header) : Nat → List Function → Apply
  | 0 => fun _ _ _ _ _ _ => failure
  | n+1 => fun fs id args g path restart => do
    let (f,earlier) ← need (resolve id fs)
    applyFunction h (invoke h n earlier) f args g path restart

def run (doc : Module) (h : Header) (fallback : Data) : Emit Unit := do
  let (f,fs) ← need (resolve h.name doc.functions)
  guard (conforms f.out fallback)
  let args ← f.args.mapM fun (_,ty) => zipData input 8 ty ty
  let _ ← zipData output 8 f.out fallback
  let _ ← applyFunction h (invoke h 11 fs) f args truth (some []) none
  let state ← get
  guard (state.outIndex == state.outputs.length && state.nextIndex == state.cells.length)

def historyOf (doc : Module) (h : Header) : Option Nat :=
  (resolve h.name doc.functions).bind fun p => p.1.history

def respects (bound : Option Nat) (code : List Instr) : Bool :=
  match bound with
  | none => true
  | some n => ClockwingHorizon.accepts n code

/-- A source expansion before and after the assignment of physical slots.
    The unrestricted list is a proof object, never guest memory. -/
structure Expansion where
  program : Image
  original : List Instr
  numbers : List Nat
  enabled : Bool

def plain (i : Image) : Expansion := ⟨i,i.code,List.range i.code.length,false⟩

def expandBoth (doc : Module) (h : Header) (fallback : Data) : Option Expansion := do
  let enabled := doc.functions.any (·.shared)
  let (_,g) ← (run doc h fallback).run {reuse := {enabled}}
  guard (respects (historyOf doc h) g.ops.reverse)
  let i : Image := ⟨h,g.ops.reverse,g.inputs.reverse,g.outputs.reverse,g.cells.reverse,
          g.owners.reverse,g.calls.reverse,[],g.payloads,g.invariants.reverse⟩
  if enabled then
    return ⟨i,g.reuse.instructions.reverse,g.reuse.slots.reverse,true⟩
  return plain i

def elaborate (doc : Module) (h : Header) (fallback : Data) : Option Image :=
  (expandBoth doc h fallback).map Expansion.program

theorem elaborated {doc : Module} {h : Header} {fallback : Data} {i : Image}
    (ok : elaborate doc h fallback = some i) :
    i.header = h ∧ respects (historyOf doc h) i.code = true := by
  unfold elaborate expandBoth at ok
  cases runEq : (run doc h fallback).run {reuse := {enabled := doc.functions.any (·.shared)}} with
  | none => simp [runEq] at ok
  | some pair =>
    rcases pair with ⟨_,g⟩
    simp only [runEq,Option.bind_eq_bind,Option.bind_some] at ok
    cases decision : respects (historyOf doc h) g.ops.reverse <;>
      cases enabled : doc.functions.any (·.shared) <;>
      simp [decision,enabled,plain,guard,failure,Alternative.failure] at ok <;>
      subst i <;> exact ⟨rfl,decision⟩

def selected (source : List Nat) : Option Expansion := do
  let (doc,h,fallback) ← parse source
  expandBoth doc h fallback

def read (source : List Nat) : Option Image := do
  let (doc,h,fallback) ← parse source
  elaborate doc h fallback

end Functions

def read (source : List Nat) : Option Image := readTask source <|> Functions.read source
end ClockwingFront
