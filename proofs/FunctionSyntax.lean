/- Structured statements, lexical declarations, contracts and activation.
   Parse function bodies without executing them. Scopes are checked by the
   interpreter when an entry calls a definition. -/
import FunctionExpr
set_option autoImplicit false
namespace ClockwingFront.Functions
open ClockwingIR

inductive Part where
  | index (x : Term)
  | field (n : Nat)

inductive Update where
  | op (k : Binary)
  | remainder

inductive Command where
  | jump (stop : Bool)
  | step (alias : Nat) (ty : Option Data) (callee : Nat) (args : List Term) (restart : Option Term)
  | bind (n : Nat) (writable : Bool) (ty : Option Data) (x : Term)
  | assign (n : Nat) (path : List Part) (op : Option Update) (x : Term)
  | test (x : Term)
  | loop (n : Nat) (a : Term) (b : Option Term) (body : List Command)
  | bounded (c : Term) (limit : Nat) (body : List Command)
  | branch (c : Term) (yes no : List Command)
  | dispatch (x : Term) (arms : List (Atom × Option Nat × List Command))
  | optional (x : Term) (k : Nat) (yes no : List Command)
  | exit (x : Term)

abbrev Commands := List Command
abbrev BlockReader := Seq → Option Commands

structure Function where
  id : Nat
  args : Bind
  out : Data
  cap : Option Nat
  history : Option Nat
  pre : List Term
  post : List Term
  cells : List (Nat × Data × Data)
  invariants : List Term
  code : Commands
  /-- Immutable declaration environment. Later declarations cannot change a body. -/
  declared : Table
  dimension : Option (Nat × Nat) := none
  shared : Bool := false

structure Module where
  table : Table := {}
  functions : List Function := []
  names : List Nat := []
  interfaces : List (Nat × List Nat) := []
  closedCount : Nat := 0

def semicolon : Seq → Option Seq
  | t::ts => if same (sym ";") t then some ts else none
  | [] => none

def rhs (m : Table) (xs : Seq) : Option (Term × Seq) := do
  let (t,rest) ← expr m xs
  return (t,← semicolon rest)

def initializer (m : Table) (xs : Seq) : Option (Data × Seq) := do
  let eq :: tail := xs | none
  guard (same (sym "=") eq)
  let (x,rest) ← initial m tail
  return (x,← semicolon rest)

def lhs (m : Table) (rev : List Part) : Seq → Option (List Part × Option Update × Seq)
  | [] => none
  | .arr i :: tail => do lhs m (.index (← closed (expr m) i)::rev) tail
  | t :: ts => do
    if same (sym ".") t then
      let k :: tail := ts | none
      lhs m (.field (← name k)::rev) tail
    else
      guard (rev.length ≤ 8)
      if same (sym "=") t then return (rev.reverse,none,ts)
      let op ← if same (sym "+=") t then some (Update.op .add)
        else if same (sym "-=") t then some (.op .sub)
        else if same (sym "*=") t then some (.op .mul)
        else if same (sym "/=") t then some (.op .div)
        else if same (sym "%=") t then some .remainder
        else none
      return (rev.reverse,some op,ts)

def branch (m : Table) (parse : BlockReader) : Nat → Seq → Option (Command × Seq)
  | 0, _ => none
  | n+1, xs => do
    let (c,.body yes::tail) ← expr m xs | none
    let a ← parse yes
    if let e::y::rest := tail then
      if same (kw "else") e then
        if let .body no := y then return (.branch c a (← parse no),rest)
        guard (same (kw "if") y)
        let (b,ys) ← branch m parse n rest
        return (.branch c a [b],ys)
    return (.branch c a [],tail)

def command (m : Table) (parse : BlockReader) (t : Tree) (xs : Seq) : Option (Command × Seq) := do
  if same (kw "if") t then return ← branch m parse 17 xs
  if same (kw "match") t then
    let (x,.body items::tail) ← expr m xs | none
    let readArm : BlockReader := fun ts => do
      let [.body commands] := ts | none
      parse commands
    if let k :: _ := items then
      if same (kw "some") k || same (kw "none") k then
        let (id,yes,no) ← optionArms m readArm items
        return (.optional x id yes no,tail)
    return (.dispatch x (← arms m (fun b ts => do return (b,← readArm ts)) items),tail)
  if same (kw "while") t then
    let (c,k::args) ← expr m xs | none
    guard (same (kw "limit") k)
    let (n,.body loop::rest) ← Static.count m args | none
    guard (1 ≤ n && n ≤ 128)
    return (.bounded c n (← parse loop),rest)
  if same (kw "for") t then
    let k :: i :: ys := xs | none
    guard (same (kw "in") i)
    let id ← localName m k
    let (a,tok::ts) ← expr m ys | none
    if let .body loop := tok then return (.loop id a none (← parse loop),ts)
    guard (same (sym "..") tok)
    let (b,.body loop::rest) ← expr m ts | none
    return (.loop id a (some b) (← parse loop),rest)
  if same (kw "break") t || same (kw "continue") t then
    let [] ← semicolon xs | none
    return (.jump (same (kw "break") t),[])
  if same (kw "assert") t || same (kw "return") t then
    let (e,rest) ← rhs m xs
    if same (kw "assert") t then return (.test e,rest)
    guard rest.isEmpty
    return (.exit e,[])
  if same (kw "let") t || same (kw "var") t then
    let k :: tail := xs | none
    let (ty,eq::ts) ← annotation m tail | none
    guard (same (sym "=") eq)
    if let tag :: args := ts then
      if same (kw "step") tag then
        guard (same (kw "let") t)
        let (.invoke id params,rest) ← expr m args | none
        let alias ← localName m k
        if let r::i::tail := rest then
          if same (kw "restart") r && same (kw "if") i then
            let (condition,ys) ← rhs m tail
            return (.step alias ty id params (some condition),ys)
        return (.step alias ty id params none,← semicolon rest)
    let (e,ys) ← rhs m ts
    return (.bind (← localName m k) (same (kw "var") t) ty e,ys)
  let id ← name t
  let (path,op,ys) ← lhs m [] xs
  let (e,tail) ← rhs m ys
  return (.assign id path op e,tail)

def many (m : Table) (parse : BlockReader) : Nat → Commands → BlockReader
  | _, rev, [] => some rev.reverse
  | 0, _, _ => none
  | n+1, rev, t :: xs => do
    let (x,tail) ← command m parse t xs
    many m parse n (x::rev) tail

def body (m : Table) : Nat → BlockReader
  | 0 => fun _ => none
  | n+1 => fun xs => many m (body m n) xs.length [] xs

def stateRows (m : Table) : Nat → List (Nat × Data × Data) → Seq →
    Option (List (Nat × Data × Data) × Seq)
  | 0, _, _ => none
  | n+1, rev, tag::k::col::ts => do
    if !same (kw "state") tag then return (rev.reverse,tag::k::col::ts)
    guard (same (sym ":") col)
    let (ty,r) ← typeOf m 8 ts
    let (v,rest) ← initializer m r
    guard (conforms ty v)
    stateRows m n ((← localName m k,ty,v)::rev) rest
  | _+1, rev, ts => some (rev.reverse,ts)

def conditions (m : Table) (tag : Token) (rev : List Term) : Seq → Option (List Term × Seq)
  | k :: .body xs :: rest => do
    if !same tag k then return (rev.reverse,k::.body xs::rest)
    conditions m tag ((← closed (expr m) xs)::rev) rest
  | ts => some (rev.reverse,ts)

def function (m : Table) (id : Nat) (xs : Seq) (share : Bool) : Option (Function × Seq) := do
  let .par args :: arrow :: ys := xs | none
  guard (same (sym "->") arrow)
  let params ← typed m args
  guard (params.all fun p => (m.consts.lookup p.1).isNone)
  let (out,tail) ← typeOf m 8 ys
  let readCap := fun (ts : Seq) => do
    if let k :: args := ts then
      if same (kw "budget") k then
        let (n,u::rest) ← Static.count m args | none
        guard (same (kw "ops") u)
        return (some n,rest)
    return (none,ts)
  let (cap,afterCap) ← readCap tail
  let readHistory := fun (ts : Seq) => do
    if let k :: args := ts then
      if same (kw "history") k then
        let (n,rest) ← Static.count m args
        guard (n ≤ 16)
        return (some n,rest)
    return (none,ts)
  let (history,ts) ← readHistory afterCap
  let (pre,rs) ← conditions m (kw "requires") [] ts
  let (post,.body items::rest) ← conditions m (kw "ensures") [] rs | none
  let (cells,afterCells) ← stateRows m (items.length+1) [] items
  let (invariants,actions) ← conditions m (kw "invariant") [] afterCells
  guard (invariants.isEmpty || !cells.isEmpty)
  guard (!share || cells.isEmpty)
  return (⟨id,params,out,cap,history,pre,post,cells,invariants,← body m 17 actions,m,none,share⟩,rest)

namespace Family

def member (m : Table) (id k : Nat) (items : Seq) (share : Bool) (n : Nat) : Option (Function × Seq) := do
  let localTable := {m with consts := (k,.one (lit n))::m.consts}
  let (f,tail) ← function localTable (memberKey id n) items share
  return ({f with dimension := some (k,n)},tail)

/-- Parse the signature, contracts, initializers and code at every
    declared size. Preserve declaration order in the resulting module,
    whose lookup list has the most recent function at the front. -/
def expand (doc : Module) (id : Nat) (spec items : Seq) (share : Bool) : Option (Module × Seq) := do
  let param::sep::bounds := spec | none
  let k ← name param
  guard (!doc.names.contains k && same (kw "in") sep)
  let (a,b) ← cut (sym "..=") [] bounds
  let m := doc.table
  let lo ← Static.natural m a
  let hi ← Static.natural m b
  guard (1 ≤ lo && lo ≤ hi && hi ≤ 128 && hi - lo < 32)
  let ns := sizes lo hi
  guard (ns.length + doc.functions.length ≤ 128)
  let rows ← ns.mapM (member m id k items share)
  let (_,tail) :: _ := rows | none
  guard (rows.all fun p => p.2.length == tail.length)
  let table := {m with families := (id,lo,hi) :: m.families}
  return ({doc with table, functions := (rows.map Prod.fst).reverse ++ doc.functions},tail)

end Family

def duration (m : Table) (xs : Seq) : Option (Nat × Seq) := do
  let (n,unit::tail) ← Static.count m xs | none
  let scale := if same (kw "us") unit then 1 else if same (kw "ms") unit then 1000
    else if same (kw "s") unit then 1000000 else 0
  guard (n > 0 && scale > 0 && n * scale ≤ 4294967295)
  return (n * scale,tail)

def activation (m : Table) (id : Nat) (xs : Seq) : Option (Header × Data) := do
  let x :: tail := xs | none
  let policy : Activation :=
    if same (kw "every") x then .periodic else if same (kw "sporadic") x then .sporadic else .call
  let (gap,k::ys) ← if policy == .call then some (0,xs) else duration m tail | none
  guard (same (kw "deadline") k)
  let (deadline,t::rs) ← duration m ys | none
  let sep := if policy == .call then deadline else gap
  guard (deadline ≤ sep)
  let (age,f::zs) ← if same (kw "fresh") t then duration m rs else some (deadline,t::rs) | none
  guard (same (kw "fallback") f)
  let (v,r) ← initial m zs
  let [] ← semicolon r | none
  return (⟨id,sep,deadline,age,none,policy⟩,v)

/-- Only a declaration prefix can make 'shared' a modifier. Reading
    ordinary names still allows a function or parameter named shared. -/
def declarationName (tag k : Tree) (xs : Seq) : Option (Nat × Seq) := do
  if same (kw "module") tag then return (← name k,xs)
  if same (kw "shared") tag then
    guard (same (kw "fn") k)
    let id :: rest := xs | none
    return (← name id,rest)
  return (← name k,xs)

def moduleItem (doc : Module) (tag : Tree) (id : Nat) (xs : Seq) : Option (Module × Seq) := do
  guard (!doc.names.contains id)
  let next := {doc with names := id::doc.names}
  let m := doc.table
  if same (kw "fn") tag || same (kw "shared") tag then
    if let .arr spec :: items := xs then
      return ← Family.expand next id spec items (same (kw "shared") tag)
    guard (doc.functions.length < 128)
    let (f,tail) ← function m id xs (same (kw "shared") tag)
    return ({next with functions := f :: doc.functions},tail)
  if same (kw "type") tag then
    let eq :: ys := xs | none
    guard (same (sym "=") eq)
    let (t,r) ← typeOf m 8 ys
    return ({next with table := {m with types := (id,t)::m.types}},← semicolon r)
  if same (kw "enum") tag then
    let .body labels :: rest := xs | none
    let entries ← (← pieces labels).mapM fun part => do
      let n :: more := part | none
      let k ← name n
      if more.isEmpty then return (k,none)
      let [.par ty] := more | none
      let (v,[]) ← typeOf m 8 ty | none
      return (k,some v)
    let names := entries.map Prod.fst
    guard (0 < names.length && names.length ≤ 32)
    guard names.Nodup
    let tag := Data.one ⟨⟨false,0,Int.ofNat (names.length - 1)⟩,.blank,id⟩
    let fields := entries.zipIdx.filterMap fun ((_,v),i) => v.map fun x => (i+1,x)
    let t ← if fields.isEmpty then some tag else bounded (.record 1 ((0,tag)::fields))
    let table := {m with types := (id,t)::m.types, enums := (id,names)::m.enums}
    return ({next with table},rest)
  if same (kw "struct") tag then
    let .body fs :: ys := xs | none
    let t ← bounded (.record id (← typed m fs))
    return ({next with table := {m with types := (id,t)::m.types}},ys)
  guard (same (kw "const") tag)
  let (limit,ts) ← annotation m xs
  let (v,rest) ← initializer m ts
  if let some ty := limit then guard (conforms ty v)
  return ({next with table := {m with consts := (id,v)::m.consts}},rest)

namespace Interfaces

/-- A client may only import an explicit export of a previously closed
    module. The local spelling cannot capture a previous binding. -/
def imported (doc : Module) (owner : Nat) (xs : Seq) : Option (Nat × Nat × Seq) := do
  let dot :: k :: tail := xs | none
  guard (same (sym ".") dot)
  let id ← name k
  let target := qualify owner id
  let members ← doc.interfaces.lookup owner
  guard (members.contains target)
  let (alias,rest) ← match tail with
    | tag :: a :: more => if same (kw "as") tag then do pure (← name a,more) else pure (id,tail)
    | _ => pure (id,tail)
  guard (!doc.names.contains alias)
  return (alias,target,← semicolon rest)

def bindCall (doc : Module) (alias target : Nat) : Module :=
  {doc with
    names := alias::doc.names
    table := {doc.table with bindings := (alias,target)::doc.table.bindings}}

def addImport (doc : Module) (owner : Nat) (xs : Seq) : Option (Module × Seq) := do
  let (alias,target,tail) ← imported doc owner xs
  return (bindCall doc alias target,tail)

/-- Inside a library the short name becomes available only *after*
    the complete declaration. A user cannot define recursive calls. -/
def define (doc : Module) (owner : Nat) (xs : Seq) : Option (Module × Nat × Seq) := do
  let tag :: k :: items := xs | none
  guard (same (kw "fn") tag || same (kw "shared") tag)
  let (localId,items) ← declarationName tag k items
  guard (!doc.names.contains localId)
  let full := qualify owner localId
  let named := {doc with names := localId::doc.names}
  let (next,tail) ← moduleItem named tag full items
  return ({next with table := {next.table with
    bindings := (localId,full)::next.table.bindings}},full,tail)

def body (owner : Nat) : Nat → Module → List Nat → Seq → Option (Module × List Nat)
  | _, doc, exposed, [] => if exposed.isEmpty then none else some (doc,exposed)
  | 0, _, _, _ => none
  | n+1, doc, exposed, t :: xs => do
    if same (kw "import") t then
      let k :: tail := xs | none
      let (next,rest) ← addImport doc (← name k) tail
      body owner n next exposed rest
    else
      let visible := same (kw "export") t
      let (next,id,rest) ← define doc owner (if visible then xs else t::xs)
      body owner n next (if visible then id::exposed else exposed) rest

def library (doc : Module) (owner : Nat) (xs : Seq) : Option (Module × Seq) := do
  let .body items :: tail := xs | none
  guard (doc.interfaces.length < 16 && (doc.interfaces.lookup owner).isNone)
  guard (doc.table.bindings.isEmpty && doc.closedCount == doc.functions.length)
  let (next,exposed) ← body owner 128 doc [] items
  -- No local binding crosses the closing brace. Retain the canonical
  -- functions and family bounds, and publish the export list alone.
  return ({next with
    names := doc.names
    table := {next.table with bindings := []}
    closedCount := next.functions.length
    interfaces := (owner,exposed)::doc.interfaces},tail)

def item (doc : Module) (tag : Tree) (id : Nat) (xs : Seq) : Option (Module × Seq) :=
  if same (kw "module") tag then library doc id xs
  else if same (kw "import") tag then addImport doc id xs
  else moduleItem doc tag id xs

/-- Explicit qualification is for an external call or test. Source
    expressions inside a function always require a local import. -/
def external (doc : Module) (xs : Seq) : Option (Term × Seq) := do
  if let owner :: dot :: k :: tail := xs then
    if same (sym ".") dot then
      let m ← name owner
      let id := qualify m (← name k)
      guard ((← doc.interfaces.lookup m).contains id)
      return ← expr doc.table (.tok (.word id) :: tail)
  expr doc.table xs

end Interfaces

def declarations : Nat → Module → Seq → Option (Module × Option (Header × Data))
  | _, doc, [] => if doc.functions.isEmpty then none else some (doc,none)
  | 0, _, _ => none
  | n+1, doc, t :: k :: xs => do
    let (id,xs) ← declarationName t k xs
    if same (kw "entry") t then
      let id := doc.table.callee id
      let (target,rest) ← match xs with
        | .arr n :: rest => do pure (← Family.target doc.table id n,rest)
        | _ => do
          guard (doc.table.families.lookup id).isNone
          pure (id,xs)
      let (header,fallback) ← activation doc.table target rest
      return (doc,some (header,fallback))
    let (next,tail) ← Interfaces.item doc t id xs
    declarations n next tail
  | _, _, _ => none

def document (raw : List Nat) := Scan.read raw >>= declarations 128 {}
def parse (raw : List Nat) : Option (Module × Header × Data) := do
  let (m,some e) ← document raw | none
  return (m,e)

end ClockwingFront.Functions
