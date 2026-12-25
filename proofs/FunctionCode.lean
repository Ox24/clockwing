/- Reference semantics for a function body. Each branch has its own
   immutable environment. Both sides are charged. Only a selected path
   can require an assertion or contribute a result or a state update. -/
import FunctionRanges
import FunctionFlow
set_option autoImplicit false
namespace ClockwingFront.Functions
open ClockwingIR

abbrev Invoke := Nat → List Data → Atom → Emit Data

def safeIndex (xs : Data) (i : Atom) : Emit Data := do
  let .array items := xs | failure
  let low ← binaryOp .max i (lit 0)
  let safe ← binaryOp .min low (lit (items.length-1))
  let ok ← binaryOp .eq i safe
  let value ← indexed xs safe
  let payload ← choose ok value (← need (defaultData 8 value))
  need (optionValue (.one ok) payload)

def divisionTag (x y : Atom) : Emit (Atom × Atom) := do
  let nz ← binaryOp .ne y (lit 0)
  let edge ← binaryOp .eq x (lit (-2147483648))
  let opposite ← binaryOp .eq y (lit (-1))
  let overflow ← binaryOp .and edge opposite
  let ok ← binaryOp .and nz (← invert overflow)
  return (ok,opposite)

def operands (x y : Atom) : Emit (Atom × Atom × Atom) := do
  let pos ← binaryOp .max y (lit 1)
  let neg ← binaryOp .min y (lit (-2))
  let up ← binaryOp .div x pos
  let down ← binaryOp .div x neg
  let bounded ← binaryOp .max x (lit (-2147483647))
  let flip ← binaryOp .sub (lit 0) bounded
  return (up,down,flip)

def safeDivision (x y : Atom) : Emit Data := do
  let (ok,opposite) ← divisionTag x y
  let (up,down,flip) ← operands x y
  let minus ← binaryOp .lt y (lit 0)
  let both ← choose minus (.one down) (.one up)
  let quotient ← choose opposite (.one flip) both
  let payload ← choose ok quotient (.one (lit 0))
  need (optionValue (.one ok) payload)

def callBuiltin (call : Invoke) (n : Nat) (args : List Data) (g : Atom) : Emit Data := do
  if n == key "some" then
    let [x] := args | failure
    return ← need (optionValue (.one truth) x)
  if n == key "get" then
    let [v,.one i] := args | failure
    return ← safeIndex v i
  if n == key "checked_div" then
    let [.one x,.one y] := args | failure
    return ← safeDivision x y
  if n == key "min" || n == key "max" then
    let [x,y] := args | failure
    let k := if n == key "min" then Binary.min else Binary.max
    return .one (← binaryOp k (← scalar x) (← scalar y))
  if n == key "len" then
    let [.array xs] := args | failure
    return .one (lit xs.length)
  if n == key "abs" then
    let [.one x] := args | failure
    let neg ← binaryOp .sub (lit 0) x
    let top ← binaryOp .max x neg
    return .one (← binaryOp .max (lit 0) top)
  if n == key "clamp" then
    let [.one x,.one l,.one h] := args | failure
    guard (l.ty.hi ≤ h.ty.lo)
    let low ← binaryOp .max x l
    return .one (← binaryOp .min low h)
  call n args g

def bindPattern (env : Scope) (subject : Data) (label : Atom) (binder : Option Nat) : Emit Scope := do
  let some k := binder | return env
  insert env k (← need (payload subject label)) false none

def branchResult (g : Atom) (subject : Data) (env : Scope) (run : Scope → Atom → Term → Emit Data)
    (arms : List (Atom × Option Nat × Term)) : Emit Data := do
  let key ← need (discriminant subject)
  let values ← arms.mapM fun (label,binder,x) => do
    let test ← binaryOp .eq key label
    let active ← if g == truth then pure test else binaryOp .and g test
    return (test,← run (← bindPattern env subject label binder) active x)
  let (_,last)::rest := values.reverse | failure
  rest.foldlM (fun acc (test,x) => choose test x acc) last

def conjunction (a b : Atom) : Emit Atom := do
  if a == truth then return b
  if b == truth then return a
  binaryOp .and a b

namespace Iteration

/-- Literal positions are represented independently of the instructions
    used to test their two endpoints. -/
def indices (start : Int) : Nat → List Int
  | 0 => []
  | n+1 => start :: indices (start+1) n

structure Position where
  index : Int
  lowKnown : Bool
  highKnown : Bool

def position (l h : Ty) (i : Int) : Position :=
  ⟨i,decide (l.hi ≤ i),decide (i < h.lo)⟩

def plan (l h : Ty) : List Position :=
  (indices l.lo (h.hi-l.lo).toNat).map (position l h)

end Iteration

/-- Evaluate each endpoint once. Enumerate the largest possible interval,
    retaining literal indices. The two boundary tests select exactly the
    half-open range of this invocation, possibly no items. -/
def steps (run : Term → Emit Data) (a : Term) (b : Option Term) :
    Emit (List (Data × Atom)) := do
  let data ← run a
  if let some y := b then
    let l ← scalar data
    let h ← scalar (← run y)
    guard (!l.ty.bit && !h.ty.bit && l.tag == 0 && h.tag == 0)
    let span := h.ty.hi - l.ty.lo
    guard (0 < span && span ≤ 128)
    return ← (Iteration.plan l.ty h.ty).mapM fun p => do
      let low ← if p.lowKnown then pure truth else binaryOp .le l (lit p.index)
      let high ← if p.highKnown then pure truth else binaryOp .lt (lit p.index) h
      return (.one (lit p.index),← conjunction low high)
  let .array xs := data | failure
  return xs.map fun x => (x,truth)

/-- A map has a fixed result shape. Every element has the same
    enclosing path condition, including calls inside the element term. -/
def mapItem (env : Scope) (id : Nat) (run : Scope → Emit Data)
    (item : Data × Atom) : Emit Data := do
  guard (item.2 == truth)
  spend
  let scope ← insert env id item.1 false none
  run scope

def mapSteps (env : Scope) (id : Nat) (items : List (Data × Atom))
    (run : Scope → Emit Data) : Emit Data := do
  let xs ← items.mapM (mapItem env id run)
  need (array xs)

/-- Strict ordered fold. The declared type constrains every candidate
    update, even for an item guarded out at run time. The guard controls
    call obligations. Only the position mask selects the carried value. -/
def accumulateSteps (env : Scope) (g : Atom) (id acc : Nat) (ty seed : Data)
    (items : List (Data × Atom)) (run : Scope → Atom → Emit Data) : Emit Data := do
  guard (conforms ty seed)
  items.foldlM (fun carried (item,selected) => do
    spend
    let scope ← insert env id item false none
    let body ← insert scope acc carried false none
    let update ← run body (← conjunction g selected)
    guard (conforms ty update)
    choose selected update carried) seed

def foldSteps (env : Scope) (g : Atom) (op : Binary) (id : Nat)
    (items : List (Data × Atom)) (run : Scope → Atom → Emit Data) : Emit Data := do
  let result ← items.foldlM (fun (acc : Option Atom) (item,selected) => do
    spend
    let scope ← insert env id item false none
    let active ← conjunction g selected
    let x ← scalar (← run scope active)
    if op == .add then guard (!x.ty.bit && x.tag == 0) else bool x
    let neutral := lit (if op == .and then 1 else 0) (op != .add)
    let term ← select selected x neutral
    match acc with
    | none => return some term
    | some y => return some (← binaryOp op y term)) none
  return .one (← need result)

def eval (m : Table) (call : Invoke) (env : Scope) : Nat → Atom → Term → Emit Data
  | 0, _, _ => failure
  | n+1, g, t => do
    spend
    let run := eval m call env n g
    match t with
    | .val x => return .one x
    | .missing v => return v
    | .inject ty tag x => need (inject ty tag (some (← run x)))
    | .accumulate id a b acc ty seed body =>
      let items ← steps run a b
      let initial ← run seed
      accumulateSteps env g id acc ty initial items (fun scope active => eval m call scope n active body)
    | .transform id a b body =>
      let items ← steps run a b
      mapSteps env id items (fun scope => eval m call scope n g body)
    | .fold op id a b body =>
      let items ← steps run a b
      foldSteps env g op id items (fun scope active => eval m call scope n active body)
    | .unpack x id a b =>
      let .record 0 [(0,.one tag),(1,payload)] ← run x | failure
      let (on,off) ← paths g tag
      let scope ← insert env id payload false none
      let yes ← eval m call scope n on a
      let no ← eval m call env n off b
      choose tag yes no
    | .read id => need (lookup env id <|> m.consts.lookup id)
    | .remainder x y =>
      let a ← scalar (← run x)
      let b ← scalar (← run y)
      return .one (← remainder a b)
    | .op k x y =>
      if k == .eq || k == .ne then
        let lhs ← run x
        let rhs ← run y
        return .one (← compareValues k lhs rhs)
      let a ← scalar (← run x)
      let b ← if k == .and || k == .or then do
          bool a
          let yes := k == .and
          let path ← if hasCall 64 y then do
              let trigger ← if yes then pure a else invert a
              if g == truth then pure trigger else binaryOp .and g trigger
            else pure g
          let rhs ← refinePath m env x yes
          scalar (← eval m call rhs n path y)
        else scalar (← run y)
      return .one (← binaryOp k a b)
    | .invert x => return .one (← invert (← scalar (← run x)))
    | .neg x => return .one (← binaryOp .sub (lit 0) (← scalar (← run x)))
    | .cases x arms =>
      let subject ← run x
      branchResult g subject env (fun scope => eval m call scope n) arms
    | .pick c x y =>
      let test ← scalar (← run c)
      let (yes,no) ← paths g test
      let left ← eval m call (← refinePath m env c true) n yes x
      let right ← eval m call (← refinePath m env c false) n no y
      choose test left right
    | .member x k => need (field (← run x) k)
    | .index x i =>
      let data ← run x
      indexed data (← scalar (← run i))
    | .invoke id args =>
      if id == key "result" then
        let [.read k] := args | failure
        return ← need (lookup env (produced k))
      if id == key "after" then
        let [.read k] := args | failure
        return ← need (lookup env (staged k))
      let values ← args.mapM run
      guard ((← need (values.mapM atoms)).flatten.length ≤ 128)
      callBuiltin call id values g
    | .many x k => need (copies (← run x) k)
    | .vec xs => need (array (← xs.mapM run))
    | .record ty fs =>
      let vals ← fs.mapM fun (k,x) => do return (k,← run x)
      need (record ty vals)

abbrev Evaluation := Scope → Atom → Term → Emit Data
abbrev Result := Scope × Option Data
abbrev RunBody := Scope → Atom → Bool → Commands → Emit Result

def assign (m : Table) (run : Term → Emit Data) (env : Scope)
    (id : Nat) (path : List Part) (op : Option Update) (x : Term) : Emit Scope := do
  let positions ← path.mapM fun k => do
    match k with
    | .index i => return Position.index (← scalar (← run i))
    | .field n => return Position.field n
  let v ← run x
  guard ((lookup env id).isSome)
  env.mapM fun b => do
    if b.id != id then return b
    guard b.writable
    let current ← updated m op v positions b.value
    if let some ty := b.ty then guard (conforms ty current)
    return {b with value := current}

/-- A returning arm consumes the remainder of the block on the other
    path only. Locals end at block exit. Nones mean normal fall-through. -/
def branches (m : Table) (go : RunBody) (env : Scope) (g : Atom) (allow : Bool)
    (test : Term) (c : Atom) (a b tail : Commands) : Emit Result := do
  let (on,off) ← paths g c
  let yes ← refinePath m env test true
  let no ← refinePath m env test false
  let left ← go yes on allow a
  let right ← go no off allow b
  let (x,y) ← match left.2,right.2 with
    | some _, none => do pure (left, ← go right.1 off allow tail)
    | none, some _ => do pure (← go left.1 on allow tail,right)
    | some _, some _ => do guard tail.isEmpty; pure (left,right)
    | none, none => pure (left,right)
  let common ← join c env x.1 y.1
  match x.2,y.2 with
  | none,none => return (common,none)
  | some l,some r => return (common,some (← choose c l r))
  | _,_ => failure

/-- All cases start from one environment. Exactly one equality holds
    for a well-typed subject and a complete set of distinct labels. The
    merge is ordered, starts at the first arm, and only writes mutable
    slots. No code from the continuation enters a pattern scope. -/
def dispatch (go : RunBody) (g : Atom) (subject : Data) (env : Scope)
    (arms : List (Atom × Option Nat × Commands)) : Emit Scope := do
  let key ← need (discriminant subject)
  let selected ← arms.foldlM (fun (prev : Option Scope) (label,binder,body) => do
    let test ← binaryOp .eq key label
    let active ← if g == truth then pure test else binaryOp .and g test
    let scope ← bindPattern env subject label binder
    let (result,none) ← go scope active false body | failure
    let branch := result.take env.length
    let some prior := prev | return some branch
    return some (← join test env branch prior)) none
  let some chosen := selected | failure
  guard (chosen.length == env.length)
  return (env.zip chosen).map fun (base,v) =>
    if base.writable then {base with value := v.value} else base

abbrev Step := Nat → Nat → List Data → Option Atom → Emit Data

def execute (m : Table) (ev : Evaluation) (step : Option Step) (go : RunBody) (g : Atom)
    (allow : Bool) (env : Scope) (cmd : Command) (tail : Commands) : Emit Result := do
  spend
  let run := ev env g
  match cmd with
  | .step name ty id xs restart =>
    let some activate := step | failure
    guard (g == truth)
    let args ← xs.mapM run
    guard ((← need (args.mapM atoms)).flatten.length ≤ 128)
    let active ← restart.mapM fun x => do
      let c ← scalar (← run x)
      bool c
      return c
    let v ← activate name id args active
    return (← insert env name v false ty (some v),none)
  | .bind k w ty x => return (← insert env k (← run x) w ty,none)
  | .assign id path op x => return (← assign m run env id path op x,none)
  | .test x =>
    obligation .check g (← scalar (← run x))
    return (← refinePath m env x true,none)
  | .loop k a b code =>
    let items ← steps run a b
    let vars ← items.foldlM (fun acc (item,selected) => do
      spend
      let frame ← insert acc k item false none
      let active ← conjunction g selected
      let (next,none) ← go frame active false code | failure
      let changed := next.take acc.length
      if selected == truth then return changed
      join selected acc changed acc) env
    return (vars,none)
  | .bounded test limit code =>
    let vars ← (List.range limit).foldlM (fun acc _ => do
      spend
      let c ← scalar (← ev acc g test)
      bool c
      let on ← if g == truth then pure c else binaryOp .and g c
      let (next, none) ← go (← refinePath m acc test true) on false code | failure
      join c acc next acc) env
    let more ← scalar (← ev vars g test)
    obligation .check g (← invert more)
    return (← refinePath m vars test false,none)
  | .jump _ => failure
  | .exit x =>
    guard allow
    return (env,some (← run x))
  | .optional key k a b =>
    let .record 0 [(0,.one tag),(1,payload)] ← run key | failure
    let (on,off) ← paths g tag
    let someScope ← insert env k payload false none
    let (left,none) ← go someScope on false a | failure
    let (right,none) ← go env off false b | failure
    return (← join tag env (left.take env.length) right,none)
  | .dispatch key arms => return (← dispatch go g (← run key) env arms,none)
  | .branch test a b => branches m go env g allow test (← scalar (← run test)) a b tail

def sequence (m : Table) (ev : Evaluation) (step : Option Step) (go : RunBody) (g : Atom)
    (allow : Bool) (env : Scope) : Commands → Emit Result
  | [] => pure (env,none)
  | cmd::tail => do
    let (next,result) ← execute m ev step go g allow env cmd tail
    if result.isSome then return (next,result)
    sequence m ev step go g allow next tail

def block (m : Table) (ev : Evaluation) (step : Option Step) : Nat → RunBody
  | 0 => fun _ _ _ _ => failure
  | n+1 => fun env g allow code => do
    let (vars,v) ← sequence m ev step (block m ev none n) g allow env code
    return (if step.isSome then vars else vars.take env.length,v)

end ClockwingFront.Functions
