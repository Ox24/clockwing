/- A source transfer in a bounded loop consumes no runtime control stack.
   The continuation after a transfer is predicated, and every syntactic
   iteration still contributes to the expanded program. -/
import FunctionSyntax
set_option autoImplicit false
namespace ClockwingFront.Functions.Flow

-- Source identifiers start with a letter. Small nonzero internal keys
-- are disjoint from both source keys and all postcondition keys.
def control : Nat := 1
def value : Nat := 2

def number (v : Int) := Term.val (lit v)
def mode (v : Int) := Term.op .eq (.read control) (number v)
def signal (v : Int) := Command.assign control [] none (number v)
def whenMode (v : Int) (xs : Commands) := Command.branch (mode v) xs []
def consume (v : Int) := whenMode v [signal 0]

structure Effect where
  leave : Bool := false
  stop : Bool := false
  advance : Nat := 0
  closed : Bool := false

def Effect.anyTransfer (e : Effect) := e.leave || e.stop || e.advance != 0
def Effect.combine (a b : Effect) (closed : Bool) : Effect :=
  ⟨a.leave || b.leave,a.stop || b.stop,a.advance + b.advance,closed⟩

def needed : Nat → Bool → Commands → Bool
  | 0,_,_ => true
  | n+1,inside,code => code.any fun stmt =>
    match stmt with
    | .jump _ => true
    | .exit _ => inside
    | .branch _ a b => needed n inside a || needed n inside b
    | .dispatch _ arms => arms.any fun p => needed n true p.2.2
    | .optional _ _ a b => needed n true a || needed n true b
    | .loop _ _ _ a | .bounded _ _ a => needed n true a
    | _ => false

-- A final continue already reaches the iteration boundary. No further
-- statement observes it. Count the removed assignments to determine
-- whether any other advance still needs to be consumed.
def tail : Nat → Commands → Commands × Nat
  | 0,body => (body,0)
  | fuel+1,body =>
    match body.reverse with
    | .assign k [] none (.val v) :: rest =>
      if k == control && v == lit 1 then (rest.reverse,1) else (body,0)
    | .branch c a b :: rest =>
      let (x,i) := tail fuel a
      let (y,j) := tail fuel b
      ((.branch c x y :: rest).reverse,i+j)
    | .optional c k a b :: rest =>
      let (x,i) := tail fuel a
      let (y,j) := tail fuel b
      ((.optional c k x y :: rest).reverse,i+j)
    | .dispatch c arms :: rest =>
      let trimmed := arms.map fun (label,binder,code) =>
        let (x,n) := tail fuel code
        ((label,binder,x),n)
      ((.dispatch c (trimmed.map Prod.fst) :: rest).reverse,(trimmed.map Prod.snd).sum)
    | _ => (body,0)

abbrev Rewrite := Bool → Commands → Option (Commands × Effect)

def translate (go : Rewrite) (inside : Bool) (x : Command) (suffix : Commands) :
    Option (Commands × Effect × Bool) := do
  match x with
  | .exit v => return ([.assign value [] none v,signal 3],{ leave := true, closed := true },false)
  | .jump b =>
    guard inside
    return ([signal (if b then 2 else 1)],{ stop := b, advance := if b then 0 else 1, closed := true },false)
  | .optional x k a b =>
    let (left,l) ← go inside a
    let (right,r) ← go inside b
    return ([.optional x k left right],l.combine r (l.closed && r.closed),false)
  | .dispatch x arms =>
    let normalized ← arms.mapM fun (label,binder,body) => do
      let (code,e) ← go inside body
      return ((label,binder,code),e)
    let e := normalized.foldl (fun (t : Effect) p =>
      t.combine p.2 (t.closed && p.2.closed)) {closed := true}
    return ([.dispatch x (normalized.map Prod.fst)],e,false)
  | .branch c a b =>
    let (left,l) ← go inside a
    let (right,r) ← go inside b
    let effects := l.combine r (l.closed && r.closed)
    -- Preserve the complementary branch's refinement when it is the
    -- sole continuation. The suffix occurs exactly once.
    if l.closed && right.isEmpty && !suffix.isEmpty then
      return ([.branch c left suffix],effects,true)
    if r.closed && left.isEmpty && !suffix.isEmpty then
      return ([.branch c suffix right],effects,true)
    return ([.branch c left right],effects,false)
  | .loop k a b body =>
    let (next,e) ← go true body
    let (next,count) := if e.advance == 0 then (next,0) else tail 64 next
    let protectedBody := if e.stop || e.leave then [whenMode 0 next] else next
    let iteration := if count != e.advance then protectedBody ++ [consume 1] else protectedBody
    let loop := Command.loop k a b iteration
    return (if e.stop then [loop,consume 2] else [loop],{ leave := e.leave },false)
  | .bounded test limit body =>
    let (next,e) ← go true body
    let cond := if e.stop || e.leave then Term.op .and (mode 0) test else test
    let (next,count) := if e.advance == 0 then (next,0) else tail 64 next
    let iteration := if count != e.advance then next ++ [consume 1] else next
    let loop := Command.bounded cond limit iteration
    return (if e.stop then [loop,consume 2] else [loop],{ leave := e.leave },false)
  | _ => return ([x],{},false)

def rewriteBody : Nat → Rewrite
  | 0 => fun _ _ => none
  | n+1 => fun inside body => do
    let unit : Commands × Effect × Nat := ([],{},0)
    let (result,e,_) ← body.reverse.foldlM (fun (suffix,later,depth) statement => do
      let (before,current,used) ← translate (rewriteBody n) inside statement suffix
      guard (!current.closed || suffix.isEmpty)
      let protect := current.anyTransfer && !suffix.isEmpty
      let depth := if protect then depth+1 else depth
      guard (depth ≤ 32)
      let tail := if used then [] else if protect then [whenMode 0 suffix] else suffix
      return (before ++ tail,current.combine later (current.closed || later.closed),depth)) unit
    return (result,e)

def lower (f : Function) : Option Commands := do
  if !needed 34 false f.code then return f.code
  let (body,e) ← rewriteBody 34 false f.code
  guard (e.closed && e.leave)
  let seed ← defaultData 8 f.out
  return [.bind control true none (number 0),.bind value true (some f.out) (.missing seed)]
    ++ body ++ [.test (mode 3),.exit (.read value)]

end ClockwingFront.Functions.Flow
