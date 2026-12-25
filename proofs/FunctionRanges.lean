/- Path-local integer bounds. The projected representation is defined
   even on the inactive branch. Narrowing.lean proves it is unchanged
   wherever the source comparison selects that branch. -/
import FunctionValues
set_option autoImplicit false
namespace ClockwingFront.Functions
open ClockwingIR

def reverseOp : Binary → Binary
  | .lt => .gt | .gt => .lt | .le => .ge | .ge => .le | k => k

def complement : Binary → Binary
  | .lt => .ge | .ge => .lt | .gt => .le | .le => .gt
  | .eq => .ne | .ne => .eq | k => k

def interval (k : Binary) (lo hi v : Int) : Int × Int :=
  match k with
  | .lt => (lo, min hi (v-1))
  | .le => (lo, min hi v)
  | .gt => (max lo (v+1), hi)
  | .ge => (max lo v, hi)
  | .eq => (max lo v, min hi v)
  | .ne => (if lo == v then lo+1 else lo, if hi == v then hi-1 else hi)
  | _ => (lo,hi)

def projected (x : Atom) (l h : Int) : Emit Atom := do
  if l > h || (l == x.ty.lo && h == x.ty.hi) then return x
  if l == h then return lit l
  let a ← if l > x.ty.lo then binaryOp .max x (lit l) else pure x
  if h < x.ty.hi then binaryOp .min a (lit h) else pure a

def namedData (m : Table) (env : Scope) (n : Nat) : Option Data :=
  lookup env n <|> m.consts.lookup n

def known (m : Table) (env : Scope) : Term → Option Int
  | .val x => integral (.one x)
  | .read n => namedData m env n >>= integral
  | .invoke id [.read n] => do
    guard (id == key "len")
    let .array xs ← namedData m env n | none
    return xs.length
  | _ => none

def comparison (m : Table) (env : Scope) (k : Binary) (a b : Term) :
    Option (Nat × Binary × Int) := do
  if let .read id := a then
    if let some v := known m env b then return (id,k,v)
  let .read id := b | none
  return (id,reverseOp k,← known m env a)

def restrict (m : Table) (env : Scope) (k : Binary) (a b : Term)
    (yes : Bool) : Emit Scope := do
  let some (id,op,v) := comparison m env k a b | return env
  env.mapM fun t => do
    if t.id != id then return t
    let .one x := t.value | return t
    if x.ty.bit || x.tag != 0 then return t
    let (lo,hi) := interval (if yes then op else complement op) x.ty.lo x.ty.hi v
    return {t with value := .one (← projected x lo hi)}

def refinePath (m : Table) : Scope → Term → Bool → Emit Scope
  | env, .invert x, yes => refinePath m env x (!yes)
  | env, .op .and x y, true => do refinePath m (← refinePath m env x true) y true
  | env, .op .or x y, false => do refinePath m (← refinePath m env x false) y false
  | env, .op k x y, yes => restrict m env k x y yes
  | env, _, _ => pure env

def hasCall : Nat → Term → Bool
  | 0, _ => true
  | _+1, .invoke _ _ => true
  | n+1, .op _ a b | n+1, .index a b | n+1, .remainder a b => hasCall n a || hasCall n b
  | n+1, .pick c a b | n+1, .unpack c _ a b => hasCall n c || hasCall n a || hasCall n b
  | n+1, .inject _ _ x | n+1, .invert x | n+1, .neg x | n+1, .member x _ | n+1, .many x _ => hasCall n x
  | n+1, .accumulate _ x last _ _ init body =>
    hasCall n x || last.any (hasCall n) || hasCall n init || hasCall n body
  | n+1, .fold _ _ x last body | n+1, .transform _ x last body =>
    hasCall n x || last.any (hasCall n) || hasCall n body
  | n+1, .vec xs => xs.any (hasCall n)
  | n+1, .record _ fields => fields.any fun f => hasCall n f.2
  | n+1, .cases x arms => hasCall n x || arms.any fun arm => hasCall n arm.2.2
  | _+1, .val _ | _+1, .missing _ | _+1, .read _ => false

end ClockwingFront.Functions
