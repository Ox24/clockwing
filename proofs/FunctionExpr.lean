/- At each precedence level, fold a list of operator/operand pairs from
   the left. Delimited subexpressions are already balanced. -/
import FunctionData
set_option autoImplicit false
namespace ClockwingFront.Functions
open ClockwingIR

inductive Term where
  | val (a : Atom)
  | read (name : Nat)
  | op (k : Binary) (a b : Term)
  | remainder (a b : Term)
  | invert (a : Term)
  | neg (a : Term)
  | pick (c a b : Term)
  | member (a : Term) (k : Nat)
  | index (a i : Term)
  | invoke (n : Nat) (args : List Term)
  | fold (op : Binary) (k : Nat) (start : Term) (stop : Option Term) (body : Term)
  | accumulate (k : Nat) (start : Term) (stop : Option Term)
      (acc : Nat) (ty : Data) (seed body : Term)
  | transform (k : Nat) (start : Term) (stop : Option Term) (body : Term)
  | cases (x : Term) (arms : List (Atom × Option Nat × Term))
  | inject (t : Data) (label : Atom) (x : Term)
  | missing (v : Data)
  | unpack (x : Term) (k : Nat) (yes no : Term)
  | many (a : Term) (n : Nat)
  | vec (xs : List Term)
  | record (t : Data) (fields : List (Nat × Term))

abbrev Parser := Seq → Option (Term × Seq)

def closed (parse : Parser) (xs : Seq) : Option Term := do
  let (t,[]) ← parse xs | none
  return t

def members (parse : Parser) : Nat → Term → Parser
  | 0, _, _ => none
  | n+1, x, .arr i :: rest => do members parse n (.index x (← closed parse i)) rest
  | n+1, x, .tok dot :: k :: rest => do
    if dot == sym "." then members parse n (.member x (← name k)) rest
    else return (x,.tok dot::k::rest)
  | _+1, x, rest => some (x,rest)

def pairValue (parse : Parser) (xs : Seq) : Option (Nat × Term) := do
  let k :: tail := xs | none
  let f ← name k
  if tail.isEmpty then return (f,.read f)
  let colon :: ys := tail | none
  guard (same (sym ":") colon)
  return (f,← closed parse ys)

def patternTail (m : Table) (label : Atom) (xs : Seq) : Option (Option Nat × Seq) := do
  let ty ← m.types.lookup label.tag
  if (payload ty label).isSome then
    let .par [k] :: arrow :: rest := xs | none
    guard (same (sym "=>") arrow)
    return (some (← localName m k),rest)
  let arrow :: rest := xs | none
  guard (same (sym "=>") arrow)
  return (none,rest)

/-- Both match forms read exactly one body per distinct declared label.
    The body reader chooses whether each arm is a value or a block. -/
def arms {α : Type} (m : Table) (readArm : Option Nat → Seq → Option α) (items : Seq) :
    Option (List (Atom × α)) := do
  let pairs ← (← pieces items).mapM fun xs => do
    let t :: dot :: k :: rest := xs | none
    guard (same (sym ".") dot)
    let label ← variant m (← name t) k
    let spec ← patternTail m label rest
    return (label,← readArm spec.1 spec.2)
  let (first,_) :: _ := pairs | none
  let labels ← m.enums.lookup first.tag
  guard (pairs.length == labels.length && pairs.all (fun p => p.1.tag == first.tag))
  guard (pairs.map (fun p => p.1.ref)).Nodup
  return pairs

def optionArms {α : Type} (m : Table) (readArm : Seq → Option α) (items : Seq) : Option (Nat × α × α) := do
  let [a,b] ← pieces items | none
  let (yes,no) := if (a.head?.map (same (kw "some"))).getD false then (a,b) else (b,a)
  let k :: .par [n] :: forward :: body := yes | none
  let t :: arrow :: other := no | none
  guard (same (kw "some") k && same (kw "none") t &&
    same (sym "=>") forward && same (sym "=>") arrow)
  return (← localName m n,← readArm body,← readArm other)

def primary (m : Table) (parse unary : Parser) : Parser := fun input => do
  let first :: xs := input | none
  match first with
  | .par body => return (← closed parse body,xs)
  | .arr items =>
    if let some (x,tail) := cut (sym ";") [] items then
      return (.many (← closed parse x) (← Static.natural m tail), xs)
    guard (!items.isEmpty)
    return (.vec (← (← pieces items).mapM (closed parse)),xs)
  | .body _ => none
  | .tok (.num n) =>
    guard (n ≤ 2147483647)
    return (.val (lit n),xs)
  | .tok (.word n) =>
    if n == key "true" || n == key "false" then
      return (.val (lit (if n == key "true" then 1 else 0) true),xs)
    if n == key "fold" then
      if let k :: i :: ys := xs then
        if same (kw "in") i then
          let id ← localName m k
          let (a,tok::ts) ← parse ys | none
          let (b,w::z::col::us) ← (do
            if same (sym "..") tok then
              let (stop,tail) ← parse ts
              return (some stop,tail)
            return (none,tok::ts)) | none
          guard (same (kw "with") w && same (sym ":") col)
          let acc ← localName m z
          let (ty,eq::vs) ← typeOf m 8 us | none
          guard (same (sym "=") eq)
          let (seed,.body body::rest) ← parse vs | none
          return (.accumulate id a b acc ty seed (← closed parse body),rest)
    if n == key "all" || n == key "any" || n == key "sum" || n == key "map" then
      if let k :: i :: ys := xs then
        if same (kw "in") i then
          let op := if n == key "sum" then Binary.add else if n == key "all" then Binary.and else Binary.or
          let id ← localName m k
          let (a,tok::ts) ← parse ys | none
          let make := if n == key "map" then Term.transform id a else Term.fold op id a
          if let .body body := tok then return (make none (← closed parse body),ts)
          guard (same (sym "..") tok)
          let (b,.body body::rest) ← parse ts | none
          return (make (some b) (← closed parse body),rest)
    if n == key "match" then
      let (x,.body items::tail) ← parse xs | none
      if let k :: _ := items then
        if same (kw "some") k || same (kw "none") k then
          let (id,yes,no) ← optionArms m (closed parse) items
          return (.unpack x id yes no,tail)
      return (.cases x (← arms m (fun b ts => do return (b,← closed parse ts)) items),tail)
    if n == key "none" then
      let .par ty :: rest := xs | none
      let (t,[]) ← typeOf m 8 ty | none
      let v ← optionValue (.one (lit 0 true)) (← defaultData 8 t)
      return (.missing v,rest)
    if n == key "if" then
      let (c, .body a :: e :: .body b :: rest) ← parse xs | none
      guard (same (kw "else") e)
      return (.pick c (← closed parse a) (← closed parse b),rest)
    guard ((name first).isSome || (["min","max","clamp","len","abs","result","after","some","get","checked_div"].map key).contains n)
    if let dot::k::rest := xs then
      if same (sym ".") dot then
        if let some t := m.types.lookup n then
          if (discriminant t).isSome then
            let a ← variant m n k
            if (payload t a).isSome then
              let .par arg :: more := rest | none
              return (.inject t a (← closed parse arg),more)
            if let .one _ := t then return (.val a,rest)
            return (.missing (← inject t a none),rest)
    if let .arr size :: .par args :: tail := xs then
      let id ← Family.target m (m.callee n) size
      return (.invoke id (← (← pieces args).mapM (closed parse)),tail)
    if let .par args :: tail := xs then
      let target := m.callee n
      guard (m.families.lookup target).isNone
      return (.invoke target (← (← pieces args).mapM (closed parse)),tail)
    if let .body fs :: tail := xs then
      if let some t := m.types.lookup n then
        if let .record tag _ := t then
          if tag > 1 then return (.record t (← (← pieces fs).mapM (pairValue parse)),tail)
    return (.read n,xs)
  | .tok x =>
    guard (x == sym "!" || x == sym "-")
    if x == sym "-" then
      if let .tok (.num n) :: rest := xs then
        guard (n ≤ 2147483648)
        return (.val (lit (-(Int.ofNat n))),rest)
    let (a,tail) ← unary xs
    return (if x == sym "!" then .invert a else .neg a,tail)

def binary (sub : Parser) (level : Nat) : Nat → Term → Parser
  | 0, _, _ => none
  | n+1, x, .tok op :: xs => do
    if op == sym "%" && level == 6 then
      let (y,rest) ← sub xs
      return ← binary sub level n (.remainder x y) rest
    if let some (prec,k) := Grammar.infixOp op then
      if prec == level then
        let (y,rest) ← sub xs
        return ← binary sub level n (.op k x y) rest
    return (x,.tok op :: xs)
  | _+1, x, xs => some (x,xs)

def layers (sub : Parser) : Nat → Parser
  | 0 => sub
  | n+1 => fun xs => do
    let tighter := layers sub n
    let (x,rest) ← tighter xs
    binary tighter (6-n) 33 x rest

def terms (m : Table) : Nat → Bool → Parser
  | 0 => fun _ _ => none
  | n+1 => fun simple =>
    let full := terms m n false
    let sub := fun xs => do
      let (a,rest) ← primary m full (terms m n true) xs
      members full 33 a rest
    if simple then sub else layers sub 6

def expr (m : Table) : Parser := terms m 33 false

/-- Reuse the same arithmetic for scalar subexpressions of aggregate
    initializers. The ordinary parser has already resolved precedence. -/
def constant (m : Table) : Nat → Term → Option Static.Expr
  | 0, _ => none
  | _+1, .val a => do return .numeral (← integral (.one a))
  | _+1, .read k => do return .numeral (← integral (← m.consts.lookup k))
  | _+1, .invoke n [.read k] => do
    guard (n == key "len")
    Static.lengthOf m k
  | d+1, .neg x => do return .binary .sub (.numeral 0) (← constant m d x)
  | d+1, .op f a b => do
    let op ← match f with
      | .add => some Static.Op.add
      | .sub => some .sub
      | .mul => some .mul
      | .div => some .div
      | _ => none
    return .binary op (← constant m d a) (← constant m d b)
  | d+1, .remainder a b => do return .binary .rem (← constant m d a) (← constant m d b)
  | _, _ => none

def folded (m : Table) (x : Term) : Option Data := do
  return .one (lit (← Static.evaluate (← constant m 32 x)))

def literal (m : Table) : Nat → Term → Option Data
  | 0, _ => none
  | _+1, .val x => some (.one x)
  | _+1, .missing v => some v
  | n+1, .inject ty tag x => do inject ty tag (some (← literal m n x))
  | n+1, .invoke k [x] => do
    if k == key "some" then optionValue (.one truth) (← literal m n x)
    else folded m (.invoke k [x])
  | _+1, .read k => m.consts.lookup k
  | n+1, .vec xs => do array (← xs.mapM (literal m n))
  | n+1, .many x k => do copies (← literal m n x) k
  | n+1, .record t fs => do
    record t (← fs.mapM fun (k,x) => do return (k,← literal m n x))
  | _, x => folded m x

def initial (m : Table) (xs : Seq) : Option (Data × Seq) := do
  let (e,tail) ← expr m xs
  return (← literal m 8 e,tail)

end ClockwingFront.Functions
