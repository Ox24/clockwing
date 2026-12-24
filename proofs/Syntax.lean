/- Reference grammar over the independently scanned tokens. Split an
   expression at the rightmost weakest top-level operator. This deliberately
   does not use the Rust compiler's precedence-climbing algorithm. -/
import IR
import Lexer

namespace ClockwingFront
open ClockwingIR

structure Ty where
  bit : Bool
  lo : Int
  hi : Int
deriving DecidableEq

def signed (a b : Int) : Option Ty :=
  if -2147483648 ≤ a ∧ a ≤ b ∧ b ≤ 2147483647 then some ⟨false,a,b⟩ else none

def bit : Ty := ⟨true,0,1⟩

def reserved : List Nat :=
  ["true","false","select","min","max","task","state","input","output",
   "let","next","write","assert","requires","ensures","result","int","bool"].map key

def ident : Token → Option Nat
  | .word n => if reserved.contains n then none else some n
  | _ => none

def integer : Line → Option (Int × Line)
  | .num n :: xs => some (n,xs)
  | minus :: .num n :: xs =>
    if minus == sym "-" then some (-(Int.ofNat n),xs) else none
  | _ => none

def annotation (xs : Line) : Option (Ty × Line) := do
  let col :: ty :: rest := xs | none
  guard (col == sym ":")
  if ty == kw "bool" then return (bit,rest)
  let left :: args := rest | none
  guard (ty == kw "int" && left == sym "[")
  let (l,comma :: more) ← integer args | none
  let (h,right :: tail) ← integer more | none
  guard (comma == sym "," && right == sym "]")
  return (← signed l h,tail)

def literal (ty : Ty) (xs : Line) : Option Int := do
  if ty.bit then
    if xs == [kw "true"] then return 1
    if xs == [kw "false"] then return 0
    none
  else
    let (n,[]) ← integer xs | none
    guard (ty.lo ≤ n && n ≤ ty.hi)
    return n

inductive Expr
  | const (ty : Ty) (n : Int)
  | read (name field : Nat)
  | staged (name : Nat)
  | invert (x : Expr)
  | apply (op : Binary) (a b : Expr)
  | mux (c a b : Expr)

namespace Grammar

def infixOp (t : Token) : Option (Nat × Binary) :=
  if t == sym "||" then some (1,.or)
  else if t == sym "&&" then some (2,.and)
  else if t == sym "==" then some (3,.eq)
  else if t == sym "!=" then some (3,.ne)
  else if t == sym "<" then some (4,.lt)
  else if t == sym "<=" then some (4,.le)
  else if t == sym ">" then some (4,.gt)
  else if t == sym ">=" then some (4,.ge)
  else if t == sym "+" then some (5,.add)
  else if t == sym "-" then some (5,.sub)
  else if t == sym "*" then some (6,.mul)
  else if t == sym "/" then some (6,.div)
  else none

abbrev Root := Nat × Nat × Binary

def split (level i : Nat) (operand : Bool) (best : Option Root) :
    Line → Option (Option Root)
  | [] => if level = 0 then some best else none
  | x :: xs =>
    if x == sym "(" then split (level+1) (i+1) true best xs
    else if x == sym ")" then
      if level = 0 then none else split (level-1) (i+1) false best xs
    else if level > 0 then split level (i+1) operand best xs
    else
      match infixOp x with
      | none => split 0 (i+1) (x == sym "!") best xs
      | some (prec,b) =>
        let choose := !operand && (match best with | none => true | some (r,_,_) => prec ≤ r)
        split 0 (i+1) true (if choose then some (prec,i,b) else best) xs

-- The leading '(' has already been removed. The final ')' must
-- consume the line. Empty argument lists are allowed only for 'use'.
def parts (level : Nat) (acc : Line) (args : List Line) : Line → Option (List Line)
  | [] => none
  | x :: xs =>
    if x == sym "(" then parts (level+1) (x::acc) args xs
    else if x == sym ")" then
      if level > 0 then parts (level-1) (x::acc) args xs
      else if !xs.isEmpty then none
      else if acc.isEmpty && args.isEmpty then some []
      else some (acc.reverse::args).reverse
    else if x == sym "," && level == 0 then parts 0 [] (acc.reverse::args) xs
    else parts level (x::acc) args xs

def args : Line → Option (List Line)
  | [] => none
  | left :: xs => if left == sym "(" then parts 0 [] [] xs else none

def term : Nat → Line → Option Expr
  | 0, _ => none
  | fuel+1, xs => do
    match ← split 0 0 true none xs with
    | some (_,i,b) =>
      return .apply b (← term fuel (xs.take i)) (← term fuel (xs.drop (i+1)))
    | none =>
      let x :: rest := xs | none
      if x == sym "!" then return .invert (← term fuel rest)
      if x == sym "(" then
        let [a] ← args xs | none
        return ← term fuel a
      if x == kw "select" then
        let [a,b,c] ← args rest | none
        return .mux (← term fuel a) (← term fuel b) (← term fuel c)
      if x == kw "min" || x == kw "max" then
        let [a,b] ← args rest | none
        let op : Binary := if x == kw "min" then .min else .max
        return .apply op (← term fuel a) (← term fuel b)
      if x == kw "result" then
        let [[a]] ← args rest | none
        return .staged (← ident a)
      if let some (n,[]) := integer xs then
        return .const (← signed n n) n
      if x == kw "true" || x == kw "false" then
        return .const bit (← literal bit xs)
      match rest with
      | [] => return .read (← ident x) 0
      | [dot,field] =>
        guard (dot == sym ".")
        return .read (← ident x) (← ident field)
      | _ => none

def expr := term 320

end Grammar

inductive Statement
  | input (name : Nat) (ty : Ty) (addr : Option Nat)
  | output (name : Nat) (ty : Ty) (port : Option (Nat × Int))
  | state (name : Nat) (ty : Ty) (value : Int)
  | letVal (name : Nat) (e : Expr)
  | assign (write : Bool) (name : Nat) (e : Expr)
  | require (e : Expr)
  | check (e : Expr)
  | ensure (e : Expr)
  | edge (rise : Bool) (name : Nat) (e : Expr)
  | delay (name : Nat) (e : Expr) (duration : Nat) (limit : Option Nat)
  | use (name block : Nat) (args : List (Nat × Expr))

namespace Grammar

def argument (line : Line) : Option (Nat × Expr) := do
  let n :: eq :: rhs := line | none
  guard (eq == sym "=")
  return (← ident n, ← expr rhs)

def delay (name : Nat) (xs : Line) : Option Statement := do
  let .num n :: label :: tail := xs.reverse | none
  if label == kw "for" then return .delay name (← expr tail.reverse) n none
  let .num d :: word :: e := tail | none
  guard (label == kw "within" && word == kw "for" && n > 0)
  return .delay name (← expr e.reverse) d (some n)

def statement (line : Line) : Option Statement := do
  let tag :: xs := line | none
  if tag == kw "requires" then return .require (← expr xs)
  if tag == kw "assert" then return .check (← expr xs)
  if tag == kw "ensures" then return .ensure (← expr xs)
  let first :: rest := xs | none
  let n ← ident first
  if tag == kw "input" || tag == kw "output" || tag == kw "state" then
    let (ty,tail) ← annotation rest
    if tag == kw "state" then
      let eq :: val := tail | none
      guard (eq == sym "=")
      return .state n ty (← literal ty val)
    if tail.isEmpty then
      return if tag == kw "input" then .input n ty none else .output n ty none
    let loc :: .num a :: data := tail | none
    guard (loc == kw "at")
    if tag == kw "input" then
      guard data.isEmpty
      return .input n ty (some a)
    let fallback :: val := data | none
    guard (fallback == kw "fallback")
    return .output n ty (some (a, ← literal ty val))
  let eq :: rhs := rest | none
  guard (eq == sym "=")
  if tag == kw "use" then
    let block :: actual := rhs | none
    return .use n (← ident block) (← (← args actual).mapM argument)
  if tag == kw "let" then return .letVal n (← expr rhs)
  if tag == kw "write" || tag == kw "next" then
    return .assign (tag == kw "write") n (← expr rhs)
  if tag == kw "delay" then return ← delay n rhs
  if tag == kw "rise" || tag == kw "fall" then
    return .edge (tag == kw "rise") n (← expr rhs)
  none

end Grammar
end ClockwingFront

namespace ClockwingFront

/-- A periodic activation, a minimum interarrival bound or an isolated call.
    The latter carries its deadline in the ABI's unused period field. -/
inductive Activation | periodic | sporadic | call
deriving DecidableEq

structure Header where
  name : Nat
  period : Nat
  deadline : Nat
  fresh : Nat
  jitter : Option Nat
  activation : Activation
deriving DecidableEq

abbrev Body := List Statement
abbrev Library := List (Nat × Body)

structure Document where
  header : Header
  defs : Library
  body : Body

namespace Grammar

def sections (defs : Library) (block : Option Nat) (rev : Body) : Text → Option Document
  | [] => none
  | line :: rows => do
    match block with
    | some name =>
      if line == [kw "end"] then
        sections ((name,rev.reverse)::defs) none [] rows
      else
        sections defs block ((← statement line)::rev) rows
    | none =>
      match line with
      | [head,n] =>
        guard (head == kw "block" && defs.length < 32)
        let name ← ident n
        guard (!(defs.any fun p => p.1 == name))
        sections defs (some name) [] rows
      | [head,n,p,.num per,d,.num deadline,f,.num fresh] =>
        guard (head == kw "task" && p == kw "period" && d == kw "deadline" && f == kw "fresh")
        guard (0 < deadline && deadline ≤ per && fresh > 0)
        let name ← ident n
        if let [a,b,.num j] :: rest := rows then
          if a == kw "clock" && b == kw "jitter" then
            guard (j < deadline && j ≤ 2147483647)
            return ⟨⟨name,per,deadline,fresh,some j,.periodic⟩,defs.reverse,← rest.mapM statement⟩
        return ⟨⟨name,per,deadline,fresh,none,.periodic⟩,defs.reverse,← rows.mapM statement⟩
      | _ => none

end Grammar

def parse := Grammar.sections [] none []
end ClockwingFront
