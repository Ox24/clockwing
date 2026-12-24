/- An alternative reader for Clockwing functions. First collect balanced
   token trees. Newlines delimit comments only. Brackets never reach the
   expression or statement parser as unmatched punctuation. -/
import Expansion
set_option autoImplicit false
namespace ClockwingFront.Functions
open Lexer

inductive Tree where
  | tok (t : Token)
  | par (xs : List Tree)
  | arr (xs : List Tree)
  | body (xs : List Tree)
deriving Repr

abbrev Seq := List Tree

namespace Scan

def start (c : Nat) : Option Pending :=
  if c == 35 || c == 11 then none else Lexer.fresh c

def step (p : Pending) (rev : Line) (c : Nat) : Option (Pending × Line) :=
  let restart := (start c).map fun q => (q,flush p rev)
  match p with
  | .blank => restart
  | .comment => some (if c == 10 then .blank else .comment,rev)
  | .word w n =>
    if letter c || digit c || c == 95 then
      if n < 48 then some (.word (128*w+c) (n+1),rev) else none
    else restart
  | .number v =>
    if digit c then
      let n := 10*v+(c-48)
      if n ≤ 4294967295 then some (.number n,rev) else none
    else restart
  | .sign a =>
    if a == 47 && c == 47 then some (.comment,rev)
    else if a == 46 && c == 46 then some (.sign (key ".." - 128),rev)
    else if pair a c || ((a == 45 || a == 61) && c == 62) ||
            (c == 61 && (a == 43 || a == 45 || a == 42 || a == 47 || a == 37 || a == key ".." - 128))
         then some (.blank,.op (128*(128+a)+c)::rev)
    else restart

def tokens (p : Pending) (rev : Line) : List Nat → Option Line
  | [] => some (flush p rev).reverse
  | c :: cs => do
    guard (c ≤ 255)
    let (q,xs) ← step p rev c
    tokens q xs cs

def tree (rev : Seq) (stack : List (Token × Seq)) : Line → Option Seq
  | [] => if stack.isEmpty then some rev.reverse else none
  | t :: ts => do
    if t == sym "(" || t == sym "[" || t == sym "{" then
      guard (stack.length < 64)
      tree [] ((t,rev)::stack) ts
    else if t == sym ")" || t == sym "]" || t == sym "}" then
      let (a,before) :: rest := stack | none
      let node ←
        if a == sym "(" && t == sym ")" then some (Tree.par rev.reverse)
        else if a == sym "[" && t == sym "]" then some (.arr rev.reverse)
        else if a == sym "{" && t == sym "}" then some (.body rev.reverse)
        else none
      tree (node::before) rest ts
    else tree (.tok t::rev) stack ts

def read (bytes : List Nat) : Option Seq := do
  guard (bytes.length ≤ 65536)
  let xs ← tokens .blank [] bytes
  guard (xs.length ≤ 16384)
  tree [] [] xs

end Scan

def same (t : Token) : Tree → Bool
  | .tok x => t == x
  | _ => false

def nameOf : Tree → Option Nat
  | .tok (.word n) => some n
  | _ => none

def name (x : Tree) : Option Nat := do
  let k ← nameOf x
  let banned := ["if","else","true","false","let","var","state","step","fn","const","type",
    "struct","enum","match","entry","for","while","loop","break","continue","in","return","requires",
    "ensures","assert","result","after","int","min","max","clamp","abs","len",
    "bool","i8","u8","i16","u16","i32","get","checked_div","some","none"]
  guard (!(banned.map key).contains k)
  return k

def cut (sep : Token) (rev : Seq) : Seq → Option (Seq × Seq)
  | [] => none
  | x :: xs => if same sep x then some (rev.reverse,xs) else cut sep (x::rev) xs

def listOf (items : List Seq) (acc : Seq) : Seq → Option (List Seq)
  | [] => some (if acc.isEmpty then items.reverse else (acc.reverse::items).reverse)
  | x :: xs =>
    if same (sym ",") x then
      if acc.isEmpty || items.length ≥ 128 then none else listOf (acc.reverse::items) [] xs
    else listOf items (x::acc) xs

def pieces (xs : Seq) : Option (List Seq) := do
  let parts ← listOf [] [] xs
  guard (parts.length ≤ 128)
  return parts

end ClockwingFront.Functions
