/- An independent reader for the original source bytes. No tactic executes
   a user string. Keywords and identifiers have the same lexical class.
   Pack each ASCII word in base 128 with a leading 1 to preserve its length. -/
import Std

namespace ClockwingFront

def packWord : List Nat → Nat :=
  List.foldl (fun w c => 128*w + c) 1

def key (s : String) : Nat := packWord (s.toList.map Char.toNat)

inductive Token
  | word (name : Nat)
  | num (value : Nat)
  | op (symbol : Nat)
deriving DecidableEq, BEq, Repr

abbrev Line := List Token
abbrev Text := List Line

def kw (s : String) : Token := .word (key s)
def sym (s : String) : Token := .op (key s)

namespace Lexer

def digit (c : Nat) : Bool := 48 ≤ c && c ≤ 57
def letter (c : Nat) : Bool := (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122)
def space (c : Nat) : Bool := c == 32 || (9 ≤ c && c ≤ 13)

def pair (a b : Nat) : Bool :=
  if b == 61 then a == 61 || a == 33 || a == 60 || a == 62
  else a == b && (a == 38 || a == 124)

inductive Pending
  | blank
  | word (w size : Nat)
  | number (value : Nat)
  | sign (a : Nat)
  | comment

-- Lines and tokens are collected newest first.
def flush (p : Pending) (xs : Line) : Line :=
  match p with
  | .blank | .comment => xs
  | .word w _ => .word w :: xs
  | .number n => .num n :: xs
  | .sign c => .op (128 + c) :: xs

def close (xs : Line) (rows : Text) : Text :=
  match xs with
  | [] => rows
  | _ => xs.reverse :: rows

def fresh (c : Nat) : Option Pending :=
  if c == 35 then some .comment
  else if space c then some .blank
  else if digit c then some (.number (c-48))
  else if letter c then some (.word (128+c) 1)
  else if 33 ≤ c && c ≤ 126 && c != 95 then some (.sign c)
  else none

def tick (p : Pending) (xs : Line) (c : Nat) : Option (Pending × Line) :=
  let restart := (fresh c).map (fun next => (next,flush p xs))
  match p with
  | .blank => restart
  | .comment => some (.comment,xs)
  | .word w n =>
      if letter c || digit c || c == 95 then
        if n < 48 then some (.word (128*w+c) (n+1), xs) else none
      else restart
  | .number v =>
      if digit c then
        let n := 10*v+(c-48)
        if n ≤ 4294967295 then some (.number n, xs) else none
      else if letter c || c == 95 then none else restart
  | .sign a =>
      if pair a c then some (.blank, .op (128*(128+a)+c) :: xs)
      else restart

def walk (p : Pending) (row : Line) (done : Text) : List Nat → Option Text
  | [] => some (close (flush p row) done).reverse
  | c :: cs =>
    if c > 255 then none
    else if c = 10 then walk .blank [] (close (flush p row) done) cs
    else match tick p row c with
    | none => none
    | some (q,next) => walk q next done cs

end Lexer

def lex (raw : List Nat) : Option Text :=
  if raw.length ≤ 65536 then Lexer.walk .blank [] [] raw else none

end ClockwingFront
