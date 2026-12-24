/- A logical interpretation of a scan over decoded input and old state.
   The compiler emits a concrete instruction list and a separate formula.
   The conversion check in Scan.bridge must hold by definitional equality. -/
import Std

namespace ClockwingIR

inductive Binary where
  | add | sub | mul | div | eq | ne | lt | le | gt | ge | min | max | and | or

inductive Instr where
  | input (addr : Nat) (lo hi : Int)
  | old (addr : Nat) (lo hi : Int)
  | literal (v : Int)
  | inv (i : Nat)
  | binary (op : Binary) (i j : Nat)
  | select (c i j : Nat)
  | next (addr i : Nat) (lo hi : Int)
  | write (addr i : Nat) (lo hi : Int)
  | require (i : Nat)
  | check (i : Nat)
  | ensure (i : Nat)

def truncDiv (a b : Int) : Int :=
  if a < 0 then (if b < 0 then (-a) / (-b) else -((-a) / b))
  else (if b < 0 then -(a / (-b)) else a / b)

def calculate (op : Binary) (a b : Int) : Int :=
  match op with
  | .add => a + b
  | .sub => a - b
  | .mul => a * b
  | .div => truncDiv a b
  | .eq => if a = b then 1 else 0
  | .ne => if a ≠ b then 1 else 0
  | .lt => if a < b then 1 else 0
  | .le => if a ≤ b then 1 else 0
  | .gt => if a > b then 1 else 0
  | .ge => if a ≥ b then 1 else 0
  | .min | .and => min a b
  | .max | .or => max a b

def refs (n : Nat) : List Instr → Bool
  | [] => n ≤ 256
  | op :: rest =>
    let ok : Bool := match op with
    | .input k _ _ => k < 128
    | .old k _ _ => k < 16
    | .literal v => decide (-2147483648 ≤ v ∧ v ≤ 2147483647)
    | .inv i | .ensure i | .check i | .require i => i < n
    | .next k i _ _ => decide (k < 16 ∧ i < n)
    | .write k i _ _ => decide (k < 128 ∧ i < n)
    | .binary _ i j => decide (i < n ∧ j < n)
    | .select c i j => decide (c < n ∧ i < n ∧ j < n)
    ok && refs (n+1) rest

def fits (v : Int) := -2147483648 ≤ v ∧ v ≤ 2147483647

/-- Each slot denotes a value, a restriction on the domain and/or an
    obligation. Reads use register numbers in the original forward order. -/
def walk (image state : Nat → Int) (code : List Instr) (n : Nat)
    (rs : List Int) (domain goals : Prop) : Prop :=
  match code with
  | [] => domain → goals
  | op :: rest =>
    let reg := fun i => rs.getD (n - 1 - i) 0
    let step := fun (v : Int) (d g : Prop) =>
      walk image state rest (n+1) (v :: rs) d g
    match op with
    | .input a l h => step (image a) (domain ∧ (l ≤ image a ∧ image a ≤ h)) goals
    | .old a l h => step (state a) (domain ∧ (l ≤ state a ∧ state a ≤ h)) goals
    | .literal v => step v domain goals
    | .inv i => step (1-reg i) domain (goals ∧ fits (1-reg i))
    | .binary b i j =>
      let v := calculate b (reg i) (reg j)
      let prior := match b with
        | .div => goals ∧ reg j ≠ 0
        | _ => goals
      step v domain (prior ∧ fits v)
    | .select c i j =>
      let v := if reg c = 1 then reg i else reg j
      step v domain (goals ∧ fits v)
    | .next _ i l h | .write _ i l h =>
      step (reg i) domain (goals ∧ (l ≤ reg i ∧ reg i ≤ h))
    | .require i => step 0 (domain ∧ reg i = 1) goals
    | .check i | .ensure i => step 0 domain (goals ∧ reg i = 1)

def Safe (code : List Instr) (image state : Nat → Int) : Prop :=
  walk image state code 0 [] True True

end ClockwingIR
