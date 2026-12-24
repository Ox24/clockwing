/- A logical interpretation of a scan over decoded input and old state.
   The compiler emits a concrete instruction list and a separate formula.
   The conversion check in Scan.bridge must hold by definitional equality. -/
import Std

namespace ClockwingIR

inductive Binary where
  | add | sub | mul | div | eq | ne | lt | le | gt | ge | min | max | and | or
deriving DecidableEq

inductive Instr where
  | clock (jitter : Nat)
  | input (addr : Nat) (lo hi : Int) (bit : Bool)
  | old (addr : Nat) (lo hi seed : Int)
  | literal (v : Int)
  | inv (i : Nat)
  | binary (op : Binary) (i j : Nat)
  | select (c i j : Nat)
  | next (addr i : Nat) (lo hi : Int)
  | write (addr i : Nat) (lo hi : Int) (bit : Bool) (fallback : Int)
  | require (i : Nat)
  | check (i : Nat)
  | ensure (i : Nat)
deriving DecidableEq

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
    | .clock j => decide (n = 0 ∧ j ≤ 2147483647)
    | .input k _ _ b => decide (k + (if b then 1 else 4) ≤ 128)
    | .old k _ _ _ => k < 16
    | .literal v => decide (-2147483648 ≤ v ∧ v ≤ 2147483647)
    | .inv i | .ensure i | .check i | .require i => i < n
    | .next k i _ _ => decide (k < 16 ∧ i < n)
    | .write k i _ _ b _ => decide (k + (if b then 1 else 4) ≤ 128 ∧ i < n)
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
    -- Virtual address 128 represents the decoded start offset. No input
    -- field may point there. Rejected stamps never reach the scan contract.
    | .clock j => step (image 128) (domain ∧ (0 ≤ image 128 ∧ image 128 ≤ j)) goals
    | .input a l h _ => step (image a) (domain ∧ (l ≤ image a ∧ image a ≤ h)) goals
    | .old a l h _ => step (state a) (domain ∧ (l ≤ state a ∧ state a ≤ h)) goals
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
    | .next _ i l h | .write _ i l h _ _ =>
      step (reg i) domain (goals ∧ (l ≤ reg i ∧ reg i ≤ h))
    | .require i => step 0 (domain ∧ reg i = 1) goals
    | .check i | .ensure i => step 0 domain (goals ∧ reg i = 1)

def Safe (code : List Instr) (image state : Nat → Int) : Prop :=
  walk image state code 0 [] True True

/-- The declarations and the actual reads and writes are emitted separately.
    Widths in the two process images are measured in bytes. State uses cells. -/
structure Field where
  addr : Nat
  width : Nat
  low : Int
  high : Int
  seed : Int
deriving DecidableEq

def validFields (limit : Nat) (seeds : Bool) : List Field → Bool
  | [] => true
  | f :: rest =>
    decide (0 < f.width ∧ f.addr + f.width ≤ limit ∧
      -2147483648 ≤ f.low ∧ f.low ≤ f.high ∧ f.high ≤ 2147483647) &&
    (!seeds || decide (f.low ≤ f.seed ∧ f.seed ≤ f.high)) &&
    (limit != 128 || f.width != 1 || (f.low == 0 && f.high == 1)) &&
    rest.all (fun g => decide (f.addr + f.width ≤ g.addr ∨ g.addr + g.width ≤ f.addr)) &&
    validFields limit seeds rest

def ports (inputs : Bool) (code : List Instr) : List Field :=
  code.filterMap fun op => match op, inputs with
    | .input a l h b, true => some ⟨a, if b then 1 else 4, l, h, 0⟩
    | .write a _ l h b seed, false => some ⟨a, if b then 1 else 4, l, h, seed⟩
    | _, _ => none

def cells (read : Bool) (code : List Instr) : List Field :=
  code.filterMap fun op => match op, read with
    | .old a l h s, true => some ⟨a, 1, l, h, s⟩
    | .next a _ l h, false => some ⟨a, 1, l, h, 0⟩
    | _, _ => none

def equalFields (xs ys : List Field) : Bool :=
  xs.length == ys.length && xs.all fun f => ys.contains f

def validLayout (ins outs states : List Field) (code : List Instr) : Bool :=
  let capacity := match code with
    | .clock _ :: _ => 14
    | _ => 16
  validFields 128 false ins && validFields 128 true outs &&
  validFields capacity true states && !outs.isEmpty &&
  equalFields ins (ports true code) && equalFields outs (ports false code) &&
  equalFields states (cells true code) &&
  equalFields (states.map fun f => { f with seed := 0 }) (cells false code)

/-- Canonical CWV1 encoding. The low byte selects the operation and the
    remaining bytes select its operands. Signed data use two's complement. -/
def binaryTag : Binary → Nat
  | .add => 16 | .sub => 17 | .mul => 18 | .div => 19
  | .min => 20 | .max => 21 | .eq => 22 | .ne => 23
  | .lt => 24 | .le => 25 | .gt => 26 | .ge => 27
  | .and => 28 | .or => 29

def word32 (v : Int) : Nat := (v % 4294967296).toNat

def pack (tag a b c : Nat) (l h seed : Int) : List Nat :=
  [tag + 256*a + 65536*b + 16777216*c, word32 l, word32 h, word32 seed]

def slot (jitter work : Nat) : Instr → List Nat
  | .clock j => pack 13 0 0 0 jitter j work
  | .input a l h b => pack (if b then 1 else 2) a 0 0 l h 0
  | .old a l h s => pack 3 a 0 0 l h s
  | .literal v => pack 4 0 0 0 v 0 0
  | .inv i => pack 5 i 0 0 0 0 0
  | .select c i j => pack 6 c i j 0 0 0
  | .next a i l h => pack 7 a i 0 l h 0
  | .write a i l h b s => pack (if b then 8 else 9) a i 0 l h s
  | .check i => pack 10 i 0 0 0 0 0
  | .require i => pack 11 i 0 0 0 0 0
  | .ensure i => pack 12 i 0 0 0 0 0
  | .binary op i j => pack (binaryTag op) i j 0 0 0 0

def encode (period phase deadline fresh commit jitter work : Nat) (code : List Instr) : List Nat :=
  [827742019, period, phase, deadline, fresh, commit, code.length] ++ code.flatMap (slot jitter work)

end ClockwingIR
