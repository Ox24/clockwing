/- Control paths in Clockwing's closed, forward-only WebAssembly subset.
   The logical semantics below erase values, allow either outcome of every
   if, and count opcodes except else and end delimiters. They do not model
   engine timing, memory traps, ABI overhead or instruction correctness. -/
import Std

namespace ClockwingWasm

inductive Flow where
  | empty
  | atom (op : Nat) (args : List Nat)
  | ret
  | seq (p q : Flow)
  | branch (hasElse : Bool) (yes no : Flow)

/-- Exactly one terminated immediate, with a bound on encoded length.
    WebAssembly's independent validator checks numeric range and typing. -/
def leb (limit : Nat) (bs : List Nat) : Bool :=
  decide (bs.length ≤ limit) && match bs.reverse with
  | [] => false
  | b :: rest => decide (b < 128) && rest.all (fun a => decide (128 ≤ a ∧ a < 256))

def ordinary (op : Nat) (args : List Nat) : Bool :=
  if [32,33,65].contains op then leb 5 args
  else if op == 66 then leb 10 args
  else if [40,45,54,58].contains op then
    match args with
    | [] => false
    | align :: offset => decide (align ≤ 2) && leb 5 offset
  else args.isEmpty && [27,69,70,71,72,73,74,75,76,78,79,83,85,86,
    113,114,116,124,125,126,127,167,172,173].contains op

def isEmpty : Flow → Bool
  | .empty => true
  | _ => false

def allowed : Flow → Bool
  | .empty | .ret => true
  | .atom op args => ordinary op args
  | .seq p q => allowed p && allowed q
  | .branch e y n => allowed y && allowed n && (e || isEmpty n)

def serialize : Flow → List Nat
  | .empty => []
  | .atom op args => op :: args
  | .ret => [15]
  | .seq p q => serialize p ++ serialize q
  | .branch e y n =>
    [4,64] ++ serialize y ++ (if e then 5 :: serialize n else []) ++ [11]

/-- false denotes fallthrough and true denotes an early return. -/
inductive Path : Flow → Bool → Nat → Prop where
  | skip : Path .empty false 0
  | step (op args) : Path (.atom op args) false 1
  | stop : Path .ret true 1
  | first {p q n} : Path p true n → Path (.seq p q) true n
  | both {p q b n m} : Path p false n → Path q b m → Path (.seq p q) b (n+m)
  | yes {e p q b n} : Path p b n → Path (.branch e p q) b (1+n)
  | no {e p q b n} : Path q b n → Path (.branch e p q) b (1+n)

/-- A negative value denotes an impossible exit mode. -/
def plus (a b : Int) : Int := if a < 0 ∨ b < 0 then -1 else a+b

def cost : Flow → Bool → Int
  | .empty, b => if b then -1 else 0
  | .atom _ _, b => if b then -1 else 1
  | .ret, b => if b then 1 else -1
  | .seq p q, b =>
    let after := plus (cost p false) (cost q b)
    if b then max (cost p true) after else after
  | .branch _ y n, b => plus 1 (max (cost y b) (cost n b))

theorem bound {p : Flow} {b : Bool} {n : Nat} (h : Path p b n) :
    (n : Int) ≤ cost p b := by
  induction h with
  | skip | step | stop => simp [cost]
  | first _ ih => simp only [cost, if_true]; omega
  | both _ _ ih ih' =>
    simp only [cost, plus]
    split <;> split <;> omega
  | yes _ ih | no _ ih =>
    simp only [cost, plus]
    split <;> omega

def longest (p : Flow) := max (cost p false) (cost p true)

theorem any_path {p : Flow} {b : Bool} {n : Nat} (h : Path p b n) :
    (n : Int) ≤ longest p := by
  have t := bound h
  unfold longest
  cases b <;> omega

/-- Declarations of a module with only the five integer functions, one
    private fixed-size memory, and a single active data segment. -/
def header : List Nat :=
  [0,97,115,109,1,0,0,0,
   1,26,4,96,2,127,127,1,127,96,1,127,1,127,96,5,127,127,127,127,127,
   1,127,96,1,127,1,126,3,6,5,0,1,2,1,3,5,4,1,1,1,1,
   7,37,5,3,112,117,116,0,0,3,103,101,116,0,1,5,98,101,103,105,110,
   0,2,6,102,105,110,105,115,104,0,3,4,119,111,114,100,0,4]

def smallLeb (n : Nat) : List Nat :=
  if n < 128 then [n] else if n < 16384 then [128 + n%128, n/128]
  else [128+n%128, 128+n/128%128, n/16384]

def frame (bs : List Nat) := smallLeb bs.length ++ bs

def body (locals : List Nat) (p : Flow) :=
  frame (locals ++ serialize p ++ [11])

def moduleBytes (put get scan finish word : Flow) (slots : Nat) (initial : List Nat) :=
  let code := [5] ++ body [0] put ++ body [0] get ++
    body ([2] ++ smallLeb slots ++ [127,1,126]) scan ++
    body [1,1,126] finish ++ body [0] word
  let data := [1,0,65,0,11] ++ frame initial
  header ++ [10] ++ frame code ++ [11] ++ frame data

end ClockwingWasm
