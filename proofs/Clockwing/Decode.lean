/- A second direction of the byte check. This parser reads only the
   closed one-page subset. No instruction grouping, operand, declaration
   or data boundary is supplied by the compiler's syntax tree. A CPU,
   a Wasm binary validator and the W3C semantics are outside this model. -/
import Clockwing.Binary
set_option autoImplicit false
namespace ClockwingLower
namespace Decode

abbrev Stream := List Nat
abbrev Reader (α : Type) := Stream → Option (α × Stream)

/-- Terminated signed or unsigned LEB128, with separate range checks. -/
def leb (sign : Bool) : Nat → Reader Int
  | 0, _ | _, [] => none
  | n+1, x::xs => do
    if x < 128 then
      return (if sign && x ≥ 64 then (x : Int)-128 else x,xs)
    let (tail,rest) ← leb sign n xs
    return ((x : Int)-128+128*tail,rest)

def u32 (bs : Stream) : Option (Nat × Stream) := do
  let (x,xs) ← leb false 5 bs
  guard (0 ≤ x ∧ x < 4294967296)
  return (x.toNat,xs)

def literal (n : Nat) (bs : Stream) : Option (BitVec n × Stream) := do
  let (x,xs) ← leb true ((n+6)/7) bs
  guard (-2^(n-1) ≤ x ∧ x < 2^(n-1))
  return (BitVec.ofInt n x,xs)

def chunk (bs : Stream) : Option (Stream × Stream) := do
  let (size,xs) ← u32 bs
  let (part,rest) := xs.splitAt size
  guard (part.length = size)
  return (part,rest)

def consume : Stream → Stream → Option Stream
  | [],xs => some xs
  | b::bs,x::xs => if x = b then consume bs xs else none
  | _::_,[] => none

def fixed (tag : Nat) (expected : Stream) (bs : Stream) : Option Stream := do
  let (part,xs) ← chunk (← consume [tag] bs)
  guard (part == expected)
  return xs

/-- Only these declarations are accepted. Names use ASCII codes. -/
def header (bs : Stream) : Option Stream := do
  let bs ← consume [0,97,115,109,1,0,0,0] bs
  let bs ← fixed 1 [4,96,2,127,127,1,127,96,1,127,1,127,96,5,127,127,127,127,127,
    1,127,96,1,127,1,126] bs
  let bs ← fixed 3 [5,0,1,2,1,3] bs
  let bs ← fixed 5 [1,1,1,1] bs
  fixed 7 [5,3,112,117,116,0,0,3,103,101,116,0,1,5,98,101,103,105,110,
    0,2,6,102,105,110,105,115,104,0,3,4,119,111,114,100,0,4] bs

def simple (op : Nat) : Option Atom :=
  if op = 0x1b then some .choose else
  if op = 0x45 then some .zero else
  if op = 0x46 then some (.bin .eq) else
  if op = 0x47 then some (.bin .ne) else
  if op = 0x48 then some (.bin .ltS) else
  if op = 0x49 then some (.bin .ltU) else
  if op = 0x4a then some (.bin .gtS) else
  if op = 0x4b then some (.bin .gtU) else
  if op = 0x4c then some (.bin .leS) else
  if op = 0x4e then some (.bin .geS) else
  if op = 0x4f then some (.bin .geU) else
  if op = 0x53 then some (.test .ltS) else
  if op = 0x55 then some (.test .gtS) else
  if op = 0x56 then some (.test .gtU) else
  if op = 0x71 then some (.bin .and) else
  if op = 0x72 then some (.bin .or) else
  if op = 0x74 then some (.bin .shl) else
  if op = 0x7c then some (.wide .add) else
  if op = 0x7d then some (.wide .sub) else
  if op = 0x7e then some (.wide .mul) else
  if op = 0x7f then some (.wide .divS) else
  if op = 0xa7 then some .wrap else
  if op = 0xac then some (.ext true) else
  if op = 0xad then some (.ext false) else
  none

def atom (op : Nat) (bs : Stream) : Option (Atom × Stream) := do
  if op = 0x20 ∨ op = 0x21 then
    let (k,xs) ← u32 bs
    return (if op = 0x20 then .get k else .set k,xs)
  if op = 0x41 then
    let (v,xs) ← literal 32 bs
    return (.int v,xs)
  if op = 0x42 then
    let (v,xs) ← literal 64 bs
    return (.big v,xs)
  if op = 0x28 ∨ op = 0x2d then
    let (alignment,rest) ← u32 bs
    let (offset,xs) ← u32 rest
    guard (alignment ≤ (if op = 0x2d then 0 else 2))
    return (.load (op == 0x2d) alignment offset,xs)
  if op = 0x36 ∨ op = 0x3a then
    let xs ← consume [0,0] bs
    return (.store (op == 0x3a),xs)
  let a ← simple op
  return (a,bs)

/-- A list ends at else or end. The fuel bounds recursion depth only.
    A missing delimiter, an unexpected else or unused bytes are errors. -/
def instructions : Nat → Reader (Tree × Bool)
  | 0, _ | _, [] => none
  | n+1, op::xs => do
    if op = 0x05 then return ((.skip,true),xs)
    if op = 0x0b then return ((.skip,false),xs)
    if op = 0x04 then
      let body ← consume [0x40] xs
      let ((yes,alt),rest) ← instructions n body
      let ((no,bad),next) ← if alt then instructions n rest else some ((.skip,false),rest)
      guard (!bad)
      let ((tail,more),out) ← instructions n next
      return ((.seq (.branch alt yes no) tail,more),out)
    if op = 0x0f then
      let ((tail,more),out) ← instructions n xs
      return ((.seq .stop tail,more),out)
    let (a,rest) ← atom op xs
    let ((tail,more),out) ← instructions n rest
    return ((.seq (.one a) tail,more),out)

def functionBody (xs : Stream) : Option Tree := do
  let ((code,alt),rest) ← instructions xs.length xs
  guard (!alt && rest.isEmpty)
  return code

def entry (locals : Stream) (xs : Stream) : Option (Tree × Stream) := do
  let (body,next) ← chunk xs
  let code ← functionBody (← consume locals body)
  return (code,next)

def scan (xs : Stream) : Option ((Nat × Tree) × Stream) := do
  let (body,next) ← chunk xs
  let (slots,rest) ← u32 (← consume [2] body)
  guard (slots ≤ 256)
  let code ← functionBody (← consume [0x7f,1,0x7e] rest)
  return ((slots,code),next)

def readCode (code data : Stream) : Option Module := do
  let put ← entry [0] (← consume [5] code)
  let get ← entry [0] put.2
  let beginFn ← scan get.2
  let finishFn ← entry [1,1,0x7e] beginFn.2
  let word ← entry [0] finishFn.2
  guard word.2.isEmpty
  return ⟨put.1,get.1,beginFn.1.2,finishFn.1,word.1,beginFn.1.1,data⟩

def read (bs : Stream) : Option Module := do
  guard (bs.all (fun b => decide (b < 256)))
  let pre ← header bs
  let code ← chunk (← consume [10] pre)
  let seg ← chunk (← consume [11] code.2)
  guard seg.2.isEmpty
  let data ← chunk (← consume [1,0,0x41,0,0x0b] seg.1)
  guard (data.2.isEmpty && data.1.length ≤ 65536)
  readCode code.1 data.1

end Decode
end ClockwingLower
