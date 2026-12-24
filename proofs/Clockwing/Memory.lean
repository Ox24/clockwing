/- The fixed linear-memory map, viewed through the addresses used by
   begin and finish. Arguments to put, get and word are handled separately. -/
import Clockwing.Bytes
set_option autoImplicit false
namespace ClockwingLower
open ClockwingTrace

inductive Place where
  | input (k : Nat) (byte : Bool)
  | output (k : Nat) (byte : Bool)
  | staged (k : Nat) (byte : Bool)
  | state (k : Nat)
  | next (k : Nat)
  | pending | fault | age | start
deriving DecidableEq

namespace Place

def address : Place → Nat
  | input k _ => k
  | output k _ => 128 + k
  | staged k _ => 256 + k
  | state k => 384 + 4*k
  | next k => 448 + 4*k
  | pending => 512
  | fault => 516
  | age => 520
  | start => 524

def byte : Place → Bool
  | input _ b | output _ b | staged _ b => b
  | _ => false

def valid : Place → Bool
  | input k b | output k b | staged k b => decide (k + width b ≤ 128)
  | state k | next k => decide (k < 16)
  | _ => true

theorem in_page (p : Place) (h : p.valid = true) :
    p.address + width p.byte ≤ 528 := by
  cases p <;> simp [address, valid, byte, width] at * <;> omega

def read (m : Memory) : Place → Word
  | input k b => decode (toRaw m.input) k b
  | output k b => decode (toRaw m.core.output) k b
  | staged k b => decode (toRaw m.scratch.staged) k b
  | state k => fetch m.core.state k
  | next k => fetch m.scratch.next k
  | pending => flag m.pending
  | fault => m.scratch.fault
  | age => m.scratch.age
  | start => m.scratch.start

def save (m : Memory) (v : Word) : Place → Memory
  | input k b => { m with input := update m.input k b v }
  | output k b => { m with core.output := update m.core.output k b v }
  | staged k b => { m with scratch.staged := update m.scratch.staged k b v }
  | state k => { m with core.state := replace m.core.state k v }
  | next k => { m with scratch.next := replace m.scratch.next k v }
  | pending => { m with pending := (v != 0) }
  | fault => { m with scratch.fault := v }
  | age => { m with scratch.age := v }
  | start => { m with scratch.start := v }

end Place

/-- Select one of four little-endian lanes. -/
def lane (w : Word) (i : Nat) : Byte :=
  match i with
  | 0 => lo w
  | 1 => b1 w
  | 2 => b2 w
  | _ => b3 w

def wordsAt (f : Nat → Word) (j : Nat) : Byte :=
  lane (f (j/4)) (j%4)

def meta (m : Memory) : Nat → Word
  | 0 => flag m.pending
  | 1 => m.scratch.fault
  | 2 => m.scratch.age
  | 3 => m.scratch.start
  | _ => 0

def tableAt (table : List Word) (i : Nat) : Word :=
  table[i]?.getD 0

/-- Logical memory of one controller. The table follows the mutable
    prefix. Any remaining bytes in the page initially contain zeros. -/
def pack (m : Memory) (table : List Word) : Raw :=
  fun i =>
    if i < 128 then toRaw m.input i
    else if i < 256 then toRaw m.core.output (i-128)
    else if i < 384 then toRaw m.scratch.staged (i-256)
    else if i < 448 then wordsAt (fetch m.core.state) (i-384)
    else if i < 512 then wordsAt (fetch m.scratch.next) (i-448)
    else if i < 528 then wordsAt (meta m) (i-512)
    else wordsAt (tableAt table) (i-528)

theorem read_word (f : Nat → Word) (k : Nat) :
    decode (wordsAt f) (4*k) false = f k := by
  have t : ∀ i, i < 4 → wordsAt f (4*k+i) = lane (f k) i := by
    intro i hi
    simp [wordsAt, show (4*k+i)/4 = k by omega, show (4*k+i)%4 = i by omega]
  have z := t 0 (by decide)
  rw [Nat.add_zero] at z
  simp only [decode, Bool.false_eq_true, if_false, t 3 (by decide),
    t 2 (by decide), t 1 (by decide), z]
  exact reassemble _

theorem read_region (f g : Raw) (base size k : Nat) (b : Bool)
    (bound : k + width b ≤ size)
    (agree : ∀ i, i < size → f (base + i) = g i) :
    decode f (base + k) b = decode g k b := by
  cases b <;> simp [width] at bound
  · simp [decode, Nat.add_assoc, agree k (by omega), agree (k+1) (by omega),
      agree (k+2) (by omega), agree (k+3) (by omega)]
  · simp [decode, agree k (by omega)]

theorem read_meta (m : Memory) (t : List Word) (k : Nat) (h : k < 4) :
    decode (pack m t) (512+4*k) false = meta m k := by
  exact (read_region (pack m t) (wordsAt (meta m)) 512 16 (4*k) false
    (by simp [width]; omega) (by
      intro i hi
      simp [pack, show ¬512+i < 128 by omega, show ¬512+i < 256 by omega,
        show ¬512+i < 384 by omega, show ¬512+i < 448 by omega,
        show ¬512+i < 512 by omega, show 512+i < 528 by omega,
        show 512+i-512 = i by omega])).trans (read_word _ k)

theorem read_packed (m : Memory) (t : List Word) (p : Place) (ok : p.valid = true) :
    decode (pack m t) p.address p.byte = p.read m := by
  cases p with
  | input k b =>
    simp [Place.valid] at ok
    have := read_region (pack m t) (toRaw m.input) 0 128 k b ok
      (by intro i h; simp [pack, h])
    simpa [Place.address, Place.byte, Place.read] using this
  | output k b =>
    simp [Place.valid] at ok
    exact read_region (pack m t) (toRaw m.core.output) 128 128 k b ok (by
      intro i h
      simp [pack, show ¬128+i < 128 by omega, show 128+i-128 = i by omega, show 128+i < 256 by omega])
  | staged k b =>
    simp [Place.valid] at ok
    exact read_region (pack m t) (toRaw m.scratch.staged) 256 128 k b ok (by
      intro i h
      simp [pack, show ¬256+i < 256 by omega, show 256+i-256 = i by omega, show ¬256+i < 128 by omega, show 256+i < 384 by omega])
  | state k =>
    simp [Place.valid] at ok
    exact (read_region (pack m t) (wordsAt (fetch m.core.state)) 384 64 (4*k) false
      (by simp [width]; omega) (by
        intro i h
        simp [pack, show ¬384+i < 384 by omega, show 384+i-384 = i by omega, show ¬384+i < 128 by omega, show ¬384+i < 256 by omega,
              show 384+i < 448 by omega])).trans (read_word _ k)
  | next k =>
    simp [Place.valid] at ok
    exact (read_region (pack m t) (wordsAt (fetch m.scratch.next)) 448 64 (4*k) false
      (by simp [width]; omega) (by
        intro i h
        simp [pack, show ¬448+i < 448 by omega, show 448+i-448 = i by omega, show ¬448+i < 128 by omega, show ¬448+i < 256 by omega,
              show ¬448+i < 384 by omega, show 448+i < 512 by omega])).trans (read_word _ k)
  | pending => exact read_meta m t 0 (by decide)
  | fault => exact read_meta m t 1 (by decide)
  | age => exact read_meta m t 2 (by decide)
  | start => exact read_meta m t 3 (by decide)

theorem read_table (m : Memory) (t : List Word) (k : Nat) :
    decode (pack m t) (528+4*k) false = tableAt t k := by
  exact (read_region (pack m t) (wordsAt (tableAt t)) 528 (4*k+4) (4*k) false
    (by simp [width]) (by
      intro i _
      simp [pack, show ¬528+i < 528 by omega, show 528+i-528 = i by omega, show ¬528+i < 128 by omega, show ¬528+i < 256 by omega,
        show ¬528+i < 384 by omega, show ¬528+i < 448 by omega,
        show ¬528+i < 512 by omega])).trans (read_word _ k)

end ClockwingLower
