/- Append to the grouped library verification of pixel.cwp followed by
   elapsed.cwp. Both claims start at the actual bytes of a legal frame.
   The second claim measures a modular difference, not a count of wraps. -/
namespace WireMeaning
open ClockwingFront ClockwingContract ClockwingIR ClockwingLower.Logic
open ClockwingFront.Functions
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 50000
set_option Elab.async false

def octets (a : Values) : List Nat → Prop
  | [] => True
  | i::is => (0 ≤ a i ∧ a i ≤ 255) ∧ octets a is

def word (a : Values) (k : Nat) := a k + 256 * a (k+4)
def colors (a _ : Values) : Prop := octets a [0,4,8,12,16,20]
def times (a _ : Values) : Prop := octets a [0,4,8,12]

/-- Every field can be recovered independently from the returned integer.
    The input components are unsigned, little-endian 16-bit values. -/
def rgb565 (a _ : Values) (out next : Assignments) : Prop :=
  ∃ x : Int, out = [(0,x)] ∧ next = [] ∧ 0 ≤ x ∧ x < 65536 ∧
    x / 2048 = word a 0 / 2048 ∧
    x / 32 % 64 = word a 8 / 1024 ∧
    x % 32 = word a 16 / 2048

def difference (a _ : Values) (out next : Assignments) : Prop :=
  out = [(0,(word a 8 - word a 0) % 65536)] ∧ next = []

private def packed (a : Values) :=
  (truncDiv (word a 0) 2048 * 64 + truncDiv (word a 8) 1024) * 32 +
    truncDiv (word a 16) 2048

private def wrapped (d : Int) :=
  if (if d < 0 then (1 : Int) else 0) = 1 then 65536 + min d (-1) else max d 0

private theorem bits (a old : Values) (h : colors a old) :
    0 ≤ packed a ∧ packed a < 65536 ∧
    packed a / 2048 = word a 0 / 2048 ∧
    packed a / 32 % 64 = word a 8 / 1024 ∧
    packed a % 32 = word a 16 / 2048 := by
  simp only [colors,octets] at h
  have r : 0 ≤ word a 0 ∧ word a 0 < 65536 := by simp only [word, Nat.reduceAdd]; omega
  have g : 0 ≤ word a 8 ∧ word a 8 < 65536 := by simp only [word, Nat.reduceAdd]; omega
  have b : 0 ≤ word a 16 ∧ word a 16 < 65536 := by simp only [word, Nat.reduceAdd]; omega
  simp only [packed,truncDiv,Int.not_lt.mpr r.1,Int.not_lt.mpr g.1,Int.not_lt.mpr b.1,
    if_false,show ¬ (2048:Int)<0 by decide,show ¬ (1024:Int)<0 by decide]
  omega

private theorem wrap (a old : Values) (h : times a old) :
    wrapped (word a 8 - word a 0) = (word a 8 - word a 0) % 65536 := by
  simp only [times,octets] at h
  have range : -65536 < word a 8 - word a 0 ∧ word a 8 - word a 0 < 65536 := by
    simp only [word, Nat.reduceAdd]; omega
  by_cases neg : word a 8 - word a 0 < 0 <;> simp [wrapped,neg] <;> omega

section
open GroupProof.Document1.LibraryProof
theorem pixel : Refines source "pixel" colors rgb565 := by
  apply refines verified expanded Definition4.expected (by simp) (by decide +kernel)
  · intro a old
    change domain a old 0 [] Definition4.Scan.program ↔ colors a old
    simp only [colors,octets,Definition4.Scan.program,domain,asks,and_true,true_and]
  · intro a old legal
    exact ⟨packed a,rfl,rfl,bits a old legal⟩
end

section
open GroupProof.Document2.LibraryProof
theorem elapsed : Refines source "elapsed" times difference := by
  apply refines verified expanded Definition4.expected (by simp) (by decide +kernel)
  · intro a old
    change domain a old 0 [] Definition4.Scan.program ↔ times a old
    simp only [times,octets,Definition4.Scan.program,domain,asks,and_true,true_and]
  · intro a old legal
    unfold difference
    rw [← wrap a old legal]
    exact ⟨rfl,rfl⟩
end

#print axioms pixel
#print axioms elapsed
end WireMeaning
