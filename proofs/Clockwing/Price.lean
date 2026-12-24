/- The proof cannot invent a processor cost. Given a per-opcode
   upper price and separate bounds on all other work, these two tests
   suffice. Arithmetic here is in nanoseconds, without wraparound. -/
import Clockwing.Transfer
set_option autoImplicit false
namespace ClockwingLower
namespace Transfer

structure Offer where
  puts : Nat
  gets : Nat
  before : Nat
  after : Nat

def Offer.front (c : Caps) (o : Offer) := 12 * o.puts + c.head
def Offer.back (c : Caps) (o : Offer) := c.tail + 6 * o.gets
def Offer.all (c : Caps) (o : Offer) := 12 * o.puts + c.pair + 6 * o.gets

def Fits (work tail : Nat) (c : Caps) (o : Offer) (price : Nat) : Prop :=
  o.before + price * o.front c + tail ≤ work ∧ o.after + price * o.back c ≤ tail

def Priceable (work tail : Nat) (c : Caps) (o : Offer) :=
  o.before + tail ≤ work ∧ o.after ≤ tail ∧ 0 < o.front c ∧ 0 < o.back c

def ceiling (work tail : Nat) (c : Caps) (o : Offer) :=
  min ((work - tail - o.before) / o.front c) ((tail - o.after) / o.back c)

theorem frontier (work tail : Nat) (c : Caps) (o : Offer) (price : Nat)
    (room : Priceable work tail c o) :
    Fits work tail c o price ↔ price ≤ ceiling work tail c o := by
  obtain ⟨prior,later,pos1,pos2⟩ := room
  simp only [Fits,ceiling,Nat.le_min,Nat.le_div_iff_mul_le pos1,Nat.le_div_iff_mul_le pos2]
  omega

/-- Counted operations are explicit integers. The host must supply
    conservative bounds even for engine transitions, clock sampling,
    scheduling interference and the chosen physical endpoint. -/
def Within (c : Caps) (o : Offer) (front back : Nat) :=
  front ≤ o.front c ∧ back ≤ o.back c ∧ front + back ≤ o.all c

theorem sufficient (work tail jitter deadline : Nat) (c : Caps) (o : Offer)
    (price front back firstNs lastNs wake : Nat)
    (profile : jitter + work ≤ deadline) (start : wake ≤ jitter)
    (counts : Within c o front back) (fits : Fits work tail c o price)
    (firstBound : firstNs ≤ o.before + price * front)
    (lastBound : lastNs ≤ o.after + price * back) :
    firstNs + tail ≤ work ∧ lastNs ≤ tail ∧ wake + firstNs + lastNs ≤ deadline ∧
    firstNs + lastNs ≤ o.before + o.after + price * o.all c := by
  obtain ⟨a,b,together⟩ := counts
  have x := Nat.mul_le_mul_left price a
  have y := Nat.mul_le_mul_left price b
  have z := Nat.mul_le_mul_left price together
  rw [Nat.mul_add] at z
  unfold Fits at fits
  omega

def Schedulable (p : Plan) (c : Caps) :=
  ∀ (o : Offer) (price front back firstNs lastNs wake : Nat),
    let work := p.limit.work.toNat * 1000
    let tail := p.limit.tail.toNat * 1000
    let jitter := p.limit.jitter.toNat * 1000
    let deadline := p.limit.deadline.toNat * 1000
    Priceable work tail c o →
    (Fits work tail c o price ↔ price ≤ ceiling work tail c o) ∧
    (wake ≤ jitter → Within c o front back → price ≤ ceiling work tail c o →
      firstNs ≤ o.before + price * front → lastNs ≤ o.after + price * back →
      firstNs + tail ≤ work ∧ lastNs ≤ tail ∧ wake + firstNs + lastNs ≤ deadline ∧
      firstNs + lastNs ≤ o.before + o.after + price * o.all c)

theorem schedulable (p : Plan) (c : Caps)
    (profile : p.limit.jitter.toNat + p.limit.work.toNat ≤ p.limit.deadline.toNat) :
    Schedulable p c := by
  intro o price front back firstNs lastNs wake
  dsimp only
  intro room
  have band := frontier _ _ c o price room
  refine ⟨band,?_⟩
  intro start counts cost
  exact sufficient _ _ (p.limit.jitter.toNat*1000) _ _ _ _ _ _ _ _ _
    (by omega) start counts (band.mpr cost)

#print axioms schedulable
end Transfer
end ClockwingLower
