/- The integer gate and a nanosecond host. Round the wake-up time and
   the preparation duration up separately. Rounding both timestamps up
   and then subtracting them can undercount the duration. -/
import Clockwing.Split
set_option autoImplicit false
namespace ClockwingLower
namespace Transfer
open ClockwingTrace

def micro (n : Nat) := (n + 999) / 1000

theorem ceiling_micro (n : Nat) :
    n ≤ micro n * 1000 ∧ micro n * 1000 < n + 1000 := by
  unfold micro
  omega

/-- All host times in this record are in ns. Age includes the uncertainty
    of acquisition, alignment and the oldest dependency at the snapshot. -/
structure Times where
  wake : Nat
  firstNs : Nat
  lastNs : Nat
  age : Nat

def Readings (s : Stamp) (x : Word) (t : Times) :=
  s.start.toNat = micro t.wake ∧ x.toNat = s.start.toNat + micro t.firstNs ∧
  t.age ≤ s.age.toNat * 1000

def OnTime (p : Plan) (c : Caps) (u : Snapshot) (x v : Word)
    (a d i o : Nat) : Prop :=
  ∀ (t : Times) (before after price : Nat),
    let offer : Offer := ⟨i,o,before,after⟩
    let work := p.limit.work.toNat * 1000
    let tail := p.limit.tail.toNat * 1000
    Priceable work tail c offer → price ≤ ceiling work tail c offer →
    Readings u.stamp x t → t.wake ≤ p.limit.jitter.toNat * 1000 →
    t.firstNs ≤ before + price * a → t.lastNs ≤ after + price * d →
    t.wake + t.firstNs + t.lastNs ≤ p.limit.deadline.toNat * 1000 ∧
    t.firstNs + t.lastNs ≤ before + after + price * offer.all c ∧
    (v = 0 → t.age + t.firstNs + t.lastNs ≤ p.limit.fresh.toNat * 1000) ∧
    (Logic.Healthy p u → Logic.Domain p u →
      u.stamp.age.toNat + p.limit.work.toNat ≤ p.limit.fresh.toNat → v = 0)

theorem physical (p : Plan) (c : Caps) (u : Snapshot) (x v : Word) (out : Core)
    (a d i o : Nat) (good : Logic.Good p u x out v)
    (scheduled : Schedulable p c)
    (budget : p.limit.jitter.toNat + p.limit.work.toNat ≤ p.limit.deadline.toNat)
    (cost : Within c ⟨i,o,0,0⟩ a d) : OnTime p c u x v a d i o := by
  intro t before after price offer work tail room bound readings starts head back
  have limits := (scheduled offer price a d t.firstNs t.lastNs t.wake room).2
    starts cost bound head back
  obtain ⟨early,late,response,totalCost⟩ := limits
  obtain ⟨wake,elapsed,age⟩ := readings
  obtain ⟨_,gate,_⟩ := good
  refine ⟨response,totalCost,?_,?_⟩
  · intro pass
    have window := (gate.mp pass).2.2
    simp only [Logic.Window] at window
    have := (ceiling_micro t.firstNs).1
    omega
  · intro health domain fresh
    refine gate.mpr ⟨health,domain,?_⟩
    have roundWake := (ceiling_micro t.wake).2
    have roundFront := (ceiling_micro t.firstNs).2
    simp only [Logic.Window]
    omega

/-- Rounding the two absolute timestamps separately would allow an
    apparent zero duration for an actual 998 ns interval. -/
theorem lost_interval :
    micro 999 - micro 1 = 0 ∧ micro (999 - 1) = 1 := by decide

#print axioms physical
end Transfer
end ClockwingLower
