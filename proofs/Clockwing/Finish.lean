/- The publication gate uses unsigned times. The reserved tail is
   charged even if the eventual physical transfer is shorter. -/
import Clockwing.ScanLower
set_option autoImplicit false
namespace ClockwingLower
open ClockwingTrace

namespace Finish

def stop (l : Limits) (x : Word) : Wide := x.zeroExtend 64 + l.tail.zeroExtend 64

def span (l : Limits) (s : Scratch) (x : Word) : Wide :=
  stop l x - s.start.zeroExtend 64

theorem stop_nat (l : Limits) (x : Word) :
    (stop l x).toNat = x.toNat + l.tail.toNat := widen_add _ _

theorem span_nat (l : Limits) (s : Scratch) (x : Word) (ordered : s.start.toNat ≤ x.toNat) :
    (span l s x).toNat = x.toNat + l.tail.toNat - s.start.toNat := by
  rw [span, BitVec.toNat_sub_of_le, stop_nat, unsigned]
  rw [BitVec.le_def, unsigned, stop_nat]
  omega

theorem age_nat (l : Limits) (s : Scratch) (x : Word) (ordered : s.start.toNat ≤ x.toNat) :
    (span l s x + s.age.zeroExtend 64).toNat =
      x.toNat + l.tail.toNat - s.start.toNat + s.age.toNat := by
  rw [BitVec.toNat_add_of_lt, span_nat _ _ _ ordered, unsigned]
  rw [span_nat _ _ _ ordered, unsigned]
  have := s.age.isLt
  have := l.tail.isLt
  have := x.isLt
  omega

def work : E 64 := .wide .sub .tmp (.ext false (.load .start))

def late (l : Limits) : E 32 :=
  let test : E 32 := .test .gtU .tmp (.big (l.deadline.zeroExtend 64))
  if l.clocked then .bin .or test (.test .gtU work (.big (l.work.zeroExtend 64)))
  else test

def stale (l : Limits) : E 32 :=
  .test .gtU (.wide .add work (.ext false (.load .age))) (.big (l.fresh.zeroExtend 64))

def reversed : E 32 := .bin .ltU (.arg 0) (.load .start)

def timing (l : Limits) : Cmd :=
  .seq (.temp (.wide .add (.ext false (.arg 0)) (.big (l.tail.zeroExtend 64))))
    (.branch (late l) (Begin.fault .late)
      (.guard (stale l) (Begin.fault .stale)) true)

def gate (l : Limits) : Cmd :=
  .guard (.zero (.load .fault)) (.branch reversed (Begin.fault .clock) (timing l) true)

def priced (l : Limits) (e : Env) := {e with bank.tmp := stop l (e.bank.args 0)}

abbrev lateNat (l : Limits) (e : Env) :=
  let endTime := (e.bank.args 0).toNat + l.tail.toNat
  l.deadline.toNat < endTime ∨
    (l.clocked = true ∧ l.work.toNat < endTime - e.mem.scratch.start.toNat)

abbrev staleNat (l : Limits) (e : Env) :=
  l.fresh.toNat < (e.bank.args 0).toNat + l.tail.toNat -
    e.mem.scratch.start.toNat + e.mem.scratch.age.toNat

theorem late_zero (l : Limits) (e : Env)
    (ordered : e.mem.scratch.start.toNat ≤ (e.bank.args 0).toNat) :
    (late l).val (priced l e) = 0 ↔ ¬lateNat l e := by
  have a := span_nat l e.mem.scratch (e.bank.args 0) ordered
  unfold span at a
  unfold late
  cases h : l.clocked <;>
    simp only [lateNat, h, Bool.false_eq_true, if_false, if_true, false_and, true_and,
      or_false, E.val, Test64.run, Pair32.run, flag_or, flag_zero, Bool.or_eq_false_iff,
      work, extend, Pair64.run, priced, Place.read, ult_nat, unsigned, stop_nat, a,
      decide_eq_false_iff_not, not_or]

theorem stale_zero (l : Limits) (e : Env)
    (ordered : e.mem.scratch.start.toNat ≤ (e.bank.args 0).toNat) :
    (stale l).val (priced l e) = 0 ↔ ¬staleNat l e := by
  have a := age_nat l e.mem.scratch (e.bank.args 0) ordered
  unfold span at a
  simp only [staleNat, stale, work, E.val, Test64.run, flag_zero, Pair64.run, priced,
    extend, Bool.false_eq_true, if_false, Place.read, ult_nat, unsigned, a,
    decide_eq_false_iff_not]

theorem late_safe (l : Limits) (e : Env) : (late l).safe e = true := by
  unfold late
  cases l.clocked <;> rfl

theorem reversed_zero (e : Env) : reversed.val e = 0 ↔
    ¬(e.bank.args 0).toNat < e.mem.scratch.start.toNat := by
  change flag ((e.bank.args 0).ult e.mem.scratch.start) = 0 ↔ _
  rw [ult_nat, flag_decide]

theorem stale_effect (l : Limits) (e : Env)
    (ordered : e.mem.scratch.start.toNat ≤ (e.bank.args 0).toNat) :
    Cmd.run (priced l e) (.guard (stale l) (Begin.fault .stale)) =
      if _ : staleNat l e then
        .live {priced l e with mem.scratch.fault := Cause.stale.id}
      else .live (priced l e) := by
  rw [Cmd.guard, Cmd.run, if_pos (by rfl)]
  by_cases h : staleNat l e
  · rw [if_neg (mt (stale_zero l e ordered).mp (not_not_intro h)), dif_pos h]; rfl
  · rw [if_pos ((stale_zero l e ordered).mpr h), dif_neg h]; rfl

def checked (e : Env) (t : Wide) (v : Word) : Env :=
  { e with bank.tmp := t, mem.scratch.fault := v }

theorem timing_effect (l : Limits) (e : Env)
    (clean : e.mem.scratch.fault = 0)
    (ordered : e.mem.scratch.start.toNat ≤ (e.bank.args 0).toNat) :
    Cmd.run e (timing l) = .live (checked e (stop l (e.bank.args 0))
      (verdict l e.mem.scratch (e.bank.args 0))) := by
  have temp : Cmd.run e (.temp (.wide .add (.ext false (.arg 0)) (.big (l.tail.zeroExtend 64)))) =
      .live (priced l e) := by rfl
  rw [timing, Cmd.run, temp]
  simp only
  rw [Cmd.run, if_pos (late_safe _ _)]
  simp only [verdict, if_neg (not_not_intro clean), if_neg (Nat.not_lt.mpr ordered)]
  by_cases over : lateNat l e
  · rw [if_neg (mt (late_zero l e ordered).mp (not_not_intro over)), if_pos over]
    rfl
  · rw [if_pos ((late_zero l e ordered).mpr over), if_neg over, stale_effect l e ordered]
    by_cases old : staleNat l e
    · rw [dif_pos old, if_pos old]
      rfl
    · rw [dif_neg old, if_neg old]
      simp only [checked, priced, ← clean]

theorem gate_effect (l : Limits) (e : Env) :
    ∃ t, Cmd.run e (gate l) = .live (checked e t (verdict l e.mem.scratch (e.bank.args 0))) := by
  rw [gate, Cmd.guard, Cmd.run, if_pos (by rfl)]
  have ok : E.val e (.zero (.load .fault)) = 0 ↔ e.mem.scratch.fault ≠ 0 := by
    change flag (e.mem.scratch.fault == 0) = 0 ↔ _
    rw [flag_zero, beq_eq_false_iff_ne]
  by_cases clean : e.mem.scratch.fault = 0
  · rw [if_neg (mt ok.mp (not_not_intro clean)), Cmd.run, if_pos (by rfl)]
    by_cases bad : (e.bank.args 0).toNat < e.mem.scratch.start.toNat
    · refine ⟨e.bank.tmp,?_⟩
      rw [if_neg (mt (reversed_zero e).mp (not_not_intro bad))]
      simp only [verdict, if_neg (not_not_intro clean), if_pos bad]
      rfl
    · rw [if_pos ((reversed_zero e).mpr bad)]
      exact ⟨_,timing_effect _ _ clean (Nat.le_of_not_lt bad)⟩
  · refine ⟨e.bank.tmp,?_⟩
    rw [if_pos (ok.mpr clean)]
    simp only [verdict, if_pos clean]
    rfl

#print axioms gate_effect

end Finish
end ClockwingLower
