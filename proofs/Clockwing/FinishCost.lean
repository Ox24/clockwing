/- The cost of the gate and of the stores cannot be maximized
   independently. For example, the stale branch must select reset. -/
import Clockwing.Meter
set_option autoImplicit false
namespace ClockwingLower
open ClockwingTrace

namespace Finish

def stores (yes : Bool) : Nat := if yes then 4 else 3

theorem copy_count (ts : List Target) (e : Env) (yes : Bool)
    (ok : ts.all Target.valid = true) :
    (publish yes ts).price e = ts.length * stores yes := by
  induction ts generalizing e with
  | nil => simp [publish,Cmd.price]
  | cons a ts ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    rw [publish, Cmd.price, one_effect a e yes ok.1]
    simp only
    rw [ih _ ok.2,List.length_cons,Nat.succ_mul,Nat.add_comm]
    have h : (single yes a).price e = stores yes := by cases yes <;> rfl
    rw [h]

theorem publish_count (ts : List Target) (e : Env) (ok : ts.all Target.valid = true) :
    (choose ts).price e = 4 + ts.length * stores (e.mem.scratch.fault == 0) := by
  rw [choose,Cmd.price,copy_count _ _ _ ok, copy_count _ _ _ ok]
  have b : ∀ x : Bool, 3+(1+if flag x = 0 then ts.length*stores false else ts.length*stores true) =
      4+ts.length*stores x := by
    intro x
    cases x <;> simp [flag] <;> omega
  exact b (e.mem.scratch.fault == 0)

def extra (l : Limits) := if l.clocked then 8 else 0

def fee (l : Limits) (s : Scratch) (e : Word) : Nat :=
  let work := e.toNat+l.tail.toNat-s.start.toNat
  if s.fault ≠ 0 then 0
  else if e.toNat < s.start.toNat then 8
  else if l.deadline.toNat < e.toNat + l.tail.toNat ∨
      l.clocked = true ∧ l.work.toNat < work then 17 + extra l
  else if l.fresh.toNat < work + s.age.toNat then 29 + extra l
  else 26 + extra l

theorem price_late (l : Limits) : (late l).price = 3 + extra l := by
  unfold late extra
  cases l.clocked <;> rfl

theorem stale_count (l : Limits) (e : Env)
    (ordered : e.mem.scratch.start.toNat ≤ (e.bank.args 0).toNat) :
    (Cmd.guard (stale l) (Begin.fault .stale)).price (priced l e) =
      if staleNat l e then 15 else 12 := by
  rw [Cmd.guard,Cmd.price]
  by_cases h : staleNat l e
  · rw [if_neg (mt (stale_zero _ _ ordered).mp (not_not_intro h)), if_pos h]
    rfl
  · rw [if_pos ((stale_zero _ _ ordered).mpr h), if_neg h]
    rfl

theorem timing_count (l : Limits) (e : Env)
    (clean : e.mem.scratch.fault = 0)
    (ordered : e.mem.scratch.start.toNat ≤ (e.bank.args 0).toNat) :
    5 + (timing l).price e = fee l e.mem.scratch (e.bank.args 0) := by
  have temp : Cmd.run e (.temp (.wide .add (.ext false (.arg 0)) (.big (l.tail.zeroExtend 64)))) =
      .live (priced l e) := by rfl
  rw [timing,Cmd.price,temp]
  simp only [fee, if_neg (not_not_intro clean), if_neg (Nat.not_lt.mpr ordered)]
  rw [Cmd.price,Cmd.price,price_late,stale_count l e ordered]
  by_cases over : lateNat l e
  · rw [if_neg (mt (late_zero l e ordered).mp (not_not_intro over)), if_pos over]
    simp [Cmd.price,E.price,Begin.fault,Nat.add_assoc]
    <;> omega
  · rw [if_pos ((late_zero l e ordered).mpr over), if_neg over]
    simp only [Cmd.price,E.price]
    by_cases old : staleNat l e
    · rw [if_pos old, if_pos old]; omega
    · rw [if_neg old, if_neg old]; omega

theorem gate_count (l : Limits) (e : Env) :
    (gate l).price e = 4 + fee l e.mem.scratch (e.bank.args 0) := by
  rw [gate, Cmd.guard, Cmd.price]
  have ok : E.val e (.zero (.load .fault)) = 0 ↔ e.mem.scratch.fault ≠ 0 := by
    change flag (e.mem.scratch.fault == 0) = 0 ↔ _
    rw [flag_zero, beq_eq_false_iff_ne]
  by_cases clean : e.mem.scratch.fault = 0
  · rw [if_neg (mt ok.mp (not_not_intro clean)),Cmd.price]
    by_cases bad : (e.bank.args 0).toNat < e.mem.scratch.start.toNat
    · rw [if_neg (mt (reversed_zero e).mp (not_not_intro bad))]
      simp only [fee, if_neg (not_not_intro clean), if_pos bad]; rfl
    · rw [if_pos ((reversed_zero e).mpr bad), ← timing_count l e clean (Nat.le_of_not_lt bad)]
      simp [reversed,E.price,Nat.add_assoc] <;> omega
  · rw [if_pos (ok.mpr clean)]
    simp only [fee, if_pos clean]
    rfl

def ticks (p : Plan) (m : Memory) (x : Word) : Nat :=
  count (frame shape p.table (enter m x) []) (code p)

def price (p : Plan) (s : Scratch) (x : Word) : Nat :=
  17 + fee p.limit s x + p.targets.length * stores (verdict p.limit s x == 0)

theorem exact_ticks (p : Plan) (m : Memory) (x : Word) (ok : Checked p) (h : m.pending = true) :
    ticks p m x = price p m.scratch x := by
  rw [ticks, code, counted_function shape p.table (enter m x) (body p) (.load .fault)
    ok.finishLocals rfl _ _ (finish_effect p m x ok.targets)]
  have pending : Cmd.run (enter m x) (Begin.refuse (.zero (.load .pending))) = .live (enter m x) := by
    simp only [Begin.refuse, Cmd.guard, Cmd.run, E.safe, E.val, Place.valid, if_true,
      Place.read, enter,h]
    rfl
  have start : (Begin.refuse (.zero (.load .pending))).price (enter m x) = 4 := by
    simp only [Begin.refuse, Cmd.guard, Cmd.price, E.val, Place.read, enter,h]
    rfl
  have clearFlag : Cmd.run (enter m x) (.save .pending (.lit 0)) =
      .live (enter {m with pending := false} x) := by rfl
  have initial : (Cmd.save .pending (.lit 0)).price (enter m x) = 3 := by rfl
  obtain ⟨tmp,gateOK⟩ := gate_effect p.limit (enter {m with pending := false} x)
  rw [charge,body]
  simp only [Cmd.series,Cmd.price.eq_7,Cmd.price.eq_1,Cmd.run.eq_6,Cmd.run.eq_1,
    pending,start,clearFlag,initial,
    gate_count,gateOK,choose_effect _ _ ok.targets,publish_count _ _ ok.targets]
  simp only [checked,enter,if_true,E.price,price,Nat.add_zero, Nat.add_assoc,
    Nat.add_left_comm, Nat.add_comm]
  <;> omega

def resetBound (p : Plan) := 17+3*p.targets.length
def passBound (p : Plan) := 43+extra p.limit+4*p.targets.length
def staleBound (p : Plan) := 46+extra p.limit+3*p.targets.length
def liveBound (p : Plan) := max (passBound p) (staleBound p)

theorem reset_price (p : Plan) (s : Scratch) (x : Word) (bad : s.fault ≠ 0) :
    price p s x = resetBound p := by
  simp only [price,fee,verdict,if_pos bad,beq_eq_false_iff_ne.mpr bad,stores,
    Bool.false_eq_true,if_false,resetBound]
  omega

theorem live_price (p : Plan) (s : Scratch) (x : Word) (clean : s.fault = 0) :
    price p s x ≤ liveBound p := by
  simp only [price,fee,verdict,if_neg (not_not_intro clean),liveBound,passBound,staleBound]
  have c := beq_eq_false_iff_ne.mpr (cause_nonzero .clock)
  have d := beq_eq_false_iff_ne.mpr (cause_nonzero .late)
  have a := beq_eq_false_iff_ne.mpr (cause_nonzero .stale)
  split <;> (try split) <;> (try split) <;>
    simp only [c,d,a,beq_self_eq_true,stores, Bool.false_eq_true, if_true, if_false] <;> omega

#print axioms exact_ticks
#print axioms live_price

end Finish
end ClockwingLower
