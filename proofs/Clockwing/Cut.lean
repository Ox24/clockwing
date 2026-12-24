/- The prefix up to the last domain assumption suffices. If it returns
   early its cost is bounded separately. If it falls through, the whole
   source domain holds. The verified program must reach its final result.
   This argument needs the invariant on the previously committed state. -/
import Clockwing.Sharp
import Clockwing.Invariant
set_option autoImplicit false
namespace ClockwingLower
namespace Cut
open ClockwingIR ClockwingTrace

def free : Instr → Bool
  | .input .. | .old .. | .clock .. | .require .. => false
  | _ => true

def take (p : Plan) (n : Nat) := {p with code := p.code.take n}

structure Screen (p : Plan) (n : Nat) : Prop where
  valid : (take p n).code.all (validOp p.limit) = true
  locals : (Begin.body (take p n)).locals 5 (take p n).code.length = true
  tags : Logic.typed p 0 (fun _ => false) (take p n).code = true
  last : (p.code.drop n).all free = true
  clock : p.limit.clocked = true → (take p n).code.any Logic.isClock = true

theorem suffix_free (i s : Logic.Values) (a b : List Instr) (n : Nat) (rs : List Int)
    (pre : Logic.domain i s n rs a)
    (plain : b.all free = true) : Logic.domain i s n rs (a++b) := by
  induction a generalizing n rs with
  | nil =>
    rw [List.nil_append]
    clear pre
    induction b generalizing n rs with
    | nil => exact True.intro
    | cons op os ih =>
      simp only [List.all_cons,Bool.and_eq_true] at plain
      rw [Logic.domain]
      refine ⟨?_,ih plain.2 _ _⟩
      have h := plain.1
      cases op <;> first | exact True.intro | contradiction
  | cons op os ih =>
    rw [Logic.domain] at pre
    rw [List.cons_append,Logic.domain]
    exact ⟨pre.1, ih _ _ pre.2⟩

theorem clean_walk (l : Limits) (u : Snapshot) (s : Scratch) (r : Regs) (t : Wide)
    (n : Nat) (ops : List Instr) (f : Env)
    (ok : ops.all (validOp l) = true) (unwritten : Begin.Fresh r n)
    (live : Cmd.run (Begin.job u s r t) (Begin.program l n ops) = .live f) :
    (ClockwingLower.walk l u s r n ops).fault = s.fault := by
  induction ops generalizing s r t n with
  | nil => rfl
  | cons op os ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    obtain ⟨tmp,step⟩ := Begin.slot_effect l u s r t n op ok.1 unwritten
    rw [Begin.program,Cmd.run,step] at live
    rw [ClockwingLower.walk]
    cases a : evalSlot l u r op with
    | refuse => rw [a] at live; contradiction
    | accept v =>
      rw [a] at live
      have next := ih (stage u r s op) (bump r n v) tmp (n+1) ok.2
        (Begin.next_fresh _ _ _ unwritten) live
      rw [next]
      cases op <;> rfl

theorem passed (p : Plan) (k : Nat) (m : Memory) (st : Stamp) (f : Env)
    (ok : Logic.Verified p) (cut : Screen p k) (prior : Logic.InRange p m.core)
    (idle : m.pending = false)
    (live : Cmd.run (Begin.enter m st) (Begin.body (take p k)) = .live f) :
    (Begin.staged p m st).scratch.fault = 0 := by
  let u : Snapshot := ⟨m.core,m.input,st⟩
  rw [Begin.body,Cmd.run,Begin.metadata] at live
  simp only [idle,Bool.false_eq_true,if_false] at live
  by_cases valid : st.valid ≠ 1
  · rw [if_pos valid] at live; contradiction
  rw [if_neg valid] at live
  by_cases same : st.expected ≠ st.received
  · rw [if_pos same] at live; contradiction
  rw [if_neg same] at live
  have clean := clean_walk p.limit u (init m.scratch st) clear 0 0 (take p k).code f cut.valid
    (by intro i h; rfl) live
  have base : Logic.Agrees 0 (fun _ => false) clear [] :=
    ⟨fun _ bad => False.elim (Nat.not_lt_zero _ bad), fun _ bad => False.elim (Nat.not_lt_zero _ bad)⟩
  have old := Logic.old_in_range p ok u prior
  obtain ⟨pre,clock⟩ := Logic.accepted_path p u (init m.scratch st) _ _ _ _ (take p k).code base
    cut.tags cut.valid (fun op h => old op (List.mem_of_mem_take h)) clean
  have health : Logic.Healthy p u :=
    ⟨Classical.byContradiction valid,Classical.byContradiction same,fun active => clock (cut.clock active)⟩
  have inside := suffix_free _ _ _ _ _ _ pre cut.last
  simp only [take,List.take_append_drop] at inside
  obtain ⟨_,result⟩ := Logic.arithmetic_source p u m.scratch ok.contract ok.typed health inside
  change (prepare p m.scratch u).fault = 0
  rw [result]
  exact (Logic.meta_run p u (init m.scratch st) 0 [] p.code).2.2

theorem exit_before (l : Limits) (n : Nat) (a b : List Instr) (e : Env) (r : Memory) (v : Word)
    (early : Cmd.run e (Begin.program l n a) = .done r v) :
    Cmd.run e (Begin.program l n (a++b)) = .done r v ∧
    Cmd.price e (Begin.program l n (a++b)) = Cmd.price e (Begin.program l n a) := by
  induction a generalizing n e with
  | nil => contradiction
  | cons op os ih =>
    rw [Begin.program, Cmd.run] at early
    simp only [List.cons_append,Begin.program.eq_2,Cmd.run.eq_6,Cmd.price.eq_7]
    cases firstSlot : Cmd.run e (Begin.slot l n op) with
    | trap => rw [firstSlot] at early; contradiction
    | done =>
      rw [firstSlot] at early
      exact ⟨early,rfl⟩
    | live g =>
      rw [firstSlot] at early
      obtain ⟨halt,price⟩ := ih (n+1) g early
      exact ⟨halt,congrArg (Cmd.price e (Begin.slot l n op)+·) price⟩

theorem same_charge (p : Plan) (k : Nat) (e : Env) (r : Memory) (v : Word)
    (done : (Begin.body (take p k)).run e = .done r v) :
    charge (Begin.body p) (.lit 0) e = charge (Begin.body (take p k)) (.lit 0) e := by
  simp only [Begin.body,take,charge,Cmd.run.eq_6,Cmd.price.eq_7] at done ⊢
  cases h : Begin.preamble.run e with
  | trap | done => rfl
  | live g =>
    rw [h] at done
    have result := exit_before p.limit 0 (p.code.take k) (p.code.drop k) g r v done
    rw [List.take_append_drop] at result
    simp only [result.1,result.2]
    simp only at done
    rw [done]

theorem prefix_bound (p : Plan) (k : Nat) (m : Memory) (st : Stamp) (cut : Screen p k) :
    (Begin.ticks (take p k) m st : Int) ≤ first (take p k) := by
  apply measured_bound
  intro trap
  have h := Begin.begin_call (take p k) m st cut.valid cut.locals
  change Tree.close (Tree.run (frame (Begin.shape (take p k)) (take p k).table
    (Begin.enter m st) []) (Begin.code (take p k))) = _ at h
  rw [trap] at h
  contradiction

def head (p : Plan) (k : Nat) := max (normal p) (first (take p k))

theorem bounded_begin (p : Plan) (k : Nat) (m : Memory) (st : Stamp)
    (ok : Logic.Verified p) (cut : Screen p k) (prior : Logic.InRange p m.core)
    (idle : m.pending = false) : (Begin.ticks p m st : Int) ≤ head p k := by
  cases h : (Begin.body (take p k)).run (Begin.enter m st) with
  | trap =>
    have step := Begin.begin_effect (take p k) m st cut.valid
    simp only [answer,h] at step
    contradiction
  | live g =>
    have clean := passed p k m st g ok cut prior idle h
    have bound := ClockwingWasm.bound (measured_path _ _ (Begin.live_path p m st ok.plan))
    rw [Begin.fallthrough p m st ok.plan idle clean] at bound
    exact Int.le_trans bound (Int.le_max_left _ _)
  | done r v =>
    have same : Begin.ticks p m st = Begin.ticks (take p k) m st := by
      simp only [Begin.ticks,Begin.code]
      rw [counted_function _ _ _ _ _ ok.plan.beginLocals rfl _ _
        (Begin.begin_effect _ _ _ ok.plan.ops)]
      rw [counted_function _ _ _ _ _ cut.locals rfl _ _
        (Begin.begin_effect (take p k) _ _ cut.valid)]
      exact same_charge p k _ r v h
    rw [same]
    exact Int.le_trans (prefix_bound p k m st cut) (Int.le_max_right _ _)

#print axioms bounded_begin

#print axioms passed
end Cut
end ClockwingLower
