/- The contract checked by Scan.correct reaches both exported calls.
   Only the initial representation of a raw snapshot and the supplied
   clock observations are assumed here. -/
import Clockwing.Step
set_option autoImplicit false
namespace ClockwingLower
namespace Logic
open ClockwingIR ClockwingTrace

theorem on_path (p : Plan) (u : Snapshot) (s : Scratch) (b : Bits) (r : Regs)
    (n : Nat) (rs : List Int) (code : List Instr) (health : Healthy p u)
    (align : Agrees n b r rs) (machine : typed p n b code = true)
    (pre : domain (image p u) (state u) n rs code)
    (post : goals (image p u) (state u) n rs code) :
    ClockwingLower.walk p.limit u s r n code = run p u s n rs code := by
  induction code generalizing s b r n rs with
  | nil => rfl
  | cons op os ih =>
    simp only [typed, Bool.and_eq_true] at machine
    rw [domain] at pre
    rw [goals] at post
    obtain ⟨w,good,meaning⟩ := step p u n op b r rs align health machine.1 pre.1 post.1
    have link := extend_agreement n b r rs p (image p u) (state u) op w align machine.1 pre.1 meaning
    rw [ClockwingLower.walk, good, run, write_ok p u s n op b r rs align machine.1]
    exact ih _ _ _ _ _ link machine.2 pre.2 post.2

def SafeProgram (p : Plan) := ∀ x y, Safe p.code x y

theorem arithmetic_source (p : Plan) (u : Snapshot) (s : Scratch)
    (safe : SafeProgram p) (checked : Typed p) (health : Healthy p u)
    (allowed : Domain p u) :
    Goals p u ∧ prepare p s u = desired p u s := by
  have post := promise_of_safe _ _ _ (safe _ _) allowed
  refine ⟨post,?_⟩
  rw [prepare]
  simp only [if_neg (not_not_intro health.1), if_neg (not_not_intro health.2.1)]
  have base : Agrees 0 (fun _ => false) clear [] :=
    ⟨fun _ bad => False.elim (Nat.not_lt_zero _ bad), fun _ bad => False.elim (Nat.not_lt_zero _ bad)⟩
  exact on_path p u (init s u.stamp) _ _ _ _ p.code health base checked allowed post

/-- All time quantities are unsigned microseconds lifted to naturals.
    The price after sampling applies to clocked programs. -/
def Window (l : Limits) (start age elapsed : Word) : Prop :=
  let finish := elapsed.toNat + l.tail.toNat
  let work := finish - start.toNat
  start.toNat ≤ elapsed.toNat ∧ finish ≤ l.deadline.toNat ∧
  (l.clocked = true → work ≤ l.work.toNat) ∧ work + age.toNat ≤ l.fresh.toNat

theorem gate_iff (l : Limits) (s : Scratch) (e : Word) :
    verdict l s e = 0 ↔ s.fault = 0 ∧ Window l s.start s.age e := by
  by_cases fault : s.fault = 0
  · simp only [verdict, if_neg (not_not_intro fault), Window, fault, ne_eq, not_true,
      if_false, true_and]
    have c := cause_nonzero .clock
    have d := cause_nonzero .late
    have a := cause_nonzero .stale
    cases h : l.clocked <;>
      simp only [Bool.false_eq_true, true_and, false_and, or_false, false_implies, true_implies] <;>
      split <;> (try split) <;> (try split) <;> simp only [c,d,a,not_false_eq_true,
        false_iff, true_iff] <;> omega
  · simp only [verdict, if_pos fault, fault, false_and]

theorem stamps (l : Limits) (u : Snapshot) (s : Scratch) (w : Regs) (n : Nat) (ops : List Instr) :
    (ClockwingLower.walk l u s w n ops).start = s.start ∧
    (ClockwingLower.walk l u s w n ops).age = s.age := by
  induction ops generalizing s w n with
  | nil => exact ⟨rfl,rfl⟩
  | cons op os ih =>
    rw [ClockwingLower.walk]
    cases evalSlot l u w op with
    | refuse => exact ⟨rfl,rfl⟩
    | accept v =>
      have t := ih (stage u w s op) (bump w n v) (n+1)
      cases op <;> exact t

theorem times (p : Plan) (u : Snapshot) (s : Scratch) :
    (prepare p s u).start = u.stamp.start ∧ (prepare p s u).age = u.stamp.age := by
  simp only [prepare]
  split
  · exact ⟨rfl,rfl⟩
  split
  · exact ⟨rfl,rfl⟩
  exact stamps p.limit u (init s u.stamp) clear 0 p.code

theorem accept_iff (p : Plan) (u : Snapshot) (s : Scratch) (e : Word) :
    verdict p.limit (prepare p s u) e = 0 ↔
      (prepare p s u).fault = 0 ∧ Window p.limit u.stamp.start u.stamp.age e := by
  rw [gate_iff,(times p u s).1,(times p u s).2]

theorem same_fallback (s : Scratch) (old : Core) (ts : List Target) :
    commit s false old ts = commit blank false old ts := by
  induction ts generalizing old with
  | nil => rfl
  | cons t ts ih =>
    rw [commit,commit]
    exact ih (t.place old t.fallback)

/-- No intermediate input update changes the sampled transaction.
    A nonzero status always selects the complete fallback and reset list.
    On a healthy in-domain snapshot the mathematical assertions hold,
    and the time test alone decides publication. -/
def Delivers (p : Plan) (b : Module) : Prop :=
  ∀ (m : Memory) (st : Stamp), m.pending = false →
    let u : Snapshot := ⟨m.core,m.input,st⟩
    ∃ wait : Memory,
      invoke b (pack m p.table) (.prepare st) = some (pack wait p.table,.i 0) ∧
      wait.pending = true ∧ wait.core = m.core ∧ wait.input = m.input ∧
      ∀ (nextInput : Image) (e : Word), ∃ (out : Memory) (v : Word),
        invoke b (pack {wait with input := nextInput} p.table) (.finish e) =
          some (pack out p.table,.i v) ∧ out.pending = false ∧ out.input = nextInput ∧
        (v = 0 → Window p.limit st.start st.age e) ∧
        (v ≠ 0 → out.core = commit blank false m.core p.targets) ∧
        (Healthy p u → Domain p u → Goals p u ∧
          (v = 0 ↔ Window p.limit st.start st.age e) ∧
          (v = 0 → out.core = commit (desired p u blank) true m.core p.targets))

theorem delivers (p : Plan) (ok : Checked p) (typedCode : Typed p)
    (safe : SafeProgram p) : Delivers p (lower p) := by
  intro m st idle
  let u : Snapshot := ⟨m.core,m.input,st⟩
  let s := prepare p m.scratch u
  let wait := Begin.mem u s
  refine ⟨wait,?_,rfl,rfl,rfl,?_⟩
  · have h := Begin.begin_call p m st ok.ops ok.beginLocals
    simp only [Begin.official, idle, Bool.false_eq_true, if_false] at h
    exact h
  · intro other e
    let out := Finish.completed p { wait with input := other } e
    let v := verdict p.limit s e
    refine ⟨out,v,?_,rfl,rfl,?_,?_,?_⟩
    · have h := Finish.finish_call p {wait with input := other} e ok.targets ok.finishLocals
      simp only [Finish.official, wait, Begin.mem, if_true] at h
      exact h
    · intro accepted
      exact ((accept_iff p u m.scratch e).mp accepted).2
    · intro rejected
      change commit s (v == 0) m.core p.targets = _
      rw [beq_eq_false_iff_ne.mpr rejected]
      exact same_fallback _ _ _
    · intro health domainOk
      obtain ⟨goalsChecked,matchS⟩ := arithmetic_source p u m.scratch safe typedCode health domainOk
      have clean : s.fault = 0 := by
        unfold s
        rw [matchS]
        exact (meta_run p u (init m.scratch st) 0 [] p.code).2.2
      refine ⟨goalsChecked,?_,?_⟩
      · exact (accept_iff p u m.scratch e).trans (and_iff_right clean)
      · intro zero
        obtain ⟨ver,pub⟩ := same_publication p.code _ _ _ _ p.targets m.core p.limit e
          ok.writes (fresh_draft p u m.scratch)
        obtain ⟨_,right⟩ := arithmetic_source p u blank safe typedCode health domainOk
        change commit s (v == 0) m.core p.targets = commit (desired p u blank) true m.core p.targets
        rw [← right]
        rw [← ver] at pub
        change commit s (v == 0) m.core p.targets =
          commit (prepare p blank u) (v == 0) m.core p.targets at pub
        rw [pub,zero,beq_self_eq_true]

#print axioms arithmetic_source
#print axioms accept_iff
#print axioms delivers

end Logic
end ClockwingLower
