/- Relate the source predicate to the exact memory returned by the
   decoded guest. A pending call can change scratch memory, but it does
   not publish staged state. Every completed call passes through Good. -/
import Clockwing.Origin
import Invariants
set_option autoImplicit false

namespace ClockwingState.Guest
open ClockwingIR ClockwingTrace ClockwingLower ClockwingLower.Logic
open ClockwingFront.Functions (collect updates)
open ClockwingContract (actual)

def stored (c : Core) : Values := fun i => (fetch c.state i).toInt

def targeted (k : Nat) : List Target → Bool
  | [] => false
  | .cell j _ :: ts => k == j || targeted k ts
  | .out _ _ _ :: ts => targeted k ts

def supported (p : Plan) : Instr → Bool
  | .clock _ => false
  | .old k _ _ _ => targeted k p.targets
  | .next k _ l h => targeted k p.targets &&
      decide (k < 16 ∧ -2147483648 ≤ l ∧ h ≤ 2147483647)
  | _ => true

private theorem same_after (xs : Fin 16 → Word) {k j : Nat} (v : Word) (ne : k ≠ j) :
    fetch (replace xs j v) k = fetch xs k := by
  by_cases h : k < 16
  · simp [fetch,h,replace,ne]
  · simp [fetch,h]

private theorem at_index (xs : Fin 16 → Word) (k : Nat) (v : Word) (ok : k < 16) :
    fetch (replace xs k v) k = v := by simp [fetch,replace,ok]

/-- Fallback values do not depend on either the previous state or
    the staged values. At every targeted cell, fault and startup agree. -/
private theorem fallback (k : Nat) (xs : List Target) (a b : Core)
    (ok : fetch a.state k = fetch b.state k ∨ targeted k xs = true) :
    fetch (ClockwingLower.commit blank false a xs).state k =
    fetch (ClockwingLower.commit blank false b xs).state k := by
  induction xs generalizing a b with
  | nil => exact ok.resolve_right (by simp [targeted])
  | cons t ts ih =>
    rw [ClockwingLower.commit,ClockwingLower.commit]
    apply ih
    cases t with
    | out => exact ok
    | cell j v =>
      by_cases ne : k = j
      · subst j
        left
        by_cases bound : k < 16
        · simp [Target.place,Target.fallback,at_index, bound]
        · simp [fetch,bound]
      · simp [targeted,ne] at ok
        simpa [Target.place,same_after _ _ ne] using ok

/-- All the staged bits of a targeted cell survive publication. -/
private theorem normal (k : Nat) (xs : List Target) (s : Scratch) (c : Core)
    (ok : fetch c.state k = fetch s.next k ∨ targeted k xs = true) :
    fetch (ClockwingLower.commit s true c xs).state k = fetch s.next k := by
  induction xs generalizing c with
  | nil => exact ok.resolve_right (by simp [targeted])
  | cons t ts ih =>
    rw [ClockwingLower.commit]
    apply ih
    cases t with
    | out => exact ok
    | cell j v =>
      by_cases ne : k = j
      · subst j
        left
        by_cases bound : k < 16
        · simp [Target.place,Target.candidate,at_index,bound]
        · simp [fetch,bound]
      · simp [targeted,ne] at ok
        simpa [Target.place,same_after _ _ ne] using ok

private theorem untouched (p : Plan) (u : Snapshot) (k : Nat)
    (pc : Nat) (rs : List Int) (s : Scratch) (code : List Instr)
    (plain : code.all (supported p) = true) (other : k ∉ keys code) :
    fetch (Logic.run p u s pc rs code).next k = fetch s.next k := by
  induction code generalizing s pc rs with
  | nil => rfl
  | cons op os ih =>
    simp only [List.all_cons,Bool.and_eq_true] at plain
    rw [Logic.run,ih _ _ _ plain.2 (by cases op <;> simp [keys] at other <;> simp [*])]
    cases op <;> try rfl
    case clock => exact False.elim (by simpa [supported] using plain.1)
    case next j i lo hi =>
      simp [keys] at other
      exact same_after _ _ other.1

private theorem stage_eq (p : Plan) (u : Snapshot) (vals : Values)
    (pc : Nat) (rs : List Int) (s : Scratch) (code : List Instr)
    (plain : code.all (supported p) = true) (unique : (keys code).Nodup)
    (results : goals (image p u) (state u) pc rs code)
    (trace : ∀ i ≥ pc, vals i = actual (image p u) (state u) pc rs code i) :
    ∀ q ∈ collect true vals pc code, targeted q.1 p.targets = true ∧
      (fetch (Logic.run p u s pc rs code).next q.1).toInt = q.2 := by
  induction code generalizing s pc rs with
  | nil => simp [collect]
  | cons op os ih =>
    let x := value (image p u) (state u) (readReg pc rs) op
    intro q mem
    rw [Logic.run]
    simp only [List.all_cons,Bool.and_eq_true] at plain
    rw [goals] at results
    have first : vals pc = x := by rw [trace pc (Nat.le_refl pc)]; simp [actual,x]
    have rest : ∀ i ≥ pc+1, vals i = actual (image p u) (state u) (pc+1) (x::rs) os i := by
      intro i later
      rw [trace i (by omega)]
      simp only [actual,if_neg (show i ≠ pc by omega),x]
    have nd : (keys os).Nodup := by
      cases op <;> simp only [keys,List.nodup_cons] at unique <;> first | exact unique | exact unique.2
    have tail := ih (pc+1) (x::rs) (Logic.write s u x op) plain.2 nd results.2 rest q
    cases op with
    | next k i lo hi =>
      simp only [keys,List.nodup_cons] at unique
      simp only [collect,if_true,List.mem_cons] at mem
      rcases mem with eq | later
      · subst q
        have h := plain.1
        simp only [supported,Bool.and_eq_true,decide_eq_true_eq] at h
        have size : fits x := by
          have range : lo ≤ x ∧ x ≤ hi := results.1
          unfold fits
          omega
        refine ⟨h.1,?_⟩
        rw [untouched _ _ _ _ _ _ _ plain.2 unique.1]
        change (fetch (replace s.next k (BitVec.ofInt 32 x)) k).toInt = vals pc
        rw [at_index _ _ _ h.2.1,encode_fit x size,first]
      · exact tail later
    | _ => exact tail (by simpa only [collect,Bool.false_eq_true,if_false,if_true] using mem)

private theorem installed (p : Plan) (u : Snapshot)
    (plain : p.code.all (supported p) = true) (unique : (keys p.code).Nodup)
    (post : Goals p u) :
    ∀ q ∈ updates p.code (image p u) (state u),
      stored (ClockwingLower.commit (desired p u blank) true u.old p.targets) q.1 = q.2 := by
  intro q mem
  obtain ⟨found,eq⟩ := stage_eq p u _ 0 [] (init blank u.stamp) p.code
    plain unique post (fun _ _ => rfl) q mem
  rw [stored,normal _ _ _ _ (Or.inr found)]
  exact eq

def ready (i : ClockwingFront.Image) (p : Plan) : Bool :=
  i.invariants.isEmpty ||
    (matchesAll i && p.code.all (supported p) && decide (keys p.code).Nodup &&
      i.invariants.all fun q =>
        observation true q.1 (fun _ => 0) (stored (initial p)) 0 [] i.code == some 1)

private theorem boot {i : ClockwingFront.Image} {p : Plan}
    (same : i.code = p.code) (ok : ready i p = true)
    (c : Core) : Holds i (stored (ClockwingLower.commit blank false c p.targets)) := by
  simp only [ready,Bool.or_eq_true,List.isEmpty_iff,Bool.and_eq_true,List.all_eq_true] at ok
  rcases ok with empty | ⟨⟨⟨checked,supportedAll⟩,_⟩,test⟩
  · intro q mem; simp [empty] at mem
  apply transfer checked (fun _ => 0) (stored (initial p))
  · intro k l h v mem
    rw [same] at mem
    have touch : targeted k p.targets = true := supportedAll _ mem
    exact congrArg BitVec.toInt (fallback k p.targets c _ (Or.inr touch))
  · exact fun q inside => beq_iff_eq.mp (test q inside)

theorem transaction {i : ClockwingFront.Image} {p : Plan}
    (same : i.code = p.code) (ok : ready i p = true) (u : Snapshot) (e : Word)
    (out : Core) (v : Word) (good : Good p u e out v) :
    Holds i (stored out) := by
  by_cases passed : v = 0
  · simp only [ready,Bool.or_eq_true,List.isEmpty_iff,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases ok with empty | ⟨⟨⟨checked,plain⟩,unique⟩,_⟩
    · intro q mem; simp [empty] at mem
    obtain ⟨post,eq⟩ := good.2.2.1 passed
    rw [eq]
    apply published checked (image p u) (state u)
    · rw [same]
      exact (good.2.1.mp passed).2.1
    · rw [same]
      exact post
    · rw [same]
      exact installed p u plain unique post
  · rw [good.2.2.2 passed]
    exact boot same ok _

private theorem step {i : ClockwingFront.Image} {p : Plan}
    (same : i.code = p.code) (ok : ready i p = true) (verified : Verified p)
    (a : Abstract) (op : Call) (bounds : InRange p a.core) (inv : Holds i (stored a.core)) :
    Holds i (stored (ClockwingTrace.step (reference p) a op).1.core) := by
  cases op with
  | access op => exact inv
  | prepare s =>
    rw [ClockwingTrace.step]
    cases a.saved <;> exact inv
  | finish e =>
    rw [ClockwingTrace.step]
    cases a.saved with
    | none => exact inv
    | some val =>
      obtain ⟨input,s⟩ := val
      exact transaction same ok ⟨a.core,input,s⟩ e _ _ (Logic.transaction p verified _ e bounds)

theorem history {i : ClockwingFront.Image} {p : Plan}
    (same : i.code = p.code) (ok : ready i p = true) (verified : Verified p)
    (ops : List Call) :
    Holds i (stored (runSpec (reference p) (startSpec p) ops).1.core) := by
  have every (a : Abstract) (xs : List Call) (bounds : InRange p a.core)
      (inv : Holds i (stored a.core)) :
      Holds i (stored (runSpec (reference p) a xs).1.core) := by
    induction xs generalizing a with
    | nil => exact inv
    | cons op os ih =>
      exact ih _ (step_invariant p verified a op bounds) (step same ok verified a op bounds inv)
  let zero : Core := ⟨fun _ => 0,fun _ => 0⟩
  exact every _ ops (reset_range p verified zero) (boot same ok zero)

/-- State at the end of *every* finite host-call sequence, including
    unfinished transactions and faults. The module is the one decoded
    from the exact published bytes. -/
def Protected (source profile file : List Nat) : Prop :=
  ∃ (i : ClockwingFront.Image) (h : ClockwingFront.Host) (b : Module),
    ClockwingFront.read source = some i ∧ ClockwingFront.Host.read profile = some h ∧
    Decode.read file = some b ∧ matchesAll i = true ∧
    ∀ ops : List Call, ∃ mem : Memory,
      let p := ClockwingFront.build i h
      runRaw b (instantiate b) ops =
        some (pack mem p.table,answers ops (runSpec (reference p) (startSpec p) ops).2) ∧
      Holds i (stored mem.core)

theorem protected_file {source profile file : List Nat}
    {i : ClockwingFront.Image} {h : ClockwingFront.Host} {p : Plan} {cap : Int}
    (parsed : ClockwingFront.read source = some i)
    (host : ClockwingFront.Host.read profile = some h)
    (same : ClockwingFront.build i h = p)
    (verified : Verified p) (artifact : ClockwingLower.Certified p file cap)
    (ok : ready i p = true) : Protected source profile file := by
  subst p
  obtain ⟨_,b,decode,_,enforced,_⟩ := artifact
  have paired : matchesAll i = true := by
    simp only [ready,Bool.or_eq_true,Bool.and_eq_true] at ok
    rcases ok with empty | ⟨⟨⟨checked,_⟩,_⟩,_⟩
    · simp [matchesAll,empty]
    · exact checked
  refine ⟨i,h,b,parsed,host,decode,paired,?_⟩
  intro ops
  obtain ⟨m,ran,_,core,_⟩ := enforced ops
  refine ⟨m,ran,?_⟩
  rw [core]
  exact history rfl ok verified ops

#print axioms transaction
#print axioms history
#print axioms protected_file
end ClockwingState.Guest
