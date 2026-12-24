/- From single-call correctness to an arbitrary host. The host can
   interleave reads, writes and malformed calls with an open transaction.
   Neither a solver result nor a trace file is a hypothesis here. -/
import Clockwing.Scratch
import Clockwing.Access
set_option autoImplicit false
namespace ClockwingLower
open ClockwingTrace

/-- Only facts a reproducer can check directly on the concrete program. -/
structure Checked (p : Plan) : Prop where
  ops : p.code.all (validOp p.limit) = true
  targets : p.targets.all Target.valid = true
  writes : p.targets.all (assigned p.code) = true
  beginLocals : (Begin.body p).locals 5 p.code.length = true
  finishLocals : (Finish.body p).locals 1 0 = true
  length : p.table.length ≤ 1031

/-- The executable representation contains only low-level instruction
    trees, one i32 local count, and the initial linear data. -/
structure Module where
  put : Tree
  get : Tree
  beginFn : Tree
  finishFn : Tree
  word : Tree
  slots : Nat
  data : List Nat

def start (p : Plan) : Memory :=
  ⟨initial p, fun _ => 0, false, blank⟩

def bytes (h : Raw) (n : Nat) : List Nat := (List.range n).map fun i => (h i).toNat

/-- The immutable table is serialized once from left to right. This keeps
    kernel reduction from repeating an indexed list walk for every byte. -/
def wordBytes (v : Word) : List Nat :=
  [(lo v).toNat,(b1 v).toNat,(b2 v).toNat,(b3 v).toNat]

def dataBytes (m : Memory) (t : List Word) : List Nat :=
  bytes (pack m []) 528 ++ t.flatMap wordBytes

theorem payload (t : List Word) :
    bytes (wordsAt (tableAt t)) (4*t.length) = t.flatMap wordBytes := by
  induction t with
  | nil => rfl
  | cons v vs ih =>
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm (4*_), List.flatMap_cons, ← ih]
    unfold bytes
    rw [List.range_add, List.map_append, List.map_map]
    congr 1
    · apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply, wordsAt, show (4+i)/4 = i/4+1 by omega,
        show (4+i)%4 = i%4 by omega, tableAt, List.getElem?_cons_succ]

theorem data_eq (m : Memory) (t : List Word) :
    bytes (pack m t) (528+4*t.length) = dataBytes m t := by
  unfold dataBytes
  rw [← payload]
  unfold bytes
  rw [List.range_add, List.map_append, List.map_map]
  refine congr (congrArg (fun l : List Nat => fun r : List Nat => l ++ r) ?_) ?_
  · apply List.map_congr_left
    intro i hi
    have := List.mem_range.mp hi
    simp only [pack, this, if_true]
  · apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, pack, if_neg (show ¬528+i < 128 by omega),
      if_neg (show ¬528+i < 256 by omega), if_neg (show ¬528+i < 384 by omega),
      if_neg (show ¬528+i < 448 by omega), if_neg (show ¬528+i < 512 by omega),
      if_neg (show ¬528+i < 528 by omega), Nat.add_sub_cancel_left]

def lower (p : Plan) : Module :=
  ⟨IO.put, IO.get, Begin.code p, Finish.code p, IO.word p.table.length, p.code.length,
    dataBytes (start p) p.table⟩

def invoke (b : Module) (h : Raw) : Call → Option (Raw × Value)
  | .access (.put k v) => Tree.call (IO.args k v) h b.put
  | .access (.get k) => Tree.call (IO.args k 0) h b.get
  | .access (.word k) => Tree.call (IO.args k 0) h b.word
  | .prepare s => Tree.call (localize ⟨5,b.slots⟩ ⟨Begin.args s,clear,0⟩) h b.beginFn
  | .finish x =>
    let a : Regs := fun i => if i = 0 then x else 0
    Tree.call (localize ⟨1,0⟩ ⟨a,clear,0⟩) h b.finishFn

def asValue (x : Int) : Call → Value
  | .access op => IO.reply x op
  | _ => .i (BitVec.ofInt 32 x)

def eval (p : Plan) (m : Memory) : Call → Memory × Int
  | .access op =>
    let r := access (reference p) m.core m.input op
    ({m with input := r.1},r.2)
  | .prepare stamp => ((Begin.official p m stamp).1, if m.pending then -1 else 0)
  | .finish x =>
    ((Finish.official p m x).1,
      if m.pending then (verdict p.limit m.scratch x).toNat else -1)

def guest (p : Plan) : Guest := fun m c => some (eval p m c)

theorem one_call (p : Plan) (ok : Checked p) (m : Memory) (c : Call) :
    invoke (lower p) (pack m p.table) c =
      some (pack (eval p m c).1 p.table, asValue (eval p m c).2 c) := by
  cases c with
  | access op =>
    have h := IO.access_ok m (reference p) op ok.length
    cases op <;> exact h
  | prepare s =>
    have h := Begin.begin_call p m s ok.ops ok.beginLocals
    refine h.trans ?_
    cases hm : m.pending <;> simp only [eval, asValue, Begin.official, hm, if_true,
      Bool.false_eq_true, if_false] <;> rfl
  | finish x =>
    have h := Finish.finish_call p m x ok.targets ok.finishLocals
    refine h.trans ?_
    cases hm : m.pending
    · simp only [eval, asValue, Finish.official, hm, Bool.false_eq_true, if_false]
      rfl
    · simp [eval, asValue, Finish.official, hm, BitVec.ofInt_ofNat, BitVec.ofNat_toNat]

theorem obligations (p : Plan) (ok : Checked p) : Obligations (reference p) (guest p) := by
  constructor
  · intro m op
    rfl
  · intro m s h
    simp [guest, eval, Begin.official, h]
  · intro m x h
    simp [guest, eval, Finish.official, h]
  · intro m s h _
    let u : Snapshot := ⟨m.core,m.input,s⟩
    let a := prepare p m.scratch u
    let stored := Begin.mem u a
    refine ⟨stored,?_,rfl,rfl,rfl,?_⟩
    · simp only [guest, eval, Begin.official, h, Bool.false_eq_true, if_false]
      rfl
    · intro input elapsed
      obtain ⟨ver,pub⟩ := same_publication p.code _ _ _ _ p.targets m.core p.limit elapsed
        ok.writes (fresh_draft p u m.scratch)
      let out := Finish.completed p {stored with input := input} elapsed
      refine ⟨out,?_,?_,rfl,rfl,True.intro⟩
      · simp only [guest, eval, reference, Finish.official, stored, Begin.mem, a, ver, if_true]
        rfl
      · exact pub

def runRaw (b : Module) (h : Raw) : List Call → Option (Raw × List Value)
  | [] => some (h,[])
  | c :: cs => do
    let r ← invoke b h c
    let other ← runRaw b r.1 cs
    return (other.1, r.2 :: other.2)

def answers (ops : List Call) (vs : List Int) : List Value :=
  List.zipWith (fun c v => asValue v c) ops vs

theorem raw_steps (p : Plan) (ok : Checked p) (m n : Memory) (ops : List Call)
    (vs : List Int) (h : runGuest (guest p) m ops = some (n,vs)) :
    runRaw (lower p) (pack m p.table) ops = some (pack n p.table, answers ops vs) ∧
    vs.length = ops.length := by
  induction ops generalizing m vs with
  | nil =>
    simp [runGuest] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨rfl,rfl⟩
  | cons c cs ih =>
    cases hg : runGuest (guest p) (eval p m c).1 cs with
    | none => simp [runGuest, guest, hg] at h
    | some res =>
      obtain ⟨last,replies⟩ := res
      have hh : runGuest (guest p) (eval p m c).1 cs = some (last,replies) := hg
      simp only [runGuest, guest, Option.bind_some, pure] at h
      simp [guest] at hh
      simp [hh] at h
      obtain ⟨rfl,rfl⟩ := h
      obtain ⟨step,len⟩ := ih _ _ hg
      simp [runRaw, one_call p ok, step, answers, len]

def startSpec (p : Plan) : Abstract := ⟨initial p, fun _ => 0, none⟩

theorem history (p : Plan) (ok : Checked p) (ops : List Call) :
    let a := runSpec (reference p) (startSpec p) ops
    ∃ n, runRaw (lower p) (pack (start p) p.table) ops =
        some (pack n p.table, answers ops a.2) ∧
      a.2.length = ops.length ∧ n.core = a.1.core ∧ n.input = a.1.input ∧
      Related (reference p) (guest p) a.1 n := by
  obtain ⟨n,h,rel⟩ := ClockwingTrace.history (reference p) (guest p) (obligations p ok)
    (startSpec p) (start p) ops ⟨rfl,rfl,True.intro,rfl⟩
  obtain ⟨steps,len⟩ := raw_steps p ok _ _ _ _ h
  exact ⟨n,steps,len,rel.1,rel.2.1,rel⟩

#print axioms one_call
#print axioms obligations
#print axioms history
/-- Instantiation writes one segment at zero into a zero-filled page.
    The internal Raw model uses total addresses, but instructions trap
    on a read or write beyond the 65,536 bytes of the page. -/
def instantiate (b : Module) : Raw :=
  fun i => BitVec.ofNat 8 (b.data[i]?.getD 0)

theorem table_end (m : Memory) (t : List Word) (i : Nat)
    (out : 528 + 4*t.length ≤ i) : pack m t i = 0 := by
  have far : t.length ≤ (i-528)/4 := by omega
  simp only [pack, if_neg (show ¬i < 128 by omega), if_neg (show ¬i < 256 by omega),
    if_neg (show ¬i < 384 by omega), if_neg (show ¬i < 448 by omega),
    if_neg (show ¬i < 512 by omega), if_neg (show ¬i < 528 by omega),
    wordsAt, tableAt, List.getElem?_eq_none far, Option.getD_none]
  match (i-528)%4 with
  | 0 | 1 | 2 | _+3 => rfl

theorem init_memory (p : Plan) : instantiate (lower p) = pack (start p) p.table := by
  funext i
  simp only [instantiate, lower, ← data_eq, bytes]
  by_cases inside : i < 528 + 4*p.table.length
  · rw [List.getElem?_eq_getElem (by simp [inside])]
    simp [BitVec.ofNat_toNat]
  · rw [List.getElem?_eq_none (by simp [Nat.le_of_not_lt inside])]
    rw [table_end _ _ _ (Nat.le_of_not_lt inside)]
    rfl

def Refines (p : Plan) (b : Module) : Prop :=
  b.data.length ≤ 65536 ∧
  ∀ ops : List Call,
    let a := runSpec (reference p) (startSpec p) ops
    ∃ n, runRaw b (instantiate b) ops = some (pack n p.table, answers ops a.2) ∧
      a.2.length = ops.length ∧ n.core = a.1.core ∧ n.input = a.1.input ∧
      Related (reference p) (guest p) a.1 n

theorem correct (p : Plan) (ok : Checked p) : Refines p (lower p) := by
  constructor
  · simp [lower, ← data_eq, bytes]
    have := ok.length
    omega
  · intro ops
    rw [init_memory]
    exact history p ok ops

#print axioms init_memory
#print axioms correct

end ClockwingLower
