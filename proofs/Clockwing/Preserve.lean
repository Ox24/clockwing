/- The source contract supplies the range at the last matching write.
   Other slots cannot damage it. Publication repeats this property for
   the actual destination list, with fallback values checked separately. -/
import Clockwing.Ranges
set_option autoImplicit false
namespace ClockwingLower
namespace Logic
open ClockwingTrace ClockwingIR

theorem update_range (d e : Range) (ok : d.valid = true) (c : Core) (v : Int)
    (compatibleWrite : e = d ∨ d.zone.apart e.zone = true)
    (post : e.low ≤ v ∧ v ≤ e.high)
    (before : e = d ∨ d.allows (d.zone.read c)) :
    d.allows (d.zone.read (e.zone.put c (BitVec.ofInt 32 v))) := by
  by_cases same : e = d
  · subst e
    apply fill _ ok
    simp [Range.valid,bounded] at ok
    rw [Range.allows,encode_fit _ (by unfold fits; omega)]
    exact post
  · exact apart d ok _ _ _ (compatibleWrite.resolve_left same) (before.resolve_left same)

theorem write_range (d : Range) (u : Snapshot) (s : Scratch) (op : Instr)
    (v : Int) (r : Values) (ok : d.valid = true)
    (legal : compatible d op = true)
    (post : promises r v op)
    (before : destination op = some d ∨ d.allows (d.zone.read (draft s))) :
    d.allows (d.zone.read (draft (write s u v op))) := by
  cases op
  case clock j =>
    simp [compatible] at legal
    have firstWrite := apart d ok (draft s) 1 (.cell 14) legal.1
      (before.resolve_left (by intro bad; contradiction))
    have eq : draft (write s u v (.clock j)) =
        Zone.put (Zone.put (draft s) 1 (.cell 14)) u.stamp.expected (.cell 15) := rfl
    rw [eq]
    exact apart d ok (Zone.put (draft s) 1 (.cell 14)) u.stamp.expected (.cell 15) legal.2 firstWrite
  case next i _ low high =>
    simp [compatible,destination] at legal before
    exact update_range d ⟨.cell i,low,high⟩ ok (draft s) v legal post before
  case write k _ low high bit _ =>
    simp [compatible,destination] at legal before
    exact update_range d ⟨.port k bit,low,high⟩ ok (draft s) v legal post before
  all_goals exact before.resolve_left (by intro bad; contradiction)

theorem draft_range (p : Plan) (u : Snapshot) (d : Range) (s : Scratch)
    (n : Nat) (rs : List Int) (os : List Instr) (ok : d.valid = true)
    (legal : os.all (compatible d) = true)
    (post : goals (image p u) (state u) n rs os)
    (before : os.any (fun op => decide (destination op = some d)) = true ∨
      d.allows (d.zone.read (draft s))) :
    d.allows (d.zone.read (draft (run p u s n rs os))) := by
  induction os generalizing s n rs with
  | nil => exact before.resolve_left (by intro bad; contradiction)
  | cons op os ih =>
    simp only [List.all_cons, Bool.and_eq_true] at legal
    rw [goals] at post
    rw [run]
    apply ih _ _ _ legal.2 post.2
    simp only [List.any_cons, Bool.or_eq_true, decide_eq_true_eq] at before
    rcases before with (now | later) | prior
    · exact Or.inr (write_range d u s op _ _ ok legal.1 post.1 (Or.inl now))
    · exact Or.inl later
    · exact Or.inr (write_range d u s op _ _ ok legal.1 post.1 (Or.inr prior))

theorem commit_one (d : Range) (s : Scratch) (yes : Bool) (c : Core) (t : Target)
    (ok : d.valid = true) (legal : permits d t = true)
    (ready : yes = true → d.allows (d.zone.read (draft s)))
    (before : d.zone = zone t ∨ d.allows (d.zone.read c)) :
    d.allows (d.zone.read (t.place c (if yes then t.candidate s else t.fallback))) := by
  have candidate : t.candidate s = (zone t).read (draft s) := by cases t <;> rfl
  have store : ∀ v, t.place c v = (zone t).put c v := by intro v; cases t <;> rfl
  rw [candidate,store]
  rw [permits] at legal
  by_cases same : d.zone = zone t
  · rw [if_pos same,decide_eq_true_eq] at legal
    rw [← same]
    apply fill d ok
    split
    · exact ready (by assumption)
    · exact legal
  · rw [if_neg same] at legal
    exact apart d ok _ _ _ legal (before.resolve_left same)

theorem commit_range (d : Range) (s : Scratch) (yes : Bool) (c : Core) (ts : List Target)
    (ok : d.valid = true) (legal : ts.all (permits d) = true)
    (ready : yes = true → d.allows (d.zone.read (draft s)))
    (before : ts.any (fun t => decide (d.zone = zone t)) = true ∨ d.allows (d.zone.read c)) :
    d.allows (d.zone.read (commit s yes c ts)) := by
  induction ts generalizing c with
  | nil => exact before.resolve_left (by intro bad; contradiction)
  | cons t ts ih =>
    simp only [List.all_cons, Bool.and_eq_true] at legal
    rw [commit]
    apply ih _ legal.2
    simp only [List.any_cons,Bool.or_eq_true,decide_eq_true_eq] at before
    rcases before with (now | later) | prior
    · exact Or.inr (commit_one d s yes c t ok legal.1 ready (Or.inl now))
    · exact Or.inl later
    · exact Or.inr (commit_one d s yes c t ok legal.1 ready (Or.inr prior))

#print axioms draft_range
#print axioms commit_range

end Logic
end ClockwingLower
