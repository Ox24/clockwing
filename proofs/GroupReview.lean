/- Fixed data-only checker for a set of documents. A document can refer
   to one earlier document. Kernel reduction rechecks source assembly,
   membership, donor order, prefix and image equality on every edge.
   Fresh safety obligations occur once in the entire work list. -/
import Reuse
import LibraryReview
import Project
set_option autoImplicit false
namespace ClockwingReview.Group
open ClockwingFront ClockwingFront.Functions ClockwingReuse
open ClockwingIR

structure Document where
  source : List Nat
  project : Option (List Nat × ClockwingProject.Files)
  images : List Image
  donor : Nat
  tokens : Nat
  count : Nat
  rows : List Nat

def assembled (d : Document) : Prop :=
  ∀ manifest files, d.project = some (manifest,files) →
    ClockwingProject.assemble manifest files = some d.source

def linked (d : Document) : Bool :=
  match d.project with
  | none => true
  | some (m,fs) => decide (ClockwingProject.assemble m fs = some d.source)

def Local (d : Document) : Prop :=
  assembled d ∧ units d.source = some d.images ∧ Checked d.source

def follows (prior : List Document) (d : Document) : Prop :=
  d.rows ≠ [] → ∃ a, prior[d.donor]? = some a ∧
    Certified a.source d.source d.tokens d.count d.rows

def Verified : List Document → List Document → Prop
  | _, [] => True
  | prior, d::ds => Local d ∧ follows prior d ∧ Verified (prior ++ [d]) ds

def edge (prior : List Document) (d : Document) : Bool :=
  if d.rows.isEmpty then d.donor == 0 && d.tokens == 0 && d.count == 0
  else match prior[d.donor]? with
  | none => false
  | some a => check a.source d.source a.images d.images d.tokens d.count d.rows

def agrees : List Document → List Document → Bool
  | _, [] => true
  | prior, d::ds =>
    linked d && decide (units d.source = some d.images) && !d.images.isEmpty &&
      edge prior d && agrees (prior ++ [d]) ds

def keep (rows : List Nat) : Nat → List Image → List Image
  | _, [] => []
  | k, i::is =>
    let next := keep rows (k+1) is
    if k ∈ rows then next else i::next

def fresh (d : Document) := keep d.rows 0 d.images

def work : List Document → List Image
  | [] => []
  | d::ds => fresh d ++ work ds

private theorem covers (rows : List Nat) (offset : Nat) (images : List Image)
    (i : Image) (mem : i ∈ images) :
    i ∈ keep rows offset images ∨ ∃ k, offset+k ∈ rows ∧ images[k]? = some i := by
  induction images generalizing offset with
  | nil => simp at mem
  | cons j js ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · by_cases present : offset ∈ rows
      · exact Or.inr ⟨0,by simpa using present,rfl⟩
      · left; simp [keep,present]
    · rcases ih (offset+1) later with next | ⟨k,inside,atK⟩
      · left; simp only [keep]; split
        · exact next
        · exact List.mem_cons_of_mem _ next
      · right
        exact ⟨k+1,by rw [show offset+(k+1) = offset+1+k by omega]; exact inside,
          by simpa only [List.getElem?_cons_succ] using atK⟩

private theorem assembly {d : Document} (ok : linked d = true) : assembled d := by
  intro m fs source
  simpa only [linked,source,decide_eq_true_eq] using ok

private theorem follows_of {prior : List Document} {d : Document}
    (known : ∀ a ∈ prior, Local a) (read : units d.source = some d.images)
    (ok : edge prior d = true) : follows prior d := by
  intro nonempty
  have ne : d.rows.isEmpty = false := by cases h : d.rows <;> simp_all
  simp only [edge,ne,Bool.false_eq_true,if_false] at ok
  cases h : prior[d.donor]? with
  | none => simp [h] at ok
  | some a =>
    simp only [h] at ok
    have mem : a ∈ prior := by
      obtain ⟨bound,eq⟩ := List.getElem?_eq_some_iff.mp h
      rw [← eq]; exact List.getElem_mem bound
    obtain ⟨_,parsed,verified⟩ := known a mem
    exact ⟨a,rfl,certified verified parsed read ok⟩

theorem verify {prior ds : List Document} (known : ∀ a ∈ prior, Local a)
    (ok : agrees prior ds = true) (ready : ∀ i ∈ work ds, Sound i) :
    Verified prior ds := by
  induction ds generalizing prior with
  | nil => exact True.intro
  | cons d ds ih =>
    simp only [agrees, Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ok
    obtain ⟨⟨⟨⟨linked,read⟩,more⟩,step⟩,rest⟩ := ok
    have claim := follows_of known read step
    have localOk : Local d := by
      refine ⟨assembly linked,read,d.images,read,?_,?_⟩
      · intro empty; simp [empty] at more
      · intro i mem
        rcases covers d.rows 0 d.images i mem with new | ⟨k,ask,atK⟩
        · exact ready i (List.mem_append_left _ new)
        · rw [Nat.zero_add] at ask
          have ne : d.rows ≠ [] := by intro e; simp [e] at ask
          obtain ⟨a,_,certificate⟩ := claim ne
          exact transfer certificate read ask atK
    refine ⟨localOk,claim,ih ?_ rest (fun i h => ready i (List.mem_append_right _ h))⟩
    intro x mem
    rcases List.mem_append.mp mem with before | last
    · exact known x before
    · simp only [List.mem_singleton] at last
      exact last.symm ▸ localOk

theorem checked {ds : List Document} {proposed : List Image}
    {inputs : List (List Int)} {code : List (List Instr)}
    (ok : agrees [] ds = true) (assigned : work ds = proposed)
    (ready : Library.Prepared proposed inputs)
    (listed : proposed.map Image.code = code) (safe : Library.AllSafe code) :
    Verified [] ds := by
  subst proposed
  subst code
  exact verify (by simp) ok (Library.sound ready safe)

#print axioms checked
end ClockwingReview.Group
