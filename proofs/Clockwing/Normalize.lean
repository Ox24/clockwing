/- The parser uses one list per control arm. Lowering uses arbitrary
   association and explicit empty sequences. Flattening changes neither
   the observable transition nor the number of executed instructions. -/
import Clockwing.Sharp
set_option autoImplicit false
namespace ClockwingLower
open ClockwingTrace

def chain : Tree → Tree → Tree
  | .skip, k => k
  | .seq x y, k => chain x (chain y k)
  | .branch e y n, k => .seq (.branch e (chain y .skip) (chain n .skip)) k
  | .stop, k => .seq .stop k
  | .one a, k => .seq (.one a) k

def flat (t : Tree) := chain t .skip

def Equivalent (p q : Tree) : Prop :=
  ∀ f, Tree.run f p = Tree.run f q ∧ count f p = count f q

theorem suffix (p q : Tree) (same : Equivalent p q) (k : Tree) :
    Equivalent (.seq p k) (.seq q k) := by
  intro f
  simp only [Tree.run,count,(same f).1,(same f).2]
  exact ⟨True.intro,True.intro⟩

theorem at_end (p : Tree) : Equivalent (.seq p .skip) p := by
  intro f
  rw [Tree.run,count]
  cases p.run f <;> exact ⟨rfl,rfl⟩

theorem associate (p q r : Tree) : Equivalent (.seq p (.seq q r)) (.seq (.seq p q) r) := by
  intro f
  simp only [Tree.run,count]
  cases p.run f with
  | trap | exit => exact ⟨rfl,rfl⟩
  | go g => exact ⟨rfl,(Nat.add_assoc _ _ _).symm⟩

theorem same_branch (e : Bool) (x y a b : Tree) (ix : Equivalent x a) (iy : Equivalent y b) :
    Equivalent (.branch e x y) (.branch e a b) := by
  intro f
  simp only [Tree.run,count]
  cases f.stack with
  | nil => exact ⟨rfl,rfl⟩
  | cons v xs =>
    cases v with
    | j => exact ⟨rfl,rfl⟩
    | i n =>
      let g := { f with stack := xs }
      by_cases h : n = 0
      · simp only [if_pos h]
        exact ⟨(iy g).1,congrArg (1+·) (iy g).2⟩
      · simp only [if_neg h]
        exact ⟨(ix g).1,congrArg (1+·) (ix g).2⟩

theorem Equivalent.trans {x y z : Tree} (a : Equivalent x y) (b : Equivalent y z) :
    Equivalent x z := fun f => ⟨(a f).1.trans (b f).1,(a f).2.trans (b f).2⟩

theorem same_chain (p k : Tree) : Equivalent (chain p k) (.seq p k) := by
  induction p generalizing k with
  | skip => exact fun f => ⟨rfl,(Nat.zero_add _).symm⟩
  | one | stop => exact fun _ => ⟨rfl,rfl⟩
  | branch e x y ix iy =>
    exact suffix _ _ (same_branch e _ _ _ _
      ((ix .skip).trans (at_end x)) ((iy .skip).trans (at_end y))) k
  | seq x y ix iy =>
    have mid : Equivalent (.seq x (chain y k)) (.seq x (.seq y k)) := by
      intro f
      simp only [Tree.run,count]
      cases x.run f with
      | trap | exit => exact ⟨rfl,rfl⟩
      | go g => exact ⟨(iy k g).1,congrArg (count f x+·) (iy k g).2⟩
    exact (ix _).trans (mid.trans (associate _ _ _))

theorem same_flat (p : Tree) : Equivalent (flat p) p := (same_chain p .skip).trans (at_end p)

def normalize (b : Module) : Module :=
  ⟨flat b.put,flat b.get,flat b.beginFn,flat b.finishFn,flat b.word,b.slots,b.data⟩

theorem same_call (t : Tree) (h : Raw) (locals : Nat → Value) :
    Tree.call locals h (flat t) = Tree.call locals h t := by
  rw [Tree.call,Tree.call,(same_flat t _).1]

theorem normalized_call (b : Module) (h : Raw) (c : Call) :
    invoke (normalize b) h c = invoke b h c := by
  cases c with
  | access op => cases op <;> exact same_call _ _ _
  | prepare | finish => exact same_call _ _ _

theorem normalized_calls (b : Module) (h : Raw) (cs : List Call) :
    runRaw (normalize b) h cs = runRaw b h cs := by
  induction cs generalizing h with
  | nil => rfl
  | cons c cs ih => simp only [runRaw,normalized_call,ih]

#print axioms normalized_calls
end ClockwingLower
