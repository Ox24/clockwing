/- A second derivation for networks/cooling.route, in integer microseconds.
   This file is standalone. It uses no table from the phase sweep. -/
import Std

set_option autoImplicit false
namespace ClockwingCooling

def middle (a m j : Int) := 40 + a + 250*m + 750*j
def last (a b m n i : Int) := 40 + a + 250*m + b + 250*n + 1000*i
def sensor (t : Int) := 40 + 500*((t-124-40)/500)
def selected (a b m n i : Int) := (last a b m n i - 134 - middle a m 0)/750

def firstGap (a m j : Int) := middle a m j - sensor (middle a m j)
def secondGap (a b m n i : Int) :=
  last a b m n i - middle a m (selected a b m n i)
def age (a b m n i : Int) :=
  last a b m n i - sensor (middle a m (selected a b m n i)) + 52
def oldAge (a b m n i : Int) :=
  last a b m n i - sensor (middle a m (selected a b m n i - 1)) + 52

def Up (a m : Int) : Prop :=
  ∀ j, 124 ≤ firstGap a m j ∧ firstGap a m j ≤ 503 ∧
       firstGap a m j + 54 ≤ 500 ∧ firstGap a m (j-1) + 750 + 54 ≤ 1250

def Down (a b m n limit : Int) : Prop :=
  ∀ i, 134 ≤ secondGap a b m n i ∧ secondGap a b m n i ≤ 753 ∧
       age a b m n i ≤ 940 ∧ oldAge a b m n i ≤ limit

theorem first (a m j : Int) (ha : 124 ≤ a ∧ a < 374) :
    firstGap a m j = a + 250 * ((m+j)%2) := by
  unfold firstGap middle sensor
  omega

theorem upstream (a m : Int) (ha : 124 ≤ a ∧ a < 374) :
    Up a m ↔ a ≤ 196 := by
  constructor
  · intro h
    have worst := h (1-m)
    rw [first _ _ _ ha] at worst
    omega
  · intro ok j
    rw [first _ _ _ ha, first _ _ _ ha]
    omega

theorem selection (a b m n i : Int) (hb : 134 ≤ b ∧ b < 384) :
    selected a b m n i = (n+4*i)/3 ∧
    secondGap a b m n i = b + 250*((n+4*i)%3) := by
  unfold secondGap selected middle last
  omega

theorem ages (a b m n i : Int) (ha : 124 ≤ a ∧ a < 374)
    (hb : 134 ≤ b ∧ b < 384) :
    let r := (n+4*i)%3
    let s := (m+n-r)%2
    age a b m n i = a+b+52+250*(r+s) ∧
    oldAge a b m n i = a+b+52+750+250*(r+1-s) := by
  have gap := first a m (selected a b m n i) ha
  have old := first a m (selected a b m n i - 1) ha
  have sel := selection a b m n i hb
  unfold firstGap at gap old
  unfold secondGap at sel
  dsimp only [age,oldAge]
  have prev : middle a m (selected a b m n i - 1) =
        middle a m (selected a b m n i) - 750 := by unfold middle; omega
  omega

theorem downstream (a b m n limit : Int) (ha : 124 ≤ a ∧ a < 374)
    (hb : 134 ≤ b ∧ b < 384) :
    Down a b m n limit ↔
      b ≤ 253 ∧ (m+n)%2 = 0 ∧ a+b ≤ 388 ∧ a+b+1552 ≤ limit := by
  constructor
  · intro h
    have worst := h (2-n)
    have pick := selection a b m n (2-n) hb
    have bounds := ages a b m n (2-n) ha hb
    dsimp only at bounds
    have r : (n+4*(2-n))%3=2 := by omega
    rw [r] at bounds pick
    omega
  · intro ok i
    have pick := selection a b m n i hb
    have bounds := ages a b m n i ha hb
    dsimp only at bounds
    omega

def Fit (y z limit : Int) : Prop :=
  let a := 124 + (y-164)%250
  let m := (y-164)/250
  let b := 134 + (z-y-134)%250
  let n := (z-y-134)/250
  0 ≤ y ∧ y < 750 ∧ 0 ≤ z ∧ z < 1000 ∧ Up a m ∧ Down a b m n limit

def Box (a b m d limit : Int) : Prop :=
  124 ≤ a ∧ a ≤ 196 ∧ 134 ≤ b ∧ b ≤ 253 ∧ a+b ≤ 388 ∧ a+b+1552 ≤ limit ∧
  0 ≤ m ∧ m < 3 ∧ 0 ≤ d ∧ d < 2

/-- Each admissible coordinate pair has canonical residue parameters. -/
theorem coordinates (y z limit : Int) :
    Fit y z limit ↔
      ∃ a b m d : Int, Box a b m d limit ∧ y = 40+a+250*m ∧ z = 40+a+b+500*d := by
  let a := 124 + (y-164)%250
  let m := (y-164)/250
  let b := 134 + (z-y-134)%250
  let n := (z-y-134)/250
  have ha : 124 ≤ a ∧ a < 374 := by unfold a; omega
  have hb : 134 ≤ b ∧ b < 384 := by unfold b; omega
  have ey : y = 40+a+250*m := by unfold a m; omega
  have ez : z = y+b+250*n := by unfold b n; omega
  change (0 ≤ y ∧ y < 750 ∧ 0 ≤ z ∧ z < 1000 ∧ Up a m ∧ Down a b m n limit) ↔ _
  rw [upstream a m ha, downstream a b m n limit ha hb]
  constructor
  · intro h
    exact ⟨a,b,m,(m+n)/2,by unfold Box; omega,ey,by omega⟩
  · rintro ⟨x,q,r,s,valid,Y,Z⟩
    unfold Box at valid
    omega

theorem unique (a b m d a' b' m' d' limit : Int)
    (one : Box a b m d limit) (two : Box a' b' m' d' limit)
    (y : 40+a+250*m = 40+a'+250*m') (z : 40+a+b+500*d = 40+a'+b'+500*d') :
    a = a' ∧ b = b' ∧ m = m' ∧ d = d' := by
  unfold Box at *
  omega

def width (a limit : Int) : Nat :=
  (min 253 (min (388-a) (limit-1552-a)) - 133).toNat

theorem row (a b m d limit : Int) :
    Box a b m d limit ↔
      0 ≤ a-124 ∧ a-124 < 73 ∧ 0 ≤ b-134 ∧ b-134 < width a limit ∧
      0 ≤ m ∧ m < 3 ∧ 0 ≤ d ∧ d < 2 := by
  unfold Box width
  omega

/-- The same fan release attains both maxima in each admitted class. -/
theorem peaks (a b m d limit : Int) (box : Box a b m d limit) :
    let n := 2*d-m
    let current := a+b+552
    let prior := a+b+1552
    810 ≤ current ∧ prior = current+1000 ∧
    (∀ i, age a b m n i ≤ current ∧ oldAge a b m n i ≤ prior) ∧
    (∃ i, age a b m n i = current ∧ oldAge a b m n i = prior) := by
  unfold Box at box
  have formula := ages a b m (2*d-m)
  dsimp only
  refine ⟨by omega,by omega,?_,?_⟩
  · intro i
    have result := formula i (by omega) (by omega)
    dsimp only at result
    omega
  · let i := 2-(2*d-m)
    refine ⟨i, ?_⟩
    have result := formula i (by omega) (by omega)
    dsimp only [i] at *
    omega

theorem best : Box 124 134 0 0 1850 ∧
    40+(124:Int)+250*0=164 ∧ 40+(124:Int)+134+500*0=298 ∧
    (124:Int)+134+552=810 := by unfold Box; decide

/-- For each a, width counts the allowed b values. Each choice of (a,b)
    leaves three middle positions and two final positions. -/
def count (limit : Int) :=
  3 * 2 * ((List.range 73).map (fun (i : Nat) => width (124+(i : Int)) limit)).sum

theorem reference_count : count 1940 = 41214 := by decide
theorem tighter_count : count 1850 = 5166 := by decide

/-- A dependent product of a range with one finite list per index.
    Keep the indices so that distinct rows cannot share an element. -/
private def rows {α : Type} (n : Nat) (f : Nat → List α) :=
  (List.range n).flatMap fun i => (f i).map (Prod.mk i)

private theorem mem_rows {α : Type} (n i : Nat) (f : Nat → List α) (x : α) :
    (i,x) ∈ rows n f ↔ i < n ∧ x ∈ f i := by
  simp [rows, List.mem_flatMap, List.mem_map]

private theorem disjoint_rows {α : Type} (n : Nat) (f : Nat → List α)
    (h : ∀ i, (f i).Nodup) : (rows n f).Nodup := by
  unfold rows List.Nodup
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun ne eq => ne (Prod.mk.inj eq).2) (h i)
  · apply List.Pairwise.imp _ List.nodup_range
    intro i j ne x hx y hy
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
    exact fun eq => ne (Prod.mk.inj eq).1

private theorem rows_size {α : Type} (n : Nat) (f : Nat → List α) :
    (rows n f).length = ((List.range n).map fun i => (f i).length).sum := by
  simp only [rows, List.length_flatMap, List.length_map]

private abbrev Index := Nat × Nat × Nat × Nat

private def indices (limit : Int) : List Index :=
  rows 3 fun _ => rows 2 fun _ => rows 73 fun i =>
    List.range (width (124+(i : Int)) limit)

private def point : Index → Int × Int
  | (m,d,i,j) =>
    let a := 124 + (i : Int)
    let b := 134 + (j : Int)
    (40+a+250*m, 40+a+b+500*d)

private theorem index_box (limit : Int) (m d i j : Nat) :
    (m,d,i,j) ∈ indices limit ↔ Box (124+i) (134+j) m d limit := by
  rw [row]
  simp only [indices, mem_rows, List.mem_range]
  omega

/-- The finite list contains exactly the schedules with correct selection
    and ages for every integer release, at any integer history budget. -/
theorem counted (limit : Int) :
    ∃ schedules : List (Int × Int), schedules.Nodup ∧
      (∀ y z, (y,z) ∈ schedules ↔ Fit y z limit) ∧ schedules.length = count limit := by
  refine ⟨(indices limit).map point, ?_, ?_, ?_⟩
  · have distinct : (indices limit).Nodup :=
      disjoint_rows _ _ (fun _ => disjoint_rows _ _ (fun _ =>
        disjoint_rows _ _ (fun _ => List.nodup_range)))
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ distinct
    rintro ⟨m,d,i,j⟩ ⟨m',d',i',j'⟩ one two ne eq
    rw [index_box] at one two
    simp only [point, Prod.mk.injEq] at eq
    have same := unique _ _ _ _ _ _ _ _ _ one two eq.1 eq.2
    exact ne (by simp only [Prod.mk.injEq]; omega)
  · intro y z
    rw [List.mem_map, coordinates]
    constructor
    · rintro ⟨⟨m,d,i,j⟩, h, eq⟩
      simp only [point, Prod.mk.injEq] at eq
      exact ⟨_,_,_,_,(index_box _ _ _ _ _).mp h,eq.1.symm,eq.2.symm⟩
    · rintro ⟨a,b,m,d,valid,ey,ez⟩
      have limits := (row _ _ _ _ _).mp valid
      refine ⟨(m.toNat,d.toNat,(a-124).toNat,(b-134).toNat), ?_, ?_⟩
      · rw [index_box, row]
        have e : (124 : Int) + ↑(a-124).toNat = a := by omega
        rw [e]
        omega
      · simp only [point, Prod.mk.injEq]
        omega
  · simp only [List.length_map, indices, rows_size, List.length_range, List.map_const',
               List.sum_replicate_nat, count, Nat.mul_assoc]

theorem exact_results :
    ∃ ref tight : List (Int × Int),
      (ref.Nodup ∧ (∀ y z, (y,z) ∈ ref ↔ Fit y z 1940) ∧ ref.length = 41214) ∧
      (tight.Nodup ∧ (∀ y z, (y,z) ∈ tight ↔ Fit y z 1850) ∧ tight.length = 5166) := by
  obtain ⟨ref,h₁,h₂,h₃⟩ := counted 1940
  obtain ⟨tight,g₁,g₂,g₃⟩ := counted 1850
  exact ⟨ref,tight,⟨h₁,h₂,h₃.trans reference_count⟩,⟨g₁,g₂,g₃.trans tighter_count⟩⟩

#print axioms counted
#print axioms exact_results
#print axioms coordinates
#print axioms unique
#print axioms row
#print axioms peaks
#print axioms best
#print axioms reference_count
#print axioms tighter_count
end ClockwingCooling
