/- An author-supplied theorem over the checked source expansion.
   Append to the output of "clockwing verify programs/channel.cw --lean".
   The source assertions check when a value exists. Here we prove what
   its payload is for every legal argument, including all negative scales. -/
namespace Channel
open ClockwingFront ClockwingContract ClockwingIR ClockwingLower.Logic LibraryProof
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

abbrev Pair := Int × Int

/-- External mathematical specification. The first coordinate encodes
    absence or presence. Int.tdiv rounds toward zero. -/
def ratio (x scale : Int) : Pair :=
  if scale = 0 ∨ (x = -2147483648 ∧ scale = -1) then (0,0) else (1,x.tdiv scale)

def reference (a : Values) : Pair :=
  if a 0 = 0 then ratio (a 4) (a 20)
  else if a 0 = 1 then ratio (a 8) (a 20)
  else if a 0 = 2 then ratio (a 12) (a 20)
  else if a 0 = 3 then ratio (a 16) (a 20)
  else (0,0)

private def calculated (x y : Int) : Pair :=
  let negOne : Int := if y = -1 then 1 else 0
  let ok : Int := min (if y ≠ 0 then 1 else 0)
    (1 - min (if x = -2147483648 then 1 else 0) negOne)
  let value := if negOne = 1 then 0 - max x (-2147483647)
    else if (if y < 0 then (1:Int) else 0) = 1 then truncDiv x (min y (-2))
    else truncDiv x (max y 1)
  (ok,if ok = 1 then value else 0)

private theorem arithmetic (x y : Int) (lower : -2147483648 ≤ x) :
    calculated x y = ratio x y := by
  by_cases zero : y = 0
  · subst y; by_cases e : x = -2147483648 <;> simp [calculated,ratio,Int.min_def,e]
  by_cases neg : y = -1
  · subst y
    by_cases edge : x = -2147483648
    · subst x; decide +kernel
    · have h : max x (-2147483647) = x := by omega
      simp [calculated,ratio,edge,h,Int.tdiv_neg,Int.min_def]
  by_cases sign : y < 0
  · have h : min y (-2) = y := by omega
    by_cases e : x = -2147483648 <;>
      simp [calculated,ratio,sign,neg,zero,h,ClockwingBounds.quotient_eq,Int.min_def,e]
  · have h : max y 1 = y := by omega
    by_cases e : x = -2147483648 <;>
      simp [calculated,ratio,sign,neg,zero,h,ClockwingBounds.quotient_eq,Int.min_def,e]

/-- Collect the address and actual value of every output write in order.
    Literal pooling can move a write without changing its meaning. -/
def writes (vals : Values) (pc : Nat) : List Instr → List (Nat × Int)
  | [] => []
  | .write addr _ _ _ _ _ :: rest => (addr, vals pc) :: writes vals (pc+1) rest
  | _ :: rest => writes vals (pc+1) rest

def output (code : List Instr) (a old : Values) : List (Nat × Int) :=
  writes (actual a old 0 [] code) 0 code

/-- The presence flag must be at offset 0, the payload at offset 1.
    The equality constrains the whole output list, including its length. -/
def returned (p : Pair) : List (Nat × Int) := [(0,p.1),(1,p.2)]

/-- Definitional equality here follows the complete instruction list,
    including selects. A change to a divisor or return register breaks it. -/
theorem quotient (a old : Values) (lower : -2147483648 ≤ a 0) :
    output Definition0.Scan.program a old = returned (ratio (a 0) (a 4)) := by
  change returned (calculated (a 0) (a 4)) = _
  exact congrArg returned (arithmetic _ _ lower)

private def selected (a : Values) : Pair :=
  let key := min (max (a 0) 0) 3
  let present : Int := if a 0 = key then 1 else 0
  let choose (i x other : Int) := if (if key = i then (1:Int) else 0) = 1 then x else other
  let value := choose 3 (a 16) (choose 2 (a 12) (choose 1 (a 8) (a 4)))
  let q := calculated (if present = 1 then value else 0) (a 20)
  (if present = 1 then q.1 else 0,if present = 1 then q.2 else 0)

theorem channel (a old : Values)
    (h0 : -2147483648 ≤ a 4) (h1 : -2147483648 ≤ a 8)
    (h2 : -2147483648 ≤ a 12) (h3 : -2147483648 ≤ a 16) :
    output Definition1.Scan.program a old = returned (reference a) := by
  change returned (selected a) = _
  apply congrArg returned
  by_cases x0 : a 0 = 0
  · simpa [selected,reference,x0] using arithmetic _ (a 20) h0
  by_cases x1 : a 0 = 1
  · simpa [selected,reference,x1] using arithmetic _ (a 20) h1
  by_cases x2 : a 0 = 2
  · simpa [selected,reference,x2] using arithmetic _ (a 20) h2
  by_cases x3 : a 0 = 3
  · simpa [selected,reference,x3] using arithmetic _ (a 20) h3
  have outside : a 0 ≠ min (max (a 0) 0) 3 := by omega
  simp [selected,reference,x0,x1,x2,x3,outside]

theorem exact_source :
    Functions.Checked source ∧
    ∃ (helper main : Image), Functions.units source = some [helper,main] ∧
    helper.header.name = key "quotient" ∧ main.header.name = key "channel" ∧
    (∀ a old, domain a old 0 [] helper.code → output helper.code a old = returned (ratio (a 0) (a 4))) ∧
    (∀ a old, domain a old 0 [] main.code → output main.code a old = returned (reference a)) := by
  refine ⟨verified,_,_,expanded,by decide +kernel,by decide +kernel,?_,?_⟩
  · intro a old pre
    exact quotient a old pre.1.1
  · intro a old pre
    exact channel a old pre.2.1.1 pre.2.2.1.1 pre.2.2.2.1.1 pre.2.2.2.2.1.1

#print axioms quotient
#print axioms channel
#print axioms exact_source
end Channel
