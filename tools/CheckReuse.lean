/- Refute inadmissible transfers by kernel reduction with the original
   source reader. No compiled Clockwing executable is involved. -/
import GroupReview
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 50000
set_option Elab.async false
namespace ReuseTests
open ClockwingFront ClockwingFront.Functions ClockwingReuse ClockwingReview.Group

-- These fixtures use ASCII.
def bytes (s : String) := s.toList.map Char.toNat
def base := "fn f(x:u8)->u8 { return x; }"
def left := bytes base
def right := bytes ("// a second file\n" ++ base ++ " fn g(x:u8)->u8 { return f(x); }")
def other := bytes "fn f(x:u8)->u8 { return 0; }"
def entry := bytes (base ++ " entry f deadline 100us fallback 0;")
def readImages (s : List Nat) := (units s).getD []
def length := ((Scan.tokens .blank [] left).getD []).length
def linkedAt (l r : List Nat) (n k : Nat) (rows : List Nat) :=
  check l r (readImages l) (readImages r) n k rows

theorem accepted : linkedAt left right length 1 [0] = true := by decide +kernel

theorem wrong_prefix :
    (linkedAt left right (length-1) 1 [0] ||
     linkedAt left right (length+1) 1 [0] ||
     linkedAt left right length 2 [0] ||
     linkedAt left right length 1 [1] ||
     linkedAt left right length 1 [] ||
     linkedAt left other length 1 [0]) = false := by decide +kernel

-- Identical input strings cannot justify a substituted expansion.
theorem wrong_image :
    check left left (readImages left) (readImages other) length 1 [0] = false ∧
    sameAt (readImages entry) (readImages entry) 1 0 = false ∧
    (readImages entry).length = 1 ∧ (readImages other).length = 1 := by decide +kernel

def sourceDoc : ClockwingReview.Group.Document := ⟨left,none,readImages left,0,0,0,[]⟩
def targetDoc : ClockwingReview.Group.Document := ⟨right,none,readImages right,0,length,1,[0]⟩

theorem order_and_coverage :
    agrees [] [sourceDoc,targetDoc] = true ∧
    (work [sourceDoc,targetDoc]).length = 2 ∧
    agrees [] [targetDoc,sourceDoc] = false ∧
    agrees [] [sourceDoc,{targetDoc with donor := 1}] = false ∧
    agrees [] [sourceDoc,{targetDoc with rows := [0,1]}] = false ∧
    agrees [] [sourceDoc,{targetDoc with images := readImages left}] = false ∧
    agrees [] [sourceDoc,{targetDoc with project := some ([],[])}] = false := by decide +kernel

#print axioms accepted
#print axioms wrong_prefix
#print axioms wrong_image
#print axioms order_and_coverage
end ReuseTests
