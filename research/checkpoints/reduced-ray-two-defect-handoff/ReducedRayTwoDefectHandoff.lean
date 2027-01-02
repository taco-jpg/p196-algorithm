import Std
namespace ReducedRayTwoDefectHandoff
set_option autoImplicit false
set_option warningAsError true

/-- Ordinary decimal local normalization. The second component is the
carry after the entire list, and the first consists of literal digits. -/
def normalize : List Nat → Nat → List Nat × Nat
  | [], c => ([], c)
  | a::as, c =>
    let z := a+c
    let tail := normalize as (z/10)
    (z%10::tail.1, tail.2)

/-- Outgoing carry at each ordinary column, in the processing direction. -/
def carryBits : List Nat → Nat → List Nat
  | [], _ => []
  | a::as,c => let k := (a+c)/10; k::carryBits as k

theorem normalize_append (xs ys : List Nat) (c : Nat) :
    normalize (xs++ys) c =
      ((normalize xs c).1 ++ (normalize ys (normalize xs c).2).1,
       (normalize ys (normalize xs c).2).2) := by
  induction xs generalizing c with
  | nil => rfl
  | cons a as ih => simp [normalize, ih]

theorem carryBits_append (xs ys : List Nat) (c : Nat) :
    carryBits (xs++ys) c =
      carryBits xs c ++ carryBits ys (normalize xs c).2 := by
  induction xs generalizing c with
  | nil => rfl
  | cons a as ih => simp [carryBits, normalize, ih]

theorem low_reset (a c : Nat) (ha : a≤8) (hc : c≤1) :
    (a+c)/10=0 := by omega

theorem high_reset (a c : Nat) (ha : 10≤a) (hb : a≤18) (hc : c≤1) :
    (a+c)/10=1 := by omega

def adjacent (xs : List Nat) : List Nat :=
  List.zipWith (·+·) xs xs.tail

/-- lo and hi are the two physical halves in the same folded order.
Multiplication by 11 adds adjacent input digits, and the high stream
normalizes in the opposite direction. -/
def paired (lo hi : List Nat) (ml mh : Nat) : List Nat :=
  List.zipWith (·+·)
    (normalize (adjacent lo) ml).1
    (normalize (adjacent hi.reverse) mh).1.reverse

/-- Reduced low and high reflected symbols, using actual outgoing carries
from opposite processing directions. -/
def reductions (q : List Nat) (al ah : Nat) : List Nat × List Nat :=
  (List.zipWith (fun x c => x-9*c) q (carryBits q.reverse ah).reverse,
   List.zipWith (fun x c => x-9*c) q (carryBits q al))

def window (lo hi : List Nat) (ml mh al ah : Nat) :
    List Nat × (List Nat × List Nat) × (Nat × Nat × Nat × Nat) :=
  let q := paired lo hi ml mh
  (q, reductions q al ah,
    ((normalize (adjacent lo) ml).2,
     (normalize (adjacent hi.reverse) mh).2,
     (normalize q al).2,
     (normalize q.reverse ah).2))

/-- Two opposite reduced defects are born from the matched centered wall. -/
theorem siteA_birth :
    window [8,8,8,2,2,5,2,2,8,8,8]
      [8,8,8,2,2,5,2,2,8,8,8] 1 1 1 1 =
    ([14,14,1,9,14,14,9,1,14,14],
     ([5,5,1,0,5,5,9,1,5,5],
      [5,5,1,9,5,5,0,1,5,5]),
     (1,1,1,1)) := by decide

/-- At the same site both defects genuinely annihilate. -/
theorem siteA_annihilate :
    window [5,5,5,1,0,5,5,9,1,5,5,5]
      [5,5,5,1,9,5,5,0,1,5,5,5] 1 1 0 0 =
    ([2,1,14,2,10,0,10,2,14,1,2],
     ([2,1,5,2,1,0,1,2,5,1,2],
      [2,1,5,2,1,0,1,2,5,1,2]),
     (1,1,0,0)) := by decide

/-- The separate preimage packet converts its local scalar/alternating
stocks into the same matched 8 stock, with a wall ready for birth. -/
theorem siteB_prepare :
    window [2,2,2,6,9,6,0,1,0,4,0,4,0]
      [2,2,2,6,9,6,0,1,0,4,0,4,0] 0 0 0 0 =
    ([8,8,17,11,11,13,2,2,8,8,8,8],
     ([8,8,8,2,2,4,2,2,8,8,8,8],
      [8,8,8,2,2,4,2,2,8,8,8,8]),
     (0,0,0,0)) := by decide

/-- At the same macro when site A annihilates, this new opposite pair is
born at site B. -/
theorem siteB_birth :
    window [8,8,8,2,2,4,2,2,8,8,8]
      [8,8,8,2,2,4,2,2,8,8,8] 1 1 1 1 =
    ([14,14,1,9,12,12,9,1,14,14],
     ([5,5,1,0,3,3,9,1,5,5],
      [5,5,1,9,3,3,0,1,5,5]),
     (1,1,1,1)) := by decide

#print axioms normalize_append
#print axioms carryBits_append
#print axioms low_reset
#print axioms high_reset
#print axioms siteA_birth
#print axioms siteA_annihilate
#print axioms siteB_prepare
#print axioms siteB_birth
end ReducedRayTwoDefectHandoff
