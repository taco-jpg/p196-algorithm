import P196.Direct196Nongrowth.NongrowingReflectedZeroOneOneHighExit
import P196.Direct196Nongrowth.GrowingSeventeenNineFutureObstruction
import P196.Direct196Nongrowth.GrowingElevenTwoSevenHighPrefix

/-! UNPROVED WORK IN PROGRESS. This file only defines the exact finite
relation and the proposed obligation. It asserts no theorem and contains
no axiom, sorry, native execution, occurrence or realizability claim.
The later proof will reuse local17/core9/prefix7. -/
set_option autoImplicit false
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
open Direct196Nongrowth
namespace P196.Direct196Nongrowth.GrowingSeventeenFourthProfiles

def FourthProfiles (u v r g e ua va ra gn gb : Nat) : Prop :=
  [u,v,r,g,e,ua,va,ra,gn,gb] = [7,15,10,1,9,0,0,1,0,0] ∨
  [u,v,r,g,e,ua,va,ra,gn,gb] = [7,15,11,2,10,0,1,0,0,0] ∨
  [u,v,r,g,e,ua,va,ra,gn,gb] = [7,15,11,3,11,0,1,1,0,0] ∨
  [u,v,r,g,e,ua,va,ra,gn,gb] = [7,16,13,6,14,1,1,0,0,0] ∨
  [u,v,r,g,e,ua,va,ra,gn,gb] = [7,16,13,7,15,1,1,1,0,0] ∨
  [u,v,r,g,e,ua,va,ra,gn,gb] = [8,17,14,8,16,0,0,0,0,0] ∨
  [u,v,r,g,e,ua,va,ra,gn,gb] = [8,17,15,10,9,0,1,0,1,1] ∨
  [u,v,r,g,e,ua,va,ra,gn,gb] = [8,17,15,11,10,0,1,1,1,1] ∨
  [u,v,r,g,e,ua,va,ra,gn,gb] = [8,18,16,12,11,1,0,0,1,1] ∨
  [u,v,r,g,e,ua,va,ra,gn,gb] = [8,18,17,15,14,1,1,1,1,1]

def GrowingSeventeenFourthObligation : Prop :=
  ∀ (u v r : Nat → Nat) (L : Nat)
    (hu : Admissible L u) (hv : Admissible L v) (hr : Admissible L r)
    (hRoom : 4 < L)
    (hUNg : carry u L = 0) (hVNg : carry v L = 0) (hRNg : carry r L = 0)
    (hUV : v 4 = nextColumns u L 4) (hVR : r 4 = nextColumns v L 4)
    (hLow : carry u 4 = 1 ∧ carry v 4 = 0 ∧ carry r 4 = 0)
    (hReflected : carry u (L - 4) = 0 ∧ carry v (L - 4) = 1 ∧ carry r (L - 4) = 1)
    (hGrowG : carry (nextColumns r L) L = 1)
    (hPrefixG : nextColumns r L 0 = 11 ∧ nextColumns r L 1 = 2 ∧
      nextColumns r L 2 = 7 ∧ nextColumns r L 3 = 17)
    (hGuard : DoubleLowGuard (nextColumns (nextColumns r L) L 4)
      (carry (nextColumns (nextColumns r L) L) 4 +
        carry (nextColumns (nextColumns r L) L) ((L + 1) - 5))
      (carry (nextColumns (nextColumns (nextColumns r L) L) (L + 1)) 4 +
        carry (nextColumns (nextColumns (nextColumns r L) L) (L + 1)) ((L + 1) - 5))),
    carry u 5 = 0 ∧ carry v 5 = 1 ∧ carry r 5 = 1 ∧
    carry (nextColumns r L) 4 = 1 ∧
    carry (nextColumns r L) (L - 3) = 1 ∧
    carry (nextColumns (nextColumns r L) L) 4 = 1 ∧
    nextColumns (nextColumns r L) L 4 +
      10 * (carry (nextColumns r L) 5 + 1) =
        nextColumns r L 4 + 18 + carry (nextColumns r L) (L - 4) ∧
    FourthProfiles (u 4) (v 4) (r 4) (nextColumns r L 4)
      (nextColumns (nextColumns r L) L 4)
      (carry u (L - 5)) (carry v (L - 5)) (carry r (L - 5))
      (carry (nextColumns r L) 5) (carry (nextColumns r L) (L - 4))

end P196.Direct196Nongrowth.GrowingSeventeenFourthProfiles
