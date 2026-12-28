import P196.Direct196Nongrowth.GrowingSixteenFourthProfiles
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Direct196Nongrowth.GrowingSixteenFourthProfiles
set_option autoImplicit false
set_option Elab.async false

example
    (u v r : Nat → Nat) (L : Nat)
    (hu : Admissible L u) (hv : Admissible L v) (hr : Admissible L r)
    (hRoom : 4 < L)
    (hUNg : carry u L = 0) (hVNg : carry v L = 0) (hRNg : carry r L = 0)
    (hUV : v 4 = nextColumns u L 4) (hVR : r 4 = nextColumns v L 4)
    (hLow : carry u 4 = 1 ∧ carry v 4 = 0 ∧ carry r 4 = 0)
    (hReflected : carry u (L - 4) = 0 ∧ carry v (L - 4) = 1 ∧ carry r (L - 4) = 0)
    (hGrowG : carry (nextColumns r L) L = 1)
    (hPrefixG : nextColumns r L 0 = 11 ∧ nextColumns r L 1 = 2 ∧
      nextColumns r L 2 = 7 ∧ nextColumns r L 3 = 16)
    (hHigh : 14 ≤ nextColumns (nextColumns r L) L 4) :
    carry (nextColumns r L) 4 = 1 ∧
    carry (nextColumns r L) (L - 3) = 1 ∧
    nextColumns (nextColumns r L) L 4 +
      10 * (carry (nextColumns r L) 5 + 1) =
        nextColumns r L 4 + 17 + carry (nextColumns r L) (L - 4) ∧
    FourthProfiles (u 4) (v 4) (r 4) (nextColumns r L 4)
      (nextColumns (nextColumns r L) L 4)
      (carry u (L - 5)) (carry v (L - 5)) (carry r (L - 5))
      (carry (nextColumns r L) 5) (carry (nextColumns r L) (L - 4))
      (carry u 5) (carry v 5) (carry r 5) := by
  exact growing_sixteen_fourth_profiles u v r L hu hv hr hRoom hUNg hVNg hRNg hUV hVR hLow hReflected hGrowG hPrefixG hHigh

#print axioms P196.Direct196Nongrowth.GrowingSixteenFourthProfiles.growing_sixteen_fourth_profiles
