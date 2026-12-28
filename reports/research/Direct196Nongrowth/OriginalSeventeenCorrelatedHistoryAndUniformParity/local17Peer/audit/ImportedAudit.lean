import P196.Direct196Nongrowth.NongrowingReflectedZeroOneOneHighExit
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false

example (u v r : Nat → Nat) (L i : Nat)
    (hu : Admissible L u) (hv : Admissible L v) (hr : Admissible L r)
    (hi : i < L)
    (hUNg : carry u L = 0) (hVNg : carry v L = 0) (hRNg : carry r L = 0)
    (hUV : v i = nextColumns u L i) (hVR : r i = nextColumns v L i)
    (hLow : carry u i = 1 ∧ carry v i = 0 ∧ carry r i = 0)
    (hReflected : carry u (L - i) = 0 ∧ carry v (L - i) = 1 ∧ carry r (L - i) = 1)
    (hNotNine : nextColumns r L i ≠ 9) :
    7 ≤ u i ∧ u i ≤ 8 ∧ 15 ≤ v i ∧ 10 ≤ r i ∧
    carry u (i + 1) = 0 ∧ carry v (i + 1) = 1 ∧ carry r (i + 1) = 1 ∧
    v i = 2 * u i + 1 + carry u (L - (i + 1)) ∧
    r i + 20 = 2 * v i + carry v (L - (i + 1)) ∧
    nextColumns r L i + 20 = 2 * r i + carry r (L - (i + 1)) := by
  exact P196.Direct196Nongrowth.NongrowingReflectedZeroOneOneHighExit.nongrowing_reflected_zero_one_one_high_exit u v r L i hu hv hr hi hUNg hVNg hRNg hUV hVR hLow hReflected hNotNine

#print axioms P196.Direct196Nongrowth.NongrowingReflectedZeroOneOneHighExit.nongrowing_reflected_zero_one_one_high_exit
