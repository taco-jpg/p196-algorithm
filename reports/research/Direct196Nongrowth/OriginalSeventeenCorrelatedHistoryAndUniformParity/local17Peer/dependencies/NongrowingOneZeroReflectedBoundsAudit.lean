import P196.Direct196Nongrowth.NongrowingOneZeroReflectedBounds

open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

set_option autoImplicit false
set_option Elab.async false

example
    (u v r : Nat → Nat) (L i : Nat)
    (hu : Admissible L u) (hv : Admissible L v) (hr : Admissible L r)
    (hi : i < L)
    (hUNg : carry u L = 0) (hVNg : carry v L = 0)
    (hUV : v i = nextColumns u L i) (hVR : r i = nextColumns v L i)
    (hLow : carry u i = 1 ∧ carry v i = 0 ∧ carry r i = 0)
    (hReflected :
      (carry u (L - i) = 0 ∧ carry v (L - i) = 1) ∨
      (carry u (L - i) = 1 ∧ carry v (L - i) = 0 ∧ carry r (L - i) = 0)) :
    4 ≤ u i ∧ u i ≤ 11 ∧
    ((carry u (L - i) = 0 ∧ carry v (L - i) = 1 ∧
        u i ≤ 9 ∧ 9 ≤ v i ∧
        v i + 10 * carry u (i + 1) =
          2 * u i + 1 + carry u (L - (i + 1)) ∧
        r i + 10 * (carry v (i + 1) + 1) =
          2 * v i + carry v (L - (i + 1)) ∧
        (u i = 9 →
          carry u (L - (i + 1)) = 0 ∧ carry u (i + 1) = 1 ∧
          v i = 9 ∧ carry v (L - (i + 1)) = 1 ∧ carry v (i + 1) = 0 ∧
          r i = 9 ∧ carry r (i + 1) = 0 ∧
          carry r (L - i) = carry r (L - (i + 1)))) ∨
      (carry u (L - i) = 1 ∧ carry v (L - i) = 0 ∧ carry r (L - i) = 0 ∧
        9 ≤ u i ∧ v i ≤ 4 ∧ r i ≤ 9 ∧
        carry u (i + 1) = 1 ∧ carry v (i + 1) = 0 ∧ carry r (i + 1) = 0 ∧
        v i + 20 = 2 * u i + 1 + carry u (L - (i + 1)) ∧
        r i = 2 * v i + carry v (L - (i + 1)) ∧
        r i + carry r (L - (i + 1)) ≤ 9)) := by
  exact P196.Direct196Nongrowth.NongrowingOneZeroReflectedBounds.nongrowing_one_zero_reflected_bounds u v r L i hu hv hr hi hUNg hVNg hUV hVR hLow hReflected

#print axioms P196.Direct196Nongrowth.NongrowingOneZeroReflectedBounds.nongrowing_one_zero_reflected_bounds
