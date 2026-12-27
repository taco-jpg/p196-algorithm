import P196.Actual196NongrowthAdjacency.ZeroGapFourIncomingTenFourSixFifteenThirteenSixthBitZero

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false

example
    (w v u q t : Nat → Nat) (W V U Q T e : Nat)
    (hw : Admissible W w) (hv : Admissible V v)
    (hu : Admissible U u) (hq : Admissible Q q)
    (hWV : nextWidth w W = V) (hVU : nextWidth v V = U)
    (hUQ : nextWidth u U = Q) (hQT : nextWidth q Q = T)
    (hwv : ∀ i, i < V → nextColumns w W i = v i)
    (hvu : ∀ i, i < U → nextColumns v V i = u i)
    (huq : ∀ i, i < Q → nextColumns u U i = q i)
    (hqt : ∀ i, i < T → nextColumns q Q i = t i)
    (hT : 7 ≤ T) (he : e ≤ 1)
    (h0 : t 0 = 10) (h1 : t 1 = 4) (h2 : t 2 = 6)
    (h3 : t 3 = 15) (h4 : t 4 = 13) (h5 : t 5 = 7+9*e) :
    e = 0 := by
  exact @P196.Actual196NongrowthAdjacency.ZeroGapFourIncomingTenFourSixFifteenThirteenSixthBitZero.four_incoming_ten_four_six_fifteen_thirteen_sixth_bit_zero
    w v u q t W V U Q T e hw hv hu hq hWV hVU hUQ hQT hwv hvu huq hqt hT he h0 h1 h2 h3 h4 h5

#print axioms P196.Actual196NongrowthAdjacency.ZeroGapFourIncomingTenFourSixFifteenThirteenSixthBitZero.four_incoming_ten_four_six_fifteen_thirteen_sixth_bit_zero
