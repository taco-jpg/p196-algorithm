import P196.Actual196NongrowthAdjacency.ZeroGapFourIncomingTenFourFifteenBitsZero

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false

example
    (w v u q t : Nat → Nat) (W V U Q T c d : Nat)
    (hw : Admissible W w) (hv : Admissible V v)
    (hu : Admissible U u) (hq : Admissible Q q)
    (hWV : nextWidth w W = V) (hVU : nextWidth v V = U)
    (hUQ : nextWidth u U = Q) (hQT : nextWidth q Q = T)
    (hwv : ∀ i, i < V → nextColumns w W i = v i)
    (hvu : ∀ i, i < U → nextColumns v V i = u i)
    (huq : ∀ i, i < Q → nextColumns u U i = q i)
    (hqt : ∀ i, i < T → nextColumns q Q i = t i)
    (hT : 6 ≤ T) (hc : c ≤ 1) (hd : d ≤ 1)
    (h0 : t 0 = 10) (h1 : t 1 = 4) (h2 : t 2 = 15)
    (h3 : t 3 = 6+9*c) (h4 : t 4 = 4+9*d) :
    c = 0 ∧ d = 0 := by
  exact @P196.Actual196NongrowthAdjacency.ZeroGapFourIncomingTenFourFifteenBitsZero.four_incoming_ten_four_fifteen_bits_zero
    w v u q t W V U Q T c d hw hv hu hq hWV hVU hUQ hQT hwv hvu huq hqt hT hc hd h0 h1 h2 h3 h4

#print axioms P196.Actual196NongrowthAdjacency.ZeroGapFourIncomingTenFourFifteenBitsZero.four_incoming_ten_four_fifteen_bits_zero
