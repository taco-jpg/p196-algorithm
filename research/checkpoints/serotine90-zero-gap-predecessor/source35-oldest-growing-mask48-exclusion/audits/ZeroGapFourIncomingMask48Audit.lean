import P196.Actual196NongrowthAdjacency.ZeroGapFourIncomingTenFourSixSixFourSixteenSeventeenImpossible

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example
    (v : Nat → Nat) (V : Nat)
    (hv : Admissible V v) (hV : 7 ≤ V)
    (h0 : nextColumns v V 0 = 1)
    (h1 : nextColumns v V 1 = 5)
    (h2 : nextColumns v V 2 = 10)
    (h3 : nextColumns v V 3 = 10)
    (h4 : nextColumns v V 4 = 5)
    (h5 : nextColumns v V 5 = 1) :
    nextColumns v V 6 ≤ 10 := by
  exact @P196.Actual196NongrowthAdjacency.ZeroGapFourIncomingTenFourSixSixFourSixteenSeventeenImpossible.one_five_ten_ten_five_one_seventh_le_ten v V hv hV h0 h1 h2 h3 h4 h5

example
    (w v u q t : Nat → Nat) (W V U Q T : Nat)
    (hw : Admissible W w) (hv : Admissible V v)
    (hu : Admissible U u) (hq : Admissible Q q)
    (hWV : nextWidth w W = V)
    (hVU : nextWidth v V = U)
    (hUQ : nextWidth u U = Q)
    (hQT : nextWidth q Q = T)
    (hwv : ∀ i, i < V → nextColumns w W i = v i)
    (hvu : ∀ i, i < U → nextColumns v V i = u i)
    (huq : ∀ i, i < Q → nextColumns u U i = q i)
    (hqt : ∀ i, i < T → nextColumns q Q i = t i)
    (hT : 8 ≤ T)
    (hHead : [t 0,t 1,t 2,t 3,t 4,t 5,t 6] = [10,4,6,6,4,16,17]) :
    False := by
  exact @P196.Actual196NongrowthAdjacency.ZeroGapFourIncomingTenFourSixSixFourSixteenSeventeenImpossible.four_incoming_mask48_impossible w v u q t W V U Q T hw hv hu hq hWV hVU hUQ hQT hwv hvu huq hqt hT hHead

#print axioms P196.Actual196NongrowthAdjacency.ZeroGapFourIncomingTenFourSixSixFourSixteenSeventeenImpossible.one_five_ten_ten_five_one_seventh_le_ten
#print axioms P196.Actual196NongrowthAdjacency.ZeroGapFourIncomingTenFourSixSixFourSixteenSeventeenImpossible.four_incoming_mask48_impossible
