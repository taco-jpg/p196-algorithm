import P196.Actual196NongrowthAdjacency.ZeroGapFourIncomingTenFourSixSixFourSixteenEightClock

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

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
    (hHead : [t 0,t 1,t 2,t 3,t 4,t 5,t 6] = [10,4,6,6,4,16,8]) :
    carry q Q = 1 := by
  exact @P196.Actual196NongrowthAdjacency.ZeroGapFourIncomingTenFourSixSixFourSixteenEightClock.four_incoming_mask16_first_growing w v u q t W V U Q T hw hv hu hq hWV hVU hUQ hQT hwv hvu huq hqt hT hHead

#print axioms P196.Actual196NongrowthAdjacency.ZeroGapFourIncomingTenFourSixSixFourSixteenEightClock.four_incoming_mask16_first_growing
