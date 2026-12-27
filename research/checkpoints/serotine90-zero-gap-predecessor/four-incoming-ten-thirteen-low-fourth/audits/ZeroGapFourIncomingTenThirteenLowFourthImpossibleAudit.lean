import P196.Actual196NongrowthAdjacency.ZeroGapFourIncomingTenThirteenLowFourthImpossible

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapFourIncomingTenThirteenLowFourthImpossible

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example
    (w v u q t : Nat → Nat) (W V U Q T b : Nat)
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
    (hT : 7 ≤ T) (hb : b ≤ 1)
    (h0 : t 0 = 10) (h1 : t 1 = 13)
    (h2 : t 2 = 6 + 9*b) (h3 : t 3 ≤ 16) : False := by
  exact four_incoming_ten_thirteen_low_fourth_impossible
    w v u q t W V U Q T b
    hw hv hu hq hWV hVU hUQ hQT hwv hvu huq hqt
    hT hb h0 h1 h2 h3

#print axioms P196.Actual196NongrowthAdjacency.ZeroGapFourIncomingTenThirteenLowFourthImpossible.four_incoming_ten_thirteen_low_fourth_impossible
