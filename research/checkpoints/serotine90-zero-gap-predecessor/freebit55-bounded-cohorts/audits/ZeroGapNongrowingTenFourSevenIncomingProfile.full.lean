import P196.Actual196NongrowthAdjacency.ZeroGapNongrowingTenFourSevenIncomingProfile

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapNongrowingTenFourSevenIncomingProfile

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

example
    (u t : Nat → Nat) (U T a b : Nat)
    (hu : Admissible U u)
    (hWidth : nextWidth u U = T)
    (hEdge : ∀ i, i < T → nextColumns u U i = t i)
    (hNG : carry u U = 0)
    (ha : a ≤ 1) (hb : b ≤ 1)
    (h0 : t 0 = 10)
    (h1 : t 1 = 4+9*a)
    (h2 : t 2 = 7+9*b)
    (h3 : t 3 = 4)
    (h4 : t 4 = 9) :
    5 ≤ U ∧ 5 ≤ T ∧ U = T ∧ NongrowingTenFourSevenProfile u U a b := by
  exact P196.Actual196NongrowthAdjacency.ZeroGapNongrowingTenFourSevenIncomingProfile.nongrowing_ten_four_seven_incoming_profile
    u t U T a b hu hWidth hEdge hNG ha hb h0 h1 h2 h3 h4

#print axioms P196.Actual196NongrowthAdjacency.ZeroGapNongrowingTenFourSevenIncomingProfile.nongrowing_ten_four_seven_incoming_profile
