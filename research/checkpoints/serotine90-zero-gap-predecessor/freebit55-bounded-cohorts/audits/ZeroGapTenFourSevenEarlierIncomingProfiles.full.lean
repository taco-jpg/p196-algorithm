import P196.Actual196NongrowthAdjacency.ZeroGapTenFourSevenEarlierIncomingProfiles

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapNongrowingTenFourSevenIncomingProfile
open P196.Actual196NongrowthAdjacency.ZeroGapTenFourSevenEarlierIncomingProfiles

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

example
    (u t : Nat → Nat) (U T a b : Nat)
    (hu : Admissible U u)
    (hWidth : nextWidth u U = T)
    (hEdge : ∀ i, i < T → nextColumns u U i = t i)
    (ha : a ≤ 1) (hb : b ≤ 1)
    (h0 : t 0 = 10)
    (h1 : t 1 = 4+9*a)
    (h2 : t 2 = 7+9*b)
    (h3 : t 3 = 4)
    (h4 : t 4 = 9) :
    5 ≤ U ∧ 5 ≤ T ∧
    ((carry u U = 0 ∧ U = T ∧ NongrowingTenFourSevenProfile u U a b) ∨
     (carry u U = 1 ∧ U+1 = T ∧ GrowingTenFourSevenFiveCellProfile u U a b)) := by
  exact P196.Actual196NongrowthAdjacency.ZeroGapTenFourSevenEarlierIncomingProfiles.ten_four_seven_earlier_incoming_profiles
    u t U T a b hu hWidth hEdge ha hb h0 h1 h2 h3 h4

#print axioms P196.Actual196NongrowthAdjacency.ZeroGapTenFourSevenEarlierIncomingProfiles.ten_four_seven_earlier_incoming_profiles
