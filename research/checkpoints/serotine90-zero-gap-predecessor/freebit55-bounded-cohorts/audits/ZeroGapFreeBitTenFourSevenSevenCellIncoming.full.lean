import P196.Actual196NongrowthAdjacency.ZeroGapFreeBitTenFourSevenSevenCellIncoming

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapNongrowingTenFourSevenIncomingProfile
open P196.Actual196NongrowthAdjacency.ZeroGapFreeBitTenFourSevenSevenCellIncoming

set_option autoImplicit false

example
    (u t : Nat → Nat) (U T a b : Nat)
    (hu : Admissible U u)
    (hWidth : nextWidth u U = T)
    (hEdge : ∀ i, i < T → nextColumns u U i = t i)
    (ha : a ≤ 1) (hb : b ≤ 1)
    (hT : 7 ≤ T)
    (h0 : t 0 = 10)
    (h1 : t 1 = 4+9*a)
    (h2 : t 2 = 7+9*b)
    (h3 : t 3 = 4) (h4 : t 4 = 9) (h5 : t 5 = 18)
    (h6 : t 6 = 9) :
    (7 ≤ U ∧ U = T ∧ carry u U = 0 ∧
      NongrowingTenFourSevenProfile u U a b) ∧
    FreeBitEarlierSevenCellProfile u U a b := by
  exact P196.Actual196NongrowthAdjacency.ZeroGapFreeBitTenFourSevenSevenCellIncoming.free_bit_seventh_nine_six_predecessor_profiles
    u t U T a b hu hWidth hEdge ha hb hT h0 h1 h2 h3 h4 h5 h6

#print axioms P196.Actual196NongrowthAdjacency.ZeroGapFreeBitTenFourSevenSevenCellIncoming.free_bit_seventh_nine_six_predecessor_profiles
