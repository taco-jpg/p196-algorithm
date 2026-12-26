import P196.Actual196NongrowthAdjacency.ZeroGapFreeBitTenFourSevenSixthEighteenIncoming

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapNongrowingTenFourSevenIncomingProfile
open P196.Actual196NongrowthAdjacency.ZeroGapFreeBitTenFourSevenSixthEighteenIncoming

set_option autoImplicit false

example
    (u t : Nat → Nat) (U T a b : Nat)
    (hu : Admissible U u)
    (hWidth : nextWidth u U = T)
    (hEdge : ∀ i, i < T → nextColumns u U i = t i)
    (ha : a ≤ 1) (hb : b ≤ 1)
    (hT : 7 ≤ T)
    (h0 : t 0 = 10)
    (h1 : t 1 = 4 + 9 * a)
    (h2 : t 2 = 7 + 9 * b)
    (h3 : t 3 = 4)
    (h4 : t 4 = 9)
    (h5 : t 5 = 18) :
    7 ≤ U ∧ U = T ∧ carry u U = 0 ∧
      NongrowingTenFourSevenProfile u U a b :=
  free_bit_sixth_eighteen_forces_nongrowing_predecessor
    u t U T a b hu hWidth hEdge ha hb hT h0 h1 h2 h3 h4 h5

#print axioms P196.Actual196NongrowthAdjacency.ZeroGapFreeBitTenFourSevenSixthEighteenIncoming.free_bit_sixth_eighteen_forces_nongrowing_predecessor
