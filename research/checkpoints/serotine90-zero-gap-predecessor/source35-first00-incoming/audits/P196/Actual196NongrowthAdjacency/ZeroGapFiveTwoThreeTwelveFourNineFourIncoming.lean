import P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoThreeTwelveFourNineFourIncoming

open DecimalDigits FoldedDecimal

example
    (u t : Nat → Nat) (U T : Nat)
    (hu : Admissible U u)
    (hWidth : nextWidth u U = T)
    (hEdge : ∀ i, i < T → nextColumns u U i = t i)
    (hT : 7 ≤ T)
    (hHead : [t 0,t 1,t 2,t 3,t 4,t 5,t 6] = [5,2,3,12,4,9,4]) :
    7 ≤ U ∧ U = T ∧ carry u U = 0 ∧
      [u 0,u 1,u 2,u 3,u 4,u 5,u 6] = [2,11,1,6,2,4,12] ∧
      [carry u 0,carry u 1,carry u 2,carry u 3,
        carry u 4,carry u 5,carry u 6,carry u 7] = [0,0,1,0,0,0,0,1] ∧
      [carry u U,carry u (U-1),carry u (U-2),carry u (U-3),
        carry u (U-4),carry u (U-5),carry u (U-6),carry u (U-7)] =
        [0,1,0,0,0,0,1,0] := by
  exact @P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoThreeTwelveFourNineFourIncoming.five_two_three_twelve_four_nine_four_incoming_profile
    u t U T hu hWidth hEdge hT hHead

#print axioms P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoThreeTwelveFourNineFourIncoming.five_two_three_twelve_four_nine_four_incoming_profile
