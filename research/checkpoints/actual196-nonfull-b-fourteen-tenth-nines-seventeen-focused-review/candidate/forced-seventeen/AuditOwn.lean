namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenForcedSeventeen.FullAudit

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open P196.Actual196NongrowthAdjacency.NonfullBSixthCoupling
open P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling
open P196.Actual196NongrowthAdjacency.NonfullBLowOneFifthAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLowOneLargeEighteenAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLargeZeroBitHighReflected
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenThreeImpossible
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourProfile
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthSeventhForwardHistory
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthNineTail
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenNinthHistory
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenTenthPrefixes

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

open P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenTenthNines
open P196.Actual196NongrowthAdjacency.NonfullBFourteenEightZeroTenthActualAncestry

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (history : FourteenTwelveTenNinthHistory t L m J b j d e f g u v e6 e7 e8 e9) :
    (FourteenTwelveTenNinthHistory t L m J b j d e f g u v e6 e7 e8 e9 ∧
    columnSum f L 9=9 ∧ columnSum f L 10=9 ∧
    ((columnSum u (L-1) 10=9 ∧ columnSum g L 10=9 ∧
        DecimalDigits.carry (columnSum u (L-1)) (L-1-11)=1 ∧
        DecimalDigits.carry (columnSum g L) 11=1 ∧
        DecimalDigits.carry (columnSum g L) (L-11)=0) ∨
      (columnSum u (L-1) 10=14 ∧ columnSum g L 10=4 ∧
        DecimalDigits.carry (columnSum g L) 11=0 ∧
        DecimalDigits.carry (columnSum g L) (L-11)=0)) ∧
    9≤m ∧ 27≤L ∧
    ∃ n z, m=n+9 ∧
      z ∈ ZeroGapBSecond.language n ZeroGapBSecond.State.s10 ∧
      wordPrefix (columnSum f L) (m+4)=2::17::14::9::9::9::9::9::9::9::9::z ∧
      ((columnSum f L 11=4 ∧ (columnSum f L 12=4 ∨ columnSum f L 12=7)) ∨
        (columnSum f L 11=7 ∧ columnSum f L 12=2) ∨ columnSum f L 11=9)) ∧
    columnSum e9 J 7=17 ∧
    ((columnSum e9 J 8=0 ∧
        (columnSum e9 J 9=3 ∨ columnSum e9 J 9=4 ∨
          columnSum e9 J 9=12 ∨ columnSum e9 J 9=13)) ∨
      (columnSum e9 J 8=9 ∧
        (columnSum e9 J 9=12 ∨ columnSum e9 J 9=13))) ∧
    wordPrefix (columnSum e9 J) 10=
      [10,12,18,11,17,17,14,17,columnSum e9 J 8,columnSum e9 J 9] := by
  exact P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenForcedSeventeen.refine_supplied_fourteen_twelve_ten_forced_seventeen t L m J b j d e f g u v e6 e7 e8 e9 history

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenForcedSeventeen.refine_supplied_fourteen_twelve_ten_forced_seventeen
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenForcedSeventeen.refine_supplied_fourteen_twelve_ten_forced_seventeen

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenTwelveTenForcedSeventeen.FullAudit
