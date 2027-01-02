namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthNineTail.FullAudit

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow
open P196.Actual196NongrowthAdjacency.NonfullBSixthCoupling
open P196.Actual196NongrowthAdjacency.NonfullBSeventhCoupling
open P196.Actual196NongrowthAdjacency.NonfullBLowOneFifthAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLowOneLargeEighteenAncestry
open P196.Actual196NongrowthAdjacency.NonfullBLargeZeroBitHighReflected
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthNonNeutralSixth
open P196.Actual196NongrowthAdjacency.NonfullBLowFifthNineTail

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

open P196.Actual196NongrowthAdjacency.NonfullBHighFifthSeventhForwardHistory

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1)
    (nine : columnSum f L 8=9) :
    NonfullBSixthHistory t L m d e f g u v ∧
    LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9 ∧
    7≤m ∧ 23≤L ∧
    ∃ n z, m=n+7 ∧
      z ∈ ZeroGapBSecond.language n ZeroGapBSecond.State.s10 ∧
      wordPrefix (columnSum f L) (m+4)=2::17::14::9::9::9::9::9::9::z ∧
      ((columnSum f L 9=4 ∧ (columnSum f L 10=4 ∨ columnSum f L 10=7)) ∨
        (columnSum f L 9=7 ∧ columnSum f L 10=2) ∨ columnSum f L 9=9) := by
  exact P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthNineTail.supplied_nonfull_B_high_fifth_eighth_nine_tail t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier largeRow bOne jZero kOne nine

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthNineTail.supplied_nonfull_B_high_fifth_eighth_nine_tail
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthNineTail.supplied_nonfull_B_high_fifth_eighth_nine_tail

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthNineTail.FullAudit
