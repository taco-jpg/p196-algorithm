namespace NonfullBHighFifthThirteenImpossibleAudit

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
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenTwelveEighthPorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeOneImpossible
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeSixImpossible
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeTenImpossible
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeFifteenImpossible
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenTwelveNineImpossible
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeNineImpossible
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenSevenImpossible
open P196.Actual196NongrowthAdjacency.NonfullBHighFifthEighthFourImpossible

example
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1)
    (thirteen : columnSum e9 J 6=13) : False :=
  P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenImpossible.supplied_nonfull_B_high_fifth_thirteen_impossible t L m J b j d e f g u v e6 e7 e8 e9 sixth earlier largeRow bOne jZero kOne thirteen

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenImpossible.supplied_nonfull_B_high_fifth_thirteen_impossible
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenImpossible.supplied_nonfull_B_high_fifth_thirteen_impossible

end NonfullBHighFifthThirteenImpossibleAudit
