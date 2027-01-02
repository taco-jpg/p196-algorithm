import P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeNineImpossible
import P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenSevenImpossible

/-!
SOURCE_ONLY_UNCOMPILED.
Compose every q6thirteen high-fifth subcase from the SAME original histories.
The public theorem adds only q6thirteen to the original22 arguments.
-/
namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenImpossible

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

theorem supplied_nonfull_B_high_fifth_thirteen_impossible
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1)
    (thirteen : columnSum e9 J 6=13) : False := by
  have reduced := supplied_nonfull_B_high_fifth_eighth_seven_or_nine
    t L m J b j d e f g u v e6 e7 e8 e9
    sixth earlier largeRow bOne jZero kOne
  rcases reduced.2 with seven | nine
  · exact supplied_nonfull_B_high_fifth_thirteen_seven_impossible
      t L m J b j d e f g u v e6 e7 e8 e9
      sixth earlier largeRow bOne jZero kOne seven thirteen
  · have common := reduced.1.1
    obtain ⟨_prior,_tail,_uSevenNine,_gSevenFour,_fSevenNine,_uHigh7,
      _uHigh8,_uLow8,_gLow8,_gHigh8,vCases,_gapSix,_wide,
      _n,_z,_length,_member,_word,_following⟩ := common
    rcases vCases with low | high
    · exact supplied_nonfull_B_high_fifth_thirteen_three_nine_impossible
        t L m J b j d e f g u v e6 e7 e8 e9
        sixth earlier largeRow bOne jZero kOne thirteen low.1 nine
    · exact supplied_nonfull_B_high_fifth_thirteen_twelve_nine_impossible
        t L m J b j d e f g u v e6 e7 e8 e9
        sixth earlier largeRow bOne jZero kOne thirteen high.1 nine

#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenImpossible.supplied_nonfull_B_high_fifth_thirteen_impossible

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenImpossible
