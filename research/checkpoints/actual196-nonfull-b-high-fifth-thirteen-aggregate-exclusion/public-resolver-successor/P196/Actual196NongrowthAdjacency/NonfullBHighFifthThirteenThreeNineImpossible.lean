import P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeOneImpossible
import P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeSixImpossible
import P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeTenImpossible
import P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeFifteenImpossible
import P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenTwelveNineImpossible
import Lean.PrivateName

/-!
SOURCE_ONLY_UNCOMPILED.
Compose the four actual V8 exclusions for q13/V7three/f8nine.
Reuse the existing original outer-cell classification after a derived shift.
-/
namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeNineImpossible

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

macro "threeNineTwelve[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenTwelveNineImpossible
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenTwelveNineImpossible
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

theorem supplied_nonfull_B_high_fifth_thirteen_three_nine_impossible
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1)
    (thirteen : columnSum e9 J 6=13) (three : columnSum v (L-2) 7=3)
    (nine : columnSum f L 8=9) : False := by
  have common := supplied_nonfull_B_high_fifth_seventh_forward_history
    t L m J b j d e f g u v e6 e7 e8 e9
    sixth earlier largeRow bOne jZero kOne
  obtain ⟨_prior,_tail,uSevenNine,_gSevenFour,_fSevenNine,_uHigh7,
    uHigh8,uLow8,gLow8,gHigh8,vCases,_gapSix,wide,
    _n,_z,_length,_member,_word,_following⟩ := common
  have vLow8 : DecimalDigits.carry (columnSum v (L-2)) 8=0 := by
    rcases vCases with low | high
    · exact low.2.2
    · omega
  have fifth := sixth.previous.previous
  have fourth := fifth.previous.previous
  have original := fourth.previous.1
  let qv := columnSum v (L-2)
  let qu := columnSum u (L-1)
  let qg := columnSum g L
  have adV : Admissible (L-2) qv := canonical_admissible _ _ _ original.fifth
  have adU : Admissible (L-1) qu := canonical_admissible _ _ _ original.fourth
  have adG : Admissible L qg := canonical_admissible _ _ _ original.third
  have outer8 := thirteenFourOriginal[ng_cell] qg L 8 0 1 9
    adG (by omega) original.third_mode gLow8 gHigh8
    ((original.third_columns 8 (by omega)).trans nine)
  have uReverse8 := (folded_carry_transition qu (L-1) 8
    (by omega) adU.2.2.2.1).2
  rw [uHigh8,show L-1-1-8=L-1-9 by omega] at uReverse8
  have vReverse8 := (folded_carry_transition qv (L-2) 8
    (by omega) adV.2.2.2.1).2
  rw [show L-2-1-8=L-2-9 by omega] at vReverse8
  have uGrow8 := thirteenFourGrowing[growing_row]
    (L-1) L qu qg adU (by omega) original.fourth_mode
    original.fourth_columns 8 (by omega) (by omega)
  change qg 8=(qu 8+DecimalDigits.carry qu 8)%10+
    (qu 7+DecimalDigits.carry qu (L-1-8))%10 at uGrow8
  rw [uLow8,uSevenNine,uHigh8] at uGrow8
  change qg 8=(qu 8+1)%10+9 at uGrow8
  have vGrow8 := thirteenFourGrowing[growing_row]
    (L-2) (L-1) qv qu adV (by omega) original.fifth_mode
    original.fifth_columns 8 (by omega) (by omega)
  change qu 8=(qv 8+DecimalDigits.carry qv 8)%10+
    (qv 7+DecimalDigits.carry qv (L-2-8))%10 at vGrow8
  rw [vLow8,three] at vGrow8
  have vBound8 := adV.2.2.1 8 (by omega)
  have vhBit8 := carry_bounded qv (L-2) adV.2.2.1 (L-2-8) (by omega)
  have vGrowAdjusted : qu 8=(qv 8+1)%10+
      (12+DecimalDigits.carry qv (L-2-8))%10 := by
    have uBound8 : qu 8≤9 := by omega
    have highCases : DecimalDigits.carry qv (L-2-8)=0 ∨
        DecimalDigits.carry qv (L-2-8)=1 := by omega
    rcases highCases with zero | one
    · rw [zero] at vGrow8 ⊢
      change qu 8=(qv 8+1)%10+2
      change qu 8=qv 8%10+3 at vGrow8
      omega
    · rw [one] at vGrow8 ⊢
      change qu 8=(qv 8+1)%10+3
      change qu 8=qv 8%10+4 at vGrow8
      omega
  have vChoices := threeNineTwelve[twelve_nine_eighth_values]
    (qg 8) (qu 8) (qv 8)
    (DecimalDigits.carry qg 9) (DecimalDigits.carry qg (L-9))
    (DecimalDigits.carry qu (L-1-9))
    (DecimalDigits.carry qv (L-2-8)) (DecimalDigits.carry qv (L-2-9))
    outer8 uReverse8 uGrow8 (adV.2.2.1 8 (by omega))
    (carry_bounded qv (L-2) adV.2.2.1 (L-2-8) (by omega))
    (carry_bounded qv (L-2) adV.2.2.1 (L-2-9) (by omega))
    vReverse8 vGrowAdjusted
  rcases vChoices with one | six | ten | fifteen
  · exact supplied_nonfull_B_high_fifth_thirteen_three_one_impossible
      t L m J b j d e f g u v e6 e7 e8 e9
      sixth earlier largeRow bOne jZero kOne thirteen three one
  · exact supplied_nonfull_B_high_fifth_thirteen_three_six_impossible
      t L m J b j d e f g u v e6 e7 e8 e9
      sixth earlier largeRow bOne jZero kOne thirteen three six
  · exact supplied_nonfull_B_high_fifth_thirteen_three_ten_impossible
      t L m J b j d e f g u v e6 e7 e8 e9
      sixth earlier largeRow bOne jZero kOne thirteen three ten
  · exact supplied_nonfull_B_high_fifth_thirteen_three_fifteen_impossible
      t L m J b j d e f g u v e6 e7 e8 e9
      sixth earlier largeRow bOne jZero kOne thirteen three fifteen

#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeNineImpossible.supplied_nonfull_B_high_fifth_thirteen_three_nine_impossible

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenThreeNineImpossible
