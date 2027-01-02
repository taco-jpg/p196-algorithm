import P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenTwelveEighthPorts
import Lean.PrivateName

/-!
SOURCE_ONLY_UNCOMPILED.
The same q13 / V7-twelve / outer eighth-nine branch is impossible.
A8<=16 from actual source growth contradicts the original three flat cells.
-/
namespace P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenTwelveNineImpossible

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

private theorem twelve_nine_eighth_values
    (G U V gl gr un vh vn : Nat)
    (outer : thirteenFourOriginal[NgCell] G 0 1 9 gl gr)
    (uReverse : 0=(U+un)/10)
    (uGrow : G=(U+1)%10+9)
    (_vBound : V≤18) (vhBit : vh≤1) (_vnBit : vn≤1)
    (vReverse : vh=(V+vn)/10)
    (vGrow : U=(V+1)%10+(12+vh)%10) :
    V=1 ∨ V=6 ∨ V=10 ∨ V=15 := by
  obtain ⟨_gBound,glBit,grBit,gLow,gHigh,gBalance⟩ := outer
  have gCases : G=9 ∨ G=14 := by omega
  have uUpper : U≤9 := by omega
  have uCases : U=4 ∨ U=9 := by
    rcases gCases with nine | fourteen
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  have highCases : vh=0 ∨ vh=1 := by omega
  rcases highCases with zero | one
  · rw [zero] at vGrow vReverse
    change U=(V+1)%10+2 at vGrow
    rcases uCases with four | nine
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
  · rw [one] at vGrow vReverse
    change U=(V+1)%10+3 at vGrow
    rcases uCases with four | nine
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inr (Or.inr (by omega)))

private theorem thirteen_twelve_nine_eighth_contradiction
    (E F A V el er fl fr al ar : Nat)
    (first : thirteenFourOriginal[NgCell] E 0 1 V el er)
    (second : thirteenFourOriginal[NgCell] F 0 1 E fl fr)
    (third : thirteenFourOriginal[NgCell] A 1 1 F al ar)
    (choices : V=1 ∨ V=6 ∨ V=10 ∨ V=15)
    (aUpper : A≤16) : False := by
  obtain ⟨_eBound,elBit,erBit,eLow,eHigh,eBalance⟩ := first
  obtain ⟨_fBound,flBit,frBit,fLow,fHigh,fBalance⟩ := second
  obtain ⟨_aBound,alBit,arBit,aLow,aHigh,aBalance⟩ := third
  rcases choices with one | six | ten | fifteen <;> omega

theorem supplied_nonfull_B_high_fifth_thirteen_twelve_nine_impossible
    (t L m J b j : Nat) (d e f g u v e6 e7 e8 e9 : Nat → Nat)
    (sixth : NonfullBSixthHistory t L m d e f g u v)
    (earlier : LowOneLargeZeroBitHighReflectedEarlier (t-5) (L-2) J b j
      (DecimalDigits.carry (columnSum v (L-2)) (L-2-4)) v e6 e7 e8 e9)
    (largeRow : columnSum e9 J 1=12) (bOne : b=1) (jZero : j=0)
    (kOne : DecimalDigits.carry (columnSum v (L-2)) (L-2-4)=1)
    (thirteen : columnSum e9 J 6=13) (twelve : columnSum v (L-2) 7=12)
    (nine : columnSum f L 8=9) : False := by
  have sourcePorts := supplied_nonfull_B_high_fifth_thirteen_twelve_eighth_source_ports
    t L m J b j d e f g u v e6 e7 e8 e9
    sixth earlier largeRow bOne jZero kOne thirteen twelve
  obtain ⟨_eFive,_fTwo,_aTen,eLow8,eHigh8,fLow8,fHigh8,aLow8,aHigh8,
    _qChoices,aUpper⟩ := sourcePorts
  have common := supplied_nonfull_B_high_fifth_seventh_forward_history
    t L m J b j d e f g u v e6 e7 e8 e9
    sixth earlier largeRow bOne jZero kOne
  obtain ⟨_prior,_tail,uSevenNine,_gSevenFour,_fSevenNine,_uHigh7,
    uHigh8,uLow8,gLow8,gHigh8,vCases,_gapSix,wide,
    _n,_z,_length,_member,_word,_following⟩ := common
  have vLow8 : DecimalDigits.carry (columnSum v (L-2)) 8=1 := by
    rcases vCases with low | high
    · omega
    · exact high.2.2
  have terminal := earlier.previous.previous
  have low := terminal.previous.previous.previous.previous
  have rows := low.previous
  have fifth := sixth.previous.previous
  have fourth := fifth.previous.previous
  have original := fourth.previous.1
  let qe := columnSum e6 (L-2)
  let qf := columnSum e7 (L-2)
  let qa := columnSum e8 (L-2)
  let qv := columnSum v (L-2)
  let qu := columnSum u (L-1)
  let qg := columnSum g L
  have adE : Admissible (L-2) qe := canonical_admissible _ _ _ rows.first
  have adF : Admissible (L-2) qf := canonical_admissible _ _ _ rows.second
  have adA : Admissible (L-2) qa := canonical_admissible _ _ _ rows.third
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
  rw [vLow8,twelve] at vGrow8
  have vChoices := twelve_nine_eighth_values
    (qg 8) (qu 8) (qv 8)
    (DecimalDigits.carry qg 9) (DecimalDigits.carry qg (L-9))
    (DecimalDigits.carry qu (L-1-9))
    (DecimalDigits.carry qv (L-2-8)) (DecimalDigits.carry qv (L-2-9))
    outer8 uReverse8 uGrow8 (adV.2.2.1 8 (by omega))
    (carry_bounded qv (L-2) adV.2.2.1 (L-2-8) (by omega))
    (carry_bounded qv (L-2) adV.2.2.1 (L-2-9) (by omega))
    vReverse8 vGrow8
  have first8 := thirteenFourOriginal[ng_cell] qe (L-2) 8 0 1 (qv 8)
    adE (by omega) rows.first_mode eLow8 eHigh8
    (rows.first_columns 8 (by omega))
  have second8 := thirteenFourOriginal[ng_cell] qf (L-2) 8 0 1 (qe 8)
    adF (by omega) rows.second_mode fLow8 fHigh8
    (rows.second_columns 8 (by omega))
  have third8 := thirteenFourOriginal[ng_cell] qa (L-2) 8 1 1 (qf 8)
    adA (by omega) rows.third_mode aLow8 aHigh8
    (rows.third_columns 8 (by omega))
  exact thirteen_twelve_nine_eighth_contradiction
    (qe 8) (qf 8) (qa 8) (qv 8)
    (DecimalDigits.carry qe 9) (DecimalDigits.carry qe (L-2-9))
    (DecimalDigits.carry qf 9) (DecimalDigits.carry qf (L-2-9))
    (DecimalDigits.carry qa 9) (DecimalDigits.carry qa (L-2-9))
    first8 second8 third8 vChoices aUpper

#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenTwelveNineImpossible.supplied_nonfull_B_high_fifth_thirteen_twelve_nine_impossible

end P196.Actual196NongrowthAdjacency.NonfullBHighFifthThirteenTwelveNineImpossible
