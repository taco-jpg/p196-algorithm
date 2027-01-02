import P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenThreeOneHistory

/-! SOURCE_ONLY_UNCOMPILED. Earlier actual growing/flat rows constrain the
surviving source-three/one branch, with the complete previous history first. -/
namespace P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenThreeOneEarlierHistory

open DecimalDigits FoldedDecimal SevenColumnProjection
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory
open P196.Actual196NongrowthAdjacency.FreshFourteenSmallFourthPorts
open P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenThreeOneHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

theorem supplied_zero_seventeen_three_one_earlier
    (b s r W : Nat)
    (ports : FreshFourteenSmallFourthPortsData b s r W)
    (zero : ActualColumns b 3=0)
    (seventeen : ActualColumns r 3=17)
    (three : ActualColumns r 4=3)
    (one : ActualColumns r 5=1) :
    ((FreshFourteenSmallFourthPortsData b s r W ∧
      6≤ActualWidth b ∧
      carry (ActualColumns (b+1)) (ActualWidth s-4)=1 ∧
      carry (ActualColumns (s+1)) (ActualWidth r-4)=1 ∧
      carry (ActualColumns (s+2)) (ActualWidth r-4)=1 ∧
      carry (ActualColumns (s+3)) (ActualWidth r-4)=0 ∧
      ActualColumns (b+1) 4=9 ∧
      ActualColumns s 4=9 ∧
      (ActualColumns b 4=9 ∨ ActualColumns b 4=18) ∧
      (ActualColumns b 4=9 →
        carry (ActualColumns b) (ActualWidth b-4)=0 ∧
        carry (ActualColumns b) (ActualWidth b-5)=0) ∧
      (ActualColumns b 4=18 →
        carry (ActualColumns b) (ActualWidth b-4)=1) ∧
      (wordPrefix (ActualColumns b) 5=[14,3,11,0,9] ∨
        wordPrefix (ActualColumns b) 5=[14,3,11,0,18]) ∧
      ActualColumns (s+1) 4≤15 ∧
      ActualColumns (s+2) 4≤11 ∧
      ActualColumns (s+3) 4≤4 ∧
      ActualColumns r 4≤9) ∧
    (ActualColumns s 4=9 ∧ ActualColumns (s+1) 4=15 ∧
      ActualColumns (s+2) 4=10 ∧ ActualColumns (s+3) 4=1 ∧
      carry (ActualColumns s) (ActualWidth s-4)=1 ∧
      carry (ActualColumns s) (ActualWidth s-5)=1 ∧
      carry (ActualColumns (s+1)) (ActualWidth r-5)=0 ∧
      carry (ActualColumns (s+2)) (ActualWidth r-5)=0 ∧
      carry (ActualColumns (s+3)) (ActualWidth r-5)=1 ∧
      ActualColumns s 5=11 ∧ ActualColumns (s+1) 5=1 ∧
      ActualColumns (s+2) 5=4 ∧ ActualColumns (s+3) 5=10 ∧
      carry (ActualColumns (s+1)) (ActualWidth r-6)=1 ∧
      carry (ActualColumns (s+2)) (ActualWidth r-6)=1 ∧
      carry (ActualColumns (s+3)) (ActualWidth r-6)=1 ∧
      ActualColumns (s+1) 6=9 ∧ ActualColumns (s+2) 6=9 ∧
      ActualColumns (s+3) 6=9 ∧ ActualColumns r 6=0)) ∧
    11≤ActualWidth b ∧
    (ActualColumns b 5=6 ∨ ActualColumns b 5=15) ∧
    (ActualColumns b 6=7 ∨ ActualColumns b 6=16) ∧
    ActualColumns (b+1) 5=15 ∧ ActualColumns (b+1) 6=13 ∧
    carry (ActualColumns (b+1)) (ActualWidth s-6)=1 ∧
    carry (ActualColumns (b+1)) (ActualWidth s-7)=0 ∧
    ActualColumns s 6=7 ∧ carry (ActualColumns s) (ActualWidth s-6)=0 ∧
    carry (ActualColumns (s+1)) (ActualWidth r-7)=1 ∧
    carry (ActualColumns (s+2)) (ActualWidth r-7)=1 ∧
    carry (ActualColumns (s+3)) (ActualWidth r-7)=1 := by
  have kept := supplied_zero_seventeen_three_one_seventh
    b s r W ports zero seventeen three one
  refine ⟨kept,?_⟩
  obtain ⟨_ports,bRoomSix,eHigh4,_vHigh4,_xHigh4,_yHigh4,eFour,uFour,
    bFourChoice,_bNineCuts,_bEighteenCut,_sourceFive,
    _vBound,_xBound,_yBound,_rBound⟩ := kept.1
  obtain ⟨_uFour,vFour,xFour,yFour,_uHigh4,uHigh5,_vHigh5,_xHigh5,_yHigh5,
    uFive,vFive,xFive,yFive,vHigh6,xHigh6,yHigh6,vSix,xSix,ySix,sourceSix⟩ := kept.2
  have history := ports.1.1.2.1
  have cells := ports.1.1.2.2.1
  obtain ⟨sourceTime,_bHead,_eHead,bGrowing,eFlat,_sourceWidth⟩ := ports.1.1.1.1
  obtain ⟨time,_uHead,_vHead,_xHead,_yHead,_rHead,
    uGrowing,_vFlat,_xFlat,_yFlat,_vHigh,_xHigh,_yHigh,_width⟩ :=
    ports.1.1.1.2.1.1
  have sourceWidth := cells.sourceWidth
  have nextWidth := cells.nextWidth
  obtain ⟨_atTen,_sourceHigh,sourceLowFour,_middleFourth,
    middleLowFour,_middleHigh,_currentFourth,_vThird,_terminalThird,
    zeroPorts,_one,_two,_three,_four⟩ := ports.2 (by omega)
  obtain ⟨uThird,_vThirdZero,_xThird,_xHigh,_yThird,_yHigh,
    nine,_rFourth⟩ := zeroPorts zero
  have rAd := history.2.1 r (by omega)
  have rRoom : 8≤ActualWidth r := by omega
  have rRoomThirteen : 13≤ActualWidth r := by
    apply Classical.byContradiction
    intro short
    have shortCases : ActualWidth r=8 ∨ ActualWidth r=9 ∨ ActualWidth r=10 ∨
        ActualWidth r=11 ∨ ActualWidth r=12 := by omega
    rcases shortCases with h | h | h | h | h
    · have mirror := rAd.2.2.2.1 3 (by omega)
      rw [h] at mirror
      change ActualColumns r 3=ActualColumns r 4 at mirror
      omega
    · have mirror := rAd.2.2.2.1 2 (by omega)
      rw [h] at mirror
      change ActualColumns r 2=ActualColumns r 6 at mirror
      omega
    · have mirror := rAd.2.2.2.1 3 (by omega)
      rw [h] at mirror
      change ActualColumns r 3=ActualColumns r 6 at mirror
      omega
    · have mirror := rAd.2.2.2.1 4 (by omega)
      rw [h] at mirror
      change ActualColumns r 4=ActualColumns r 6 at mirror
      omega
    · have mirror := rAd.2.2.2.1 5 (by omega)
      rw [h] at mirror
      change ActualColumns r 5=ActualColumns r 6 at mirror
      omega
  have bRoom : 11≤ActualWidth b := by omega
  have bAd := history.2.1 b (by omega)
  have eAd := history.2.1 (b+1) (by omega)
  have uAd := history.2.1 s (by omega)
  have vAd := history.2.1 (s+1) (by omega)
  have xAd := history.2.1 (s+2) (by omega)
  have yAd := history.2.1 (s+3) (by omega)
  rw [cells.middleWidth] at eAd
  rw [cells.vWidth] at vAd
  rw [cells.xWidth] at xAd
  rw [cells.yWidth] at yAd
  change carry (ActualColumns b) (ActualWidth b)=1 at bGrowing
  change carry (ActualColumns (b+1)) (ActualWidth (b+1))=0 at eFlat
  rw [cells.middleWidth] at eFlat
  change carry (ActualColumns s) (ActualWidth s)=1 at uGrowing
  have bMap := history.2.2.1 b (by omega)
  have eMap := history.2.2.1 (b+1) (by omega)
  have uMap := history.2.2.1 s (by omega)
  have uTime : (b+1)+1=s := by omega
  have beFive : nextColumns (ActualColumns b) (ActualWidth b) 5=
      ActualColumns (b+1) 5 :=
    (bMap.2 5 (by rw [cells.middleWidth]; omega)).symm
  have beSix : nextColumns (ActualColumns b) (ActualWidth b) 6=
      ActualColumns (b+1) 6 :=
    (bMap.2 6 (by rw [cells.middleWidth]; omega)).symm
  have euFive := eMap.2 5 (by rw [uTime]; omega)
  have euSix := eMap.2 6 (by rw [uTime]; omega)
  rw [uTime,cells.middleWidth] at euFive euSix
  have uvSix : nextColumns (ActualColumns s) (ActualWidth s) 6=
      ActualColumns (s+1) 6 :=
    (uMap.2 6 (by rw [cells.vWidth]; omega)).symm
  have eCutFour : ActualWidth s-1-4=ActualWidth s-5 := by omega
  have eCutFive : ActualWidth s-1-5=ActualWidth s-6 := by omega
  have eCutSix : ActualWidth s-1-6=ActualWidth s-7 := by omega
  have bCutFour : ActualWidth b-1-4=ActualWidth b-5 := by omega
  have bCutFive : ActualWidth b-1-5=ActualWidth b-6 := by omega
  have bCutSix : ActualWidth b-1-6=ActualWidth b-7 := by omega
  have eLow5 : carry (ActualColumns (b+1)) 5=0 := by
    simpa only [eFour,middleLowFour] using
      (folded_carry_transition (ActualColumns (b+1)) (ActualWidth s)
        4 (by omega) eAd.2.2.2.1).1
  have eBit5 := carry_bounded (ActualColumns (b+1)) (ActualWidth s)
    eAd.2.2.1 (ActualWidth s-5) (by omega)
  have eReverseFour := (folded_carry_transition
    (ActualColumns (b+1)) (ActualWidth s) 4 (by omega) eAd.2.2.2.1).2
  rw [eCutFour,eHigh4,eFour] at eReverseFour
  have eHigh5 : carry (ActualColumns (b+1)) (ActualWidth s-5)=1 := by omega
  have eBit6 := carry_bounded (ActualColumns (b+1)) (ActualWidth s)
    eAd.2.2.1 (ActualWidth s-6) (by omega)
  have eBit7 := carry_bounded (ActualColumns (b+1)) (ActualWidth s)
    eAd.2.2.1 (ActualWidth s-7) (by omega)
  have eBound5 := eAd.2.2.1 5 (by omega)
  have eReverseFive := (folded_carry_transition
    (ActualColumns (b+1)) (ActualWidth s) 5 (by omega) eAd.2.2.2.1).2
  rw [eCutFive,eHigh5] at eReverseFive
  have eEmissionFive := folded_emission_no_overflow
    (ActualColumns (b+1)) (ActualWidth s) 5 (by omega) eAd.2.2.2.1 eFlat
  rw [←euFive,eCutFive,eLow5,uFive] at eEmissionFive
  have eFifth : ActualColumns (b+1) 5=15 ∧
      carry (ActualColumns (b+1)) (ActualWidth s-6)=1 := by omega
  obtain ⟨eFive,eHigh6⟩ := eFifth
  have eLow6 : carry (ActualColumns (b+1)) 6=1 := by
    simpa only [eFive,eLow5] using
      (folded_carry_transition (ActualColumns (b+1)) (ActualWidth s)
        5 (by omega) eAd.2.2.2.1).1
  have uThree : ActualColumns s 3=5 := by omega
  have uLow4 : carry (ActualColumns s) 4=0 := by
    simpa only [uThree,cells.currentOrdinaryThree] using cells.currentCuts.ordinary
  have uLow5 : carry (ActualColumns s) 5=0 := by
    simpa only [uFour,uLow4] using
      (folded_carry_transition (ActualColumns s) (ActualWidth s)
        4 (by omega) uAd.2.2.2.1).1
  have uLow6 : carry (ActualColumns s) 6=1 := by
    simpa only [uFive,uLow5] using
      (folded_carry_transition (ActualColumns s) (ActualWidth s)
        5 (by omega) uAd.2.2.2.1).1
  have uBit6 := carry_bounded (ActualColumns s) (ActualWidth s)
    uAd.2.2.1 (ActualWidth s-6) (by omega)
  have uBit7 := carry_bounded (ActualColumns s) (ActualWidth s)
    uAd.2.2.1 (ActualWidth s-7) (by omega)
  have uBound6 := uAd.2.2.1 6 (by omega)
  have uReverseSix := (folded_carry_transition
    (ActualColumns s) (ActualWidth s) 6 (by omega) uAd.2.2.2.1).2
  rw [eCutSix] at uReverseSix
  have uDelaySix := folded_delay_update
    (ActualColumns s) (ActualWidth s) 5 (by omega) uAd.2.2.2.1
  rw [eCutFive,uFive] at uDelaySix
  have uEmissionSix := folded_emission_overflow
    (ActualColumns s) (ActualWidth s) 6 (by omega) uGrowing
  rw [uvSix,uLow6,uDelaySix,vSix] at uEmissionSix
  have uShapes :
      (ActualColumns s 6=7 ∧ carry (ActualColumns s) (ActualWidth s-6)=0) ∨
      (ActualColumns s 6=16 ∧ carry (ActualColumns s) (ActualWidth s-6)=1) := by omega
  have eBound6 := eAd.2.2.1 6 (by omega)
  have eReverseSix := (folded_carry_transition
    (ActualColumns (b+1)) (ActualWidth s) 6 (by omega) eAd.2.2.2.1).2
  rw [eCutSix,eHigh6] at eReverseSix
  have eEmissionSix := folded_emission_no_overflow
    (ActualColumns (b+1)) (ActualWidth s) 6 (by omega) eAd.2.2.2.1 eFlat
  rw [←euSix,eCutSix,eLow6] at eEmissionSix
  have eShapes :
      (ActualColumns (b+1) 6=13 ∧
        carry (ActualColumns (b+1)) (ActualWidth s-7)=0 ∧
        ActualColumns s 6=7 ∧ carry (ActualColumns s) (ActualWidth s-6)=0) ∨
      (ActualColumns (b+1) 6=17 ∧
        carry (ActualColumns (b+1)) (ActualWidth s-7)=1 ∧
        ActualColumns s 6=16 ∧ carry (ActualColumns s) (ActualWidth s-6)=1) := by
    rcases uShapes with small | large
    · left
      omega
    · right
      omega
  have bLow5 : carry (ActualColumns b) 5=ActualColumns b 4/10 := by
    change (ActualColumns b 4+carry (ActualColumns b) 4)/10=ActualColumns b 4/10
    rw [sourceLowFour,Nat.add_zero]
  have bBound5 := bAd.2.2.1 5 (by omega)
  have bBit5 := carry_bounded (ActualColumns b) (ActualWidth b)
    bAd.2.2.1 (ActualWidth b-5) (by omega)
  have bBit6 := carry_bounded (ActualColumns b) (ActualWidth b)
    bAd.2.2.1 (ActualWidth b-6) (by omega)
  have bBit7 := carry_bounded (ActualColumns b) (ActualWidth b)
    bAd.2.2.1 (ActualWidth b-7) (by omega)
  have bReverseFive := (folded_carry_transition
    (ActualColumns b) (ActualWidth b) 5 (by omega) bAd.2.2.2.1).2
  rw [bCutFive] at bReverseFive
  have bDelayFive := folded_delay_update
    (ActualColumns b) (ActualWidth b) 4 (by omega) bAd.2.2.2.1
  rw [bCutFour] at bDelayFive
  have bEmissionFive := folded_emission_overflow
    (ActualColumns b) (ActualWidth b) 5 (by omega) bGrowing
  rw [beFive,bLow5,bDelayFive,eFive] at bEmissionFive
  have bFifth : ActualColumns b 5=6 ∨ ActualColumns b 5=15 := by
    rcases bFourChoice with nine | eighteen
    · rw [nine] at bEmissionFive
      omega
    · rw [eighteen] at bEmissionFive
      omega
  have bDelaySix := folded_delay_update
    (ActualColumns b) (ActualWidth b) 5 (by omega) bAd.2.2.2.1
  rw [bCutFive] at bDelaySix
  have delayedBound :
      extended (ActualColumns b) (ActualWidth b) (ActualWidth b-6)≤7 := by
    rw [bDelaySix]
    rcases bFifth with six | fifteen
    · rw [six]
      omega
    · rw [fifteen]
      omega
  have bEmissionSix := folded_emission_overflow
    (ActualColumns b) (ActualWidth b) 6 (by omega) bGrowing
  rw [beSix] at bEmissionSix
  have eUpper : ActualColumns (b+1) 6≤16 := by
    have remainderBound := Nat.mod_lt
      (ActualColumns b 6+carry (ActualColumns b) 6) (by decide : 0<10)
    omega
  have eSmall :
      ActualColumns (b+1) 6=13 ∧
      carry (ActualColumns (b+1)) (ActualWidth s-7)=0 ∧
      ActualColumns s 6=7 ∧ carry (ActualColumns s) (ActualWidth s-6)=0 := by
    rcases eShapes with small | large
    · exact small
    · omega
  obtain ⟨eSix,eHigh7,uSix,uHigh6⟩ := eSmall
  have bLow5Bit := carry_bounded (ActualColumns b) (ActualWidth b)
    bAd.2.2.1 5 (by omega)
  have bLow6 : carry (ActualColumns b) 6=ActualColumns b 5/10 := by
    change (ActualColumns b 5+carry (ActualColumns b) 5)/10=ActualColumns b 5/10
    rcases bFifth with six | fifteen
    · rw [six]
      omega
    · rw [fifteen]
      omega
  have bBound6 := bAd.2.2.1 6 (by omega)
  have bReverseSix := (folded_carry_transition
    (ActualColumns b) (ActualWidth b) 6 (by omega) bAd.2.2.2.1).2
  rw [bCutSix] at bReverseSix
  rw [bDelaySix,eSix,bLow6] at bEmissionSix
  have bSixth : ActualColumns b 6=7 ∨ ActualColumns b 6=16 := by
    rcases bFifth with six | fifteen
    · rw [six] at bEmissionSix
      omega
    · rw [fifteen] at bEmissionSix
      omega
  have nCutSix : ActualWidth r-1-6=ActualWidth r-7 := by omega
  have vBit7 := carry_bounded (ActualColumns (s+1)) (ActualWidth r)
    vAd.2.2.1 (ActualWidth r-7) (by omega)
  have xBit7 := carry_bounded (ActualColumns (s+2)) (ActualWidth r)
    xAd.2.2.1 (ActualWidth r-7) (by omega)
  have yBit7 := carry_bounded (ActualColumns (s+3)) (ActualWidth r)
    yAd.2.2.1 (ActualWidth r-7) (by omega)
  have vReverseSix := (folded_carry_transition
    (ActualColumns (s+1)) (ActualWidth r) 6 (by omega) vAd.2.2.2.1).2
  rw [nCutSix,vHigh6,vSix] at vReverseSix
  have xReverseSix := (folded_carry_transition
    (ActualColumns (s+2)) (ActualWidth r) 6 (by omega) xAd.2.2.2.1).2
  rw [nCutSix,xHigh6,xSix] at xReverseSix
  have yReverseSix := (folded_carry_transition
    (ActualColumns (s+3)) (ActualWidth r) 6 (by omega) yAd.2.2.2.1).2
  rw [nCutSix,yHigh6,ySix] at yReverseSix
  have vHigh7 : carry (ActualColumns (s+1)) (ActualWidth r-7)=1 := by omega
  have xHigh7 : carry (ActualColumns (s+2)) (ActualWidth r-7)=1 := by omega
  have yHigh7 : carry (ActualColumns (s+3)) (ActualWidth r-7)=1 := by omega
  exact ⟨bRoom,bFifth,bSixth,eFive,eSix,eHigh6,eHigh7,uSix,uHigh6,vHigh7,xHigh7,yHigh7⟩

#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenThreeOneEarlierHistory.supplied_zero_seventeen_three_one_earlier

end P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenThreeOneEarlierHistory
