import P196.Actual196NongrowthAdjacency.FreshFourteenZeroFourthSeventeenFifthHistory

/-! SOURCE_ONLY_UNCOMPILED. The SAME actual upstream history with current
fourth seventeen, fifth three and sixth one forces its seventh zero. -/
namespace P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenThreeOneHistory

open DecimalDigits FoldedDecimal SevenColumnProjection
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory
open P196.Actual196NongrowthAdjacency.FreshFourteenSmallFourthPorts
open P196.Actual196NongrowthAdjacency.FreshFourteenZeroFourthSeventeenFifthHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

theorem supplied_zero_seventeen_three_one_seventh
    (b s r W : Nat)
    (ports : FreshFourteenSmallFourthPortsData b s r W)
    (zero : ActualColumns b 3=0)
    (seventeen : ActualColumns r 3=17)
    (three : ActualColumns r 4=3)
    (one : ActualColumns r 5=1) :
    (FreshFourteenSmallFourthPortsData b s r W ∧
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
      ActualColumns (s+3) 6=9 ∧ ActualColumns r 6=0) := by
  have kept := zero_fourth_seventeen_upstream_fifth_history
    b s r W ports zero seventeen
  refine ⟨kept,?_⟩
  obtain ⟨_ports,sourceRoomSix,dOne,_eOne,kOne,_lZero,_eNine,uNine,
    _bChoice,_bNineCuts,_bEighteenCut,_sourceFive,
    _vFifthBound,xFifthBound,yFifthBound,_oldBound⟩ := kept
  have history := ports.1.1.2.1
  have cells := ports.1.1.2.2.1
  obtain ⟨time,_uHead,_vHead,_xHead,_yHead,_rHead,
    uGrowing,vFlat,xFlat,yFlat,_vHigh,_xHigh,_yHigh,_width⟩ :=
    ports.1.1.1.2.1.1
  have sourceWidth := cells.sourceWidth
  have nextWidth := cells.nextWidth
  have uRoom : 5<ActualWidth s := by omega
  have nextRoom : 5<ActualWidth r := by omega
  obtain ⟨_atTen,_sourceHigh,_sourceLowFour,_middleFourth,
    _middleLowFour,_middleHigh,_currentFourth,_vThird,_terminalThird,
    zeroPorts,_one,_two,_three,_four⟩ := ports.2 (by omega)
  obtain ⟨uThird,vThird,xThird,_xHigh,yThird,_yHigh,
    _rThird,_rFourth⟩ := zeroPorts zero
  have uThree : ActualColumns s 3=5 := by omega
  have vThree : ActualColumns (s+1) 3=6 := by omega
  have xThree : ActualColumns (s+2) 3=13 := by omega
  have yThree : ActualColumns (s+3) 3=8 := by omega
  have uLowFour : carry (ActualColumns s) 4=0 := by
    simpa only [uThree,cells.currentOrdinaryThree] using cells.currentCuts.ordinary
  have vLowFour : carry (ActualColumns (s+1)) 4=0 := by
    simpa only [vThree,cells.vOrdinaryThree] using cells.vCuts.ordinary
  have xLowFour : carry (ActualColumns (s+2)) 4=1 := by
    simpa only [xThree,cells.xOrdinaryThree] using cells.xCuts.ordinary
  have yLowFour : carry (ActualColumns (s+3)) 4=0 := by
    simpa only [yThree,cells.yOrdinaryThree] using cells.yCuts.ordinary

  have uAd := history.2.1 s (by omega)
  have vAd := history.2.1 (s+1) (by omega)
  have xAd := history.2.1 (s+2) (by omega)
  have yAd := history.2.1 (s+3) (by omega)
  change carry (ActualColumns s) (ActualWidth s)=1 at uGrowing
  change carry (ActualColumns (s+1)) (ActualWidth (s+1))=0 at vFlat
  change carry (ActualColumns (s+2)) (ActualWidth (s+2))=0 at xFlat
  change carry (ActualColumns (s+3)) (ActualWidth (s+3))=0 at yFlat
  rw [cells.vWidth] at vAd vFlat
  rw [cells.xWidth] at xAd xFlat
  rw [cells.yWidth] at yAd yFlat
  have uMap := history.2.2.1 s (by omega)
  have vMap := history.2.2.1 (s+1) (by omega)
  have xMap := history.2.2.1 (s+2) (by omega)
  have yMap := history.2.2.1 (s+3) (by omega)
  have xTime : (s+1)+1=s+2 := by omega
  have yTime : (s+2)+1=s+3 := by omega
  have finalTime : (s+3)+1=r := by omega
  have uvFour : nextColumns (ActualColumns s) (ActualWidth s) 4=
      ActualColumns (s+1) 4 :=
    (uMap.2 4 (by rw [cells.vWidth]; omega)).symm
  have uvFive : nextColumns (ActualColumns s) (ActualWidth s) 5=
      ActualColumns (s+1) 5 :=
    (uMap.2 5 (by rw [cells.vWidth]; omega)).symm
  have vxFour := vMap.2 4 (by rw [xTime,cells.xWidth]; omega)
  have vxFive := vMap.2 5 (by rw [xTime,cells.xWidth]; omega)
  have xyFour := xMap.2 4 (by rw [yTime,cells.yWidth]; omega)
  have xyFive := xMap.2 5 (by rw [yTime,cells.yWidth]; omega)
  have ysFour := yMap.2 4 (by rw [finalTime]; omega)
  rw [xTime,cells.vWidth] at vxFour vxFive
  rw [yTime,cells.xWidth] at xyFour xyFive
  rw [finalTime,cells.yWidth] at ysFour
  have uCutThree : ActualWidth s-1-3=ActualWidth s-4 := by omega
  have uCutFour : ActualWidth s-1-4=ActualWidth s-5 := by omega
  have nCutFour : ActualWidth r-1-4=ActualWidth r-5 := by omega
  have nCutFive : ActualWidth r-1-5=ActualWidth r-6 := by omega
  have qBit := cells.currentCuts.nextReflectedBound
  have aBit := carry_bounded (ActualColumns (s+1)) (ActualWidth r)
    vAd.2.2.1 (ActualWidth r-5) (by omega)
  have cBit := carry_bounded (ActualColumns (s+2)) (ActualWidth r)
    xAd.2.2.1 (ActualWidth r-5) (by omega)
  have dBit := carry_bounded (ActualColumns (s+3)) (ActualWidth r)
    yAd.2.2.1 (ActualWidth r-5) (by omega)
  have uDelay := folded_delay_update (ActualColumns s) (ActualWidth s)
    3 (by omega) uAd.2.2.2.1
  rw [uCutThree,uThree] at uDelay
  have smallDelay :
      (5+carry (ActualColumns s) (ActualWidth s-4))%10=
        5+carry (ActualColumns s) (ActualWidth s-4) :=
    Nat.mod_eq_of_lt (by omega)
  rw [smallDelay] at uDelay
  have uEmission := folded_emission_overflow
    (ActualColumns s) (ActualWidth s) 4 (by omega) uGrowing
  rw [uvFour,uNine,uLowFour,uDelay] at uEmission
  have vFour : ActualColumns (s+1) 4=
      14+carry (ActualColumns s) (ActualWidth s-4) := by omega
  have vEmission := folded_emission_no_overflow
    (ActualColumns (s+1)) (ActualWidth r) 4 (by omega) vAd.2.2.2.1 vFlat
  rw [←vxFour,nCutFour,vLowFour] at vEmission
  have xReverseFour := (folded_carry_transition
    (ActualColumns (s+2)) (ActualWidth r) 4 (by omega) xAd.2.2.2.1).2
  rw [nCutFour,kOne] at xReverseFour
  have xEmission := folded_emission_no_overflow
    (ActualColumns (s+2)) (ActualWidth r) 4 (by omega) xAd.2.2.2.1 xFlat
  rw [←xyFour,nCutFour,xLowFour] at xEmission
  have yEmission := folded_emission_no_overflow
    (ActualColumns (s+3)) (ActualWidth r) 4 (by omega) yAd.2.2.2.1 yFlat
  rw [←ysFour,nCutFour,yLowFour] at yEmission
  have finalBound : ActualColumns r 4≤
      2*ActualColumns (s+3) 4+
        carry (ActualColumns (s+3)) (ActualWidth r-5) := by
    have lowResidue := Nat.mod_le (ActualColumns (s+3) 4+0) 10
    have highResidue := Nat.mod_le
      (ActualColumns (s+3) 4+
        carry (ActualColumns (s+3)) (ActualWidth r-5)) 10
    omega

  have yFourth : ActualColumns (s+3) 4=1 ∧
      carry (ActualColumns (s+3)) (ActualWidth r-5)=1 := by
    rw [three] at yEmission
    omega
  obtain ⟨yFour,yHigh5⟩ := yFourth
  have xFourth : ActualColumns (s+2) 4=10 ∧
      carry (ActualColumns (s+2)) (ActualWidth r-5)=0 := by
    rw [yFour] at xEmission
    omega
  obtain ⟨xFour,xHigh5⟩ := xFourth
  have vFourth : ActualColumns (s+1) 4=15 ∧
      carry (ActualColumns (s+1)) (ActualWidth r-5)=0 ∧
      carry (ActualColumns s) (ActualWidth s-4)=1 := by
    rw [xFour] at vEmission
    omega
  obtain ⟨vValue,vHigh5,uHigh4⟩ := vFourth
  have uInnerFive := carry_bounded (ActualColumns s) (ActualWidth s)
    uAd.2.2.1 (ActualWidth s-5) (by omega)
  have uReverseFour := (folded_carry_transition
    (ActualColumns s) (ActualWidth s) 4 (by omega) uAd.2.2.2.1).2
  rw [uCutFour,uHigh4,uNine] at uReverseFour
  have uHigh5 : carry (ActualColumns s) (ActualWidth s-5)=1 := by omega
  have uLow5 : carry (ActualColumns s) 5=0 := by
    simpa only [uNine,uLowFour] using
      (folded_carry_transition (ActualColumns s) (ActualWidth s)
        4 (by omega) uAd.2.2.2.1).1
  have vLow5 : carry (ActualColumns (s+1)) 5=1 := by
    simpa only [vValue,vLowFour] using
      (folded_carry_transition (ActualColumns (s+1)) (ActualWidth r)
        4 (by omega) vAd.2.2.2.1).1
  have xLow5 : carry (ActualColumns (s+2)) 5=1 := by
    simpa only [xFour,xLowFour] using
      (folded_carry_transition (ActualColumns (s+2)) (ActualWidth r)
        4 (by omega) xAd.2.2.2.1).1
  have yLow5 : carry (ActualColumns (s+3)) 5=0 := by
    simpa only [yFour,yLowFour] using
      (folded_carry_transition (ActualColumns (s+3)) (ActualWidth r)
        4 (by omega) yAd.2.2.2.1).1
  have uCutFive : ActualWidth s-1-5=ActualWidth s-6 := by omega
  have uNextBit5 := carry_bounded (ActualColumns s) (ActualWidth s)
    uAd.2.2.1 (ActualWidth s-6) (by omega)
  have vNextBit5 := carry_bounded (ActualColumns (s+1)) (ActualWidth r)
    vAd.2.2.1 (ActualWidth r-6) (by omega)
  have xNextBit5 := carry_bounded (ActualColumns (s+2)) (ActualWidth r)
    xAd.2.2.1 (ActualWidth r-6) (by omega)
  have yNextBit5 := carry_bounded (ActualColumns (s+3)) (ActualWidth r)
    yAd.2.2.1 (ActualWidth r-6) (by omega)
  have uDelayFive := folded_delay_update (ActualColumns s) (ActualWidth s)
    4 (by omega) uAd.2.2.2.1
  rw [uCutFour,uNine,uHigh5] at uDelayFive
  have uDelayedZero :
      extended (ActualColumns s) (ActualWidth s) (ActualWidth s-5)=0 :=
    uDelayFive
  have uEmissionFive := folded_emission_overflow
    (ActualColumns s) (ActualWidth s) 5 uRoom uGrowing
  rw [uvFive,uLow5,uDelayedZero,Nat.add_zero] at uEmissionFive
  have uReverseFive := (folded_carry_transition
    (ActualColumns s) (ActualWidth s) 5 uRoom uAd.2.2.2.1).2
  rw [uCutFive,uHigh5] at uReverseFive
  have vReverseFive := (folded_carry_transition
    (ActualColumns (s+1)) (ActualWidth r) 5 nextRoom vAd.2.2.2.1).2
  rw [nCutFive,vHigh5] at vReverseFive
  have vEmissionFive := folded_emission_no_overflow
    (ActualColumns (s+1)) (ActualWidth r) 5 nextRoom vAd.2.2.2.1 vFlat
  rw [←vxFive,nCutFive,vLow5] at vEmissionFive
  have xReverseFive := (folded_carry_transition
    (ActualColumns (s+2)) (ActualWidth r) 5 nextRoom xAd.2.2.2.1).2
  rw [nCutFive,xHigh5] at xReverseFive
  have xEmissionFive := folded_emission_no_overflow
    (ActualColumns (s+2)) (ActualWidth r) 5 nextRoom xAd.2.2.2.1 xFlat
  rw [←xyFive,nCutFive,xLow5] at xEmissionFive
  have yReverseFive := (folded_carry_transition
    (ActualColumns (s+3)) (ActualWidth r) 5 nextRoom yAd.2.2.2.1).2
  rw [nCutFive,yHigh5] at yReverseFive
  have ysFive := yMap.2 5 (by rw [finalTime]; omega)
  rw [finalTime,cells.yWidth] at ysFive
  have yEmissionFive := folded_emission_no_overflow
    (ActualColumns (s+3)) (ActualWidth r) 5 nextRoom yAd.2.2.2.1 yFlat
  rw [←ysFive,nCutFive,yLow5,one] at yEmissionFive
  have yBound5 := yAd.2.2.1 5 nextRoom
  have fifthY : ActualColumns (s+3) 5=10 ∧
      carry (ActualColumns (s+3)) (ActualWidth r-6)=1 := by omega
  obtain ⟨yFive,yHigh6⟩ := fifthY
  have fifthX : ActualColumns (s+2) 5=4 ∧
      carry (ActualColumns (s+2)) (ActualWidth r-6)=1 := by
    rw [yFive] at xEmissionFive
    omega
  obtain ⟨xFive,xHigh6⟩ := fifthX
  have fifthV : ActualColumns (s+1) 5=1 ∧
      carry (ActualColumns (s+1)) (ActualWidth r-6)=1 := by
    rw [xFive] at vEmissionFive
    omega
  obtain ⟨vFive,vHigh6⟩ := fifthV
  have uBound5 := uAd.2.2.1 5 uRoom
  have uFive : ActualColumns s 5=11 := by
    rw [vFive] at uEmissionFive
    omega
  have uRoomSix : 6<ActualWidth s := by omega
  have nextRoomSix : 6<ActualWidth r := by omega
  have uLow6 : carry (ActualColumns s) 6=1 := by
    simpa only [uFive,uLow5] using
      (folded_carry_transition (ActualColumns s) (ActualWidth s)
        5 uRoom uAd.2.2.2.1).1
  have vLow6 : carry (ActualColumns (s+1)) 6=0 := by
    simpa only [vFive,vLow5] using
      (folded_carry_transition (ActualColumns (s+1)) (ActualWidth r)
        5 nextRoom vAd.2.2.2.1).1
  have xLow6 : carry (ActualColumns (s+2)) 6=0 := by
    simpa only [xFive,xLow5] using
      (folded_carry_transition (ActualColumns (s+2)) (ActualWidth r)
        5 nextRoom xAd.2.2.2.1).1
  have yLow6 : carry (ActualColumns (s+3)) 6=1 := by
    simpa only [yFive,yLow5] using
      (folded_carry_transition (ActualColumns (s+3)) (ActualWidth r)
        5 nextRoom yAd.2.2.2.1).1
  have uvSix : nextColumns (ActualColumns s) (ActualWidth s) 6=
      ActualColumns (s+1) 6 :=
    (uMap.2 6 (by rw [cells.vWidth]; omega)).symm
  have vxSix := vMap.2 6 (by rw [xTime,cells.xWidth]; omega)
  have xySix := xMap.2 6 (by rw [yTime,cells.yWidth]; omega)
  have ysSix := yMap.2 6 (by rw [finalTime]; omega)
  rw [xTime,cells.vWidth] at vxSix
  rw [yTime,cells.xWidth] at xySix
  rw [finalTime,cells.yWidth] at ysSix
  have nCutSix : ActualWidth r-1-6=ActualWidth r-7 := by omega
  have uDelaySix := folded_delay_update (ActualColumns s) (ActualWidth s)
    5 uRoom uAd.2.2.2.1
  rw [uCutFive,uFive] at uDelaySix
  have uEmissionSix := folded_emission_overflow
    (ActualColumns s) (ActualWidth s) 6 uRoomSix uGrowing
  rw [uvSix,uLow6,uDelaySix] at uEmissionSix
  have vSixBound : ActualColumns (s+1) 6≤11 := by
    have remainderBound := Nat.mod_lt (ActualColumns s 6+1) (by decide : 0<10)
    omega
  have vNextBit6 := carry_bounded (ActualColumns (s+1)) (ActualWidth r)
    vAd.2.2.1 (ActualWidth r-7) (by omega)
  have xNextBit6 := carry_bounded (ActualColumns (s+2)) (ActualWidth r)
    xAd.2.2.1 (ActualWidth r-7) (by omega)
  have yNextBit6 := carry_bounded (ActualColumns (s+3)) (ActualWidth r)
    yAd.2.2.1 (ActualWidth r-7) (by omega)
  have vReverseSix := (folded_carry_transition
    (ActualColumns (s+1)) (ActualWidth r) 6 nextRoomSix vAd.2.2.2.1).2
  rw [nCutSix,vHigh6] at vReverseSix
  have xReverseSix := (folded_carry_transition
    (ActualColumns (s+2)) (ActualWidth r) 6 nextRoomSix xAd.2.2.2.1).2
  rw [nCutSix,xHigh6] at xReverseSix
  have vEmissionSix := folded_emission_no_overflow
    (ActualColumns (s+1)) (ActualWidth r) 6 nextRoomSix vAd.2.2.2.1 vFlat
  rw [←vxSix,nCutSix,vLow6] at vEmissionSix
  have sixthVX : ActualColumns (s+1) 6=9 ∧
      carry (ActualColumns (s+1)) (ActualWidth r-7)=1 ∧
      ActualColumns (s+2) 6=9 := by omega
  obtain ⟨vSix,vHigh7,xSix⟩ := sixthVX
  have xHigh7 : carry (ActualColumns (s+2)) (ActualWidth r-7)=1 := by
    rw [xSix] at xReverseSix
    omega
  have xEmissionSix := folded_emission_no_overflow
    (ActualColumns (s+2)) (ActualWidth r) 6 nextRoomSix xAd.2.2.2.1 xFlat
  rw [←xySix,nCutSix,xLow6,xSix,xHigh7] at xEmissionSix
  have ySix : ActualColumns (s+3) 6=9 := by omega
  have yReverseSix := (folded_carry_transition
    (ActualColumns (s+3)) (ActualWidth r) 6 nextRoomSix yAd.2.2.2.1).2
  rw [nCutSix,yHigh6,ySix] at yReverseSix
  have yHigh7 : carry (ActualColumns (s+3)) (ActualWidth r-7)=1 := by omega
  have yEmissionSix := folded_emission_no_overflow
    (ActualColumns (s+3)) (ActualWidth r) 6 nextRoomSix yAd.2.2.2.1 yFlat
  rw [←ysSix,nCutSix,yLow6,ySix,yHigh7] at yEmissionSix
  have sourceSix : ActualColumns r 6=0 := by omega
  exact ⟨uNine,vValue,xFour,yFour,uHigh4,uHigh5,vHigh5,xHigh5,yHigh5,
    uFive,vFive,xFive,yFive,vHigh6,xHigh6,yHigh6,
    vSix,xSix,ySix,sourceSix⟩

#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenThreeOneHistory.supplied_zero_seventeen_three_one_seventh

end P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenThreeOneHistory
