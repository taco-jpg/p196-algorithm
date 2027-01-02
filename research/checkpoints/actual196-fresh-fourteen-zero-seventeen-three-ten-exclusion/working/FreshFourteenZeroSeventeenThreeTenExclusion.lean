import P196.Actual196NongrowthAdjacency.FreshFourteenZeroFourthSeventeenFifthHistory

/-! SOURCE_ONLY_UNCOMPILED. The SAME actual upstream history excludes
fourth seventeen, fifth three and sixth ten. -/
namespace P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenThreeTenExclusion

open DecimalDigits FoldedDecimal SevenColumnProjection
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory
open P196.Actual196NongrowthAdjacency.FreshFourteenSmallFourthPorts
open P196.Actual196NongrowthAdjacency.FreshFourteenZeroFourthSeventeenFifthHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

theorem supplied_zero_seventeen_three_ten_impossible
    (b s r W : Nat)
    (ports : FreshFourteenSmallFourthPortsData b s r W)
    (zero : ActualColumns b 3=0)
    (seventeen : ActualColumns r 3=17)
    (three : ActualColumns r 4=3)
    (ten : ActualColumns r 5=10) : False := by
  have kept := zero_fourth_seventeen_upstream_fifth_history
    b s r W ports zero seventeen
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
  rw [←ysFive,nCutFive,yLow5,ten] at yEmissionFive
  have yBound5 := yAd.2.2.1 5 nextRoom
  have fifthY : ActualColumns (s+3) 5=15 ∧
      carry (ActualColumns (s+3)) (ActualWidth r-6)=0 := by omega
  obtain ⟨yFive,yHigh6⟩ := fifthY
  have fifthX : ActualColumns (s+2) 5=7 ∧
      carry (ActualColumns (s+2)) (ActualWidth r-6)=0 := by
    rw [yFive] at xEmissionFive
    omega
  obtain ⟨xFive,xHigh6⟩ := fifthX
  have fifthV : ActualColumns (s+1) 5=3 ∧
      carry (ActualColumns (s+1)) (ActualWidth r-6)=0 := by
    rw [xFive] at vEmissionFive
    omega
  obtain ⟨vFive,vHigh6⟩ := fifthV
  have uBound5 := uAd.2.2.1 5 uRoom
  have uFive : ActualColumns s 5=13 := by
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
  have uvSix : nextColumns (ActualColumns s) (ActualWidth s) 6=
      ActualColumns (s+1) 6 :=
    (uMap.2 6 (by rw [cells.vWidth]; omega)).symm
  have vxSix := vMap.2 6 (by rw [xTime,cells.xWidth]; omega)
  have xySix := xMap.2 6 (by rw [yTime,cells.yWidth]; omega)
  rw [xTime,cells.vWidth] at vxSix
  rw [yTime,cells.xWidth] at xySix
  have nCutSix : ActualWidth r-1-6=ActualWidth r-7 := by omega
  have uDelaySix := folded_delay_update (ActualColumns s) (ActualWidth s)
    5 uRoom uAd.2.2.2.1
  rw [uCutFive,uFive] at uDelaySix
  have uEmissionSix := folded_emission_overflow
    (ActualColumns s) (ActualWidth s) 6 uRoomSix uGrowing
  rw [uvSix,uLow6,uDelaySix] at uEmissionSix
  have vLower : 3≤ActualColumns (s+1) 6 := by omega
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
  have yReverseSix := (folded_carry_transition
    (ActualColumns (s+3)) (ActualWidth r) 6 nextRoomSix yAd.2.2.2.1).2
  rw [nCutSix,yHigh6] at yReverseSix
  have vEmissionSix := folded_emission_no_overflow
    (ActualColumns (s+1)) (ActualWidth r) 6 nextRoomSix vAd.2.2.2.1 vFlat
  rw [←vxSix,nCutSix,vLow6] at vEmissionSix
  have xEmissionSix := folded_emission_no_overflow
    (ActualColumns (s+2)) (ActualWidth r) 6 nextRoomSix xAd.2.2.2.1 xFlat
  rw [←xySix,nCutSix,xLow6] at xEmissionSix
  have vSmall : ActualColumns (s+1) 6<10 := by omega
  have vNextSmall :
      ActualColumns (s+1) 6+carry (ActualColumns (s+1)) (ActualWidth r-7)<10 := by omega
  have xSmall : ActualColumns (s+2) 6<10 := by omega
  have xNextSmall :
      ActualColumns (s+2) 6+carry (ActualColumns (s+2)) (ActualWidth r-7)<10 := by omega
  rw [Nat.add_zero,Nat.mod_eq_of_lt vSmall,Nat.mod_eq_of_lt vNextSmall] at vEmissionSix
  rw [Nat.add_zero,Nat.mod_eq_of_lt xSmall,Nat.mod_eq_of_lt xNextSmall] at xEmissionSix
  have vxLower : 2*ActualColumns (s+1) 6≤ActualColumns (s+2) 6 := by omega
  have xyLower : 2*ActualColumns (s+2) 6≤ActualColumns (s+3) 6 := by omega
  have yUpper : ActualColumns (s+3) 6≤9 := by omega
  omega

#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenThreeTenExclusion.supplied_zero_seventeen_three_ten_impossible

end P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenThreeTenExclusion
