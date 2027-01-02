import P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenThreeOneEarlierHistory

/-! SOURCE_ONLY_UNCOMPILED. The SAME upstream three/one history has seventh
source coefficient at most three; the borderline four fails at the next cut. -/
namespace P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenThreeOneSeventhBound

open DecimalDigits FoldedDecimal SevenColumnProjection
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory
open P196.Actual196NongrowthAdjacency.FreshFourteenSmallFourthPorts
open P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenThreeOneEarlierHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

private theorem seventh_large_profile
    (e en u uh un v vn x xn y yn z : Nat)
    (eLower : 6≤e)
    (eBit : en≤1) (uBit : un≤1) (vBit : vn≤1)
    (xBit : xn≤1) (yBit : yn≤1)
    (eReverse : 0=(e+en)/10)
    (uMap : u=(e+1)%10+(e+en)%10)
    (uReverse : uh=(u+un)/10)
    (vMap : v=u%10+(7+uh)%10)
    (vReverse : 1=(v+vn)/10)
    (xMap : x=v%10+(v+vn)%10)
    (xReverse : 1=(x+xn)/10)
    (yMap : y=x%10+(x+xn)%10)
    (yReverse : 1=(y+yn)/10)
    (zMap : z=(y+1)%10+(y+yn)%10)
    (large : 4≤z) :
    u=9 ∧ un=1 ∧ v=17 ∧ vn=1 ∧ x=15 ∧ xn=1 := by
  have eBound : e≤9 := by omega
  have uBound : u≤18 := by omega
  have uhBound : uh≤1 := by omega
  have profile :
      (u=16 ∧ v=14 ∧ x=9 ∧ y=9 ∧ z=0) ∨
      (u=9 ∧ un=1 ∧ v=17) := by omega
  rcases profile with neutral | high
  · omega
  · omega

theorem supplied_zero_seventeen_three_one_seventh_le_three
    (b s r W : Nat)
    (ports : FreshFourteenSmallFourthPortsData b s r W)
    (zero : ActualColumns b 3=0)
    (seventeen : ActualColumns r 3=17)
    (three : ActualColumns r 4=3)
    (one : ActualColumns r 5=1) :
    (((FreshFourteenSmallFourthPortsData b s r W ∧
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
    carry (ActualColumns (s+3)) (ActualWidth r-7)=1) ∧ ActualColumns r 7≤3 := by
  have kept := supplied_zero_seventeen_three_one_earlier
    b s r W ports zero seventeen three one
  refine ⟨kept,?_⟩
  obtain ⟨bRoom,_bFive,bSix,eFive,eSix,eHigh6,eHigh7,uSix,uHigh6,
    vHigh7,xHigh7,yHigh7⟩ := kept.2
  obtain ⟨uFour,vFour,xFour,yFour,_uHigh4,_uHigh5,_vHigh5,_xHigh5,_yHigh5,
    uFive,vFive,xFive,yFive,_vHigh6,_xHigh6,_yHigh6,
    vSix,xSix,ySix,_sourceSix⟩ := kept.1.2
  have history := ports.1.1.2.1
  have cells := ports.1.1.2.2.1
  obtain ⟨sourceTime,_bHead,_eHead,bGrowing,eFlat,_sourceWidth⟩ := ports.1.1.1.1
  obtain ⟨time,_uHead,_vHead,_xHead,_yHead,_rHead,
    uGrowing,vFlat,xFlat,yFlat,_vHigh,_xHigh,_yHigh,_width⟩ :=
    ports.1.1.1.2.1.1
  have sourceWidth := cells.sourceWidth
  have nextWidth := cells.nextWidth
  have bAd := history.2.1 b (by omega)
  have eAd := history.2.1 (b+1) (by omega)
  have uAd := history.2.1 s (by omega)
  have vAd := history.2.1 (s+1) (by omega)
  have xAd := history.2.1 (s+2) (by omega)
  have yAd := history.2.1 (s+3) (by omega)
  change carry (ActualColumns b) (ActualWidth b)=1 at bGrowing
  change carry (ActualColumns (b+1)) (ActualWidth (b+1))=0 at eFlat
  change carry (ActualColumns s) (ActualWidth s)=1 at uGrowing
  change carry (ActualColumns (s+1)) (ActualWidth (s+1))=0 at vFlat
  change carry (ActualColumns (s+2)) (ActualWidth (s+2))=0 at xFlat
  change carry (ActualColumns (s+3)) (ActualWidth (s+3))=0 at yFlat
  rw [cells.middleWidth] at eAd eFlat
  rw [cells.vWidth] at vAd vFlat
  rw [cells.xWidth] at xAd xFlat
  rw [cells.yWidth] at yAd yFlat
  have eLow6Bit := carry_bounded (ActualColumns (b+1)) (ActualWidth s)
    eAd.2.2.1 6 (by omega)
  have eLow7 : carry (ActualColumns (b+1)) 7=1 := by
    change (ActualColumns (b+1) 6+carry (ActualColumns (b+1)) 6)/10=1
    rw [eSix]
    omega
  have uLow6Bit := carry_bounded (ActualColumns s) (ActualWidth s)
    uAd.2.2.1 6 (by omega)
  have uLow7 : carry (ActualColumns s) 7=0 := by
    change (ActualColumns s 6+carry (ActualColumns s) 6)/10=0
    rw [uSix]
    omega
  have vLow5Bit := carry_bounded (ActualColumns (s+1)) (ActualWidth r)
    vAd.2.2.1 5 (by omega)
  have vLow6 : carry (ActualColumns (s+1)) 6=0 := by
    change (ActualColumns (s+1) 5+carry (ActualColumns (s+1)) 5)/10=0
    rw [vFive]
    omega
  have xLow5Bit := carry_bounded (ActualColumns (s+2)) (ActualWidth r)
    xAd.2.2.1 5 (by omega)
  have xLow6 : carry (ActualColumns (s+2)) 6=0 := by
    change (ActualColumns (s+2) 5+carry (ActualColumns (s+2)) 5)/10=0
    rw [xFive]
    omega
  have yLow5Bit := carry_bounded (ActualColumns (s+3)) (ActualWidth r)
    yAd.2.2.1 5 (by omega)
  have yLow6 : carry (ActualColumns (s+3)) 6=1 := by
    change (ActualColumns (s+3) 5+carry (ActualColumns (s+3)) 5)/10=1
    rw [yFive]
    omega
  have vLow7 : carry (ActualColumns (s+1)) 7=0 := by
    simpa only [vSix,vLow6] using
      (folded_carry_transition (ActualColumns (s+1)) (ActualWidth r)
        6 (by omega) vAd.2.2.2.1).1
  have xLow7 : carry (ActualColumns (s+2)) 7=0 := by
    simpa only [xSix,xLow6] using
      (folded_carry_transition (ActualColumns (s+2)) (ActualWidth r)
        6 (by omega) xAd.2.2.2.1).1
  have yLow7 : carry (ActualColumns (s+3)) 7=1 := by
    simpa only [ySix,yLow6] using
      (folded_carry_transition (ActualColumns (s+3)) (ActualWidth r)
        6 (by omega) yAd.2.2.2.1).1
  have bMap := history.2.2.1 b (by omega)
  have eMap := history.2.2.1 (b+1) (by omega)
  have uMap := history.2.2.1 s (by omega)
  have vMap := history.2.2.1 (s+1) (by omega)
  have xMap := history.2.2.1 (s+2) (by omega)
  have yMap := history.2.2.1 (s+3) (by omega)
  have uTime : (b+1)+1=s := by omega
  have xTime : (s+1)+1=s+2 := by omega
  have yTime : (s+2)+1=s+3 := by omega
  have finalTime : (s+3)+1=r := by omega
  have beSeven : nextColumns (ActualColumns b) (ActualWidth b) 7=
      ActualColumns (b+1) 7 :=
    (bMap.2 7 (by rw [cells.middleWidth]; omega)).symm
  have euSeven := eMap.2 7 (by rw [uTime]; omega)
  rw [uTime,cells.middleWidth] at euSeven
  have uvSeven : nextColumns (ActualColumns s) (ActualWidth s) 7=
      ActualColumns (s+1) 7 :=
    (uMap.2 7 (by rw [cells.vWidth]; omega)).symm
  have vxSeven := vMap.2 7 (by rw [xTime,cells.xWidth]; omega)
  have xySeven := xMap.2 7 (by rw [yTime,cells.yWidth]; omega)
  have ysSeven := yMap.2 7 (by rw [finalTime]; omega)
  rw [xTime,cells.vWidth] at vxSeven
  rw [yTime,cells.xWidth] at xySeven
  rw [finalTime,cells.yWidth] at ysSeven
  have bCutSix : ActualWidth b-1-6=ActualWidth b-7 := by omega
  have uCutSix : ActualWidth s-1-6=ActualWidth s-7 := by omega
  have uCutSeven : ActualWidth s-1-7=ActualWidth s-8 := by omega
  have nCutSeven : ActualWidth r-1-7=ActualWidth r-8 := by omega
  have bBit7 := carry_bounded (ActualColumns b) (ActualWidth b)
    bAd.2.2.1 (ActualWidth b-7) (by omega)
  have bDelaySeven := folded_delay_update
    (ActualColumns b) (ActualWidth b) 6 (by omega) bAd.2.2.2.1
  rw [bCutSix] at bDelaySeven
  have delayLower :
      6≤extended (ActualColumns b) (ActualWidth b) (ActualWidth b-7) := by
    rw [bDelaySeven]
    rcases bSix with seven | sixteen
    · rw [seven]
      omega
    · rw [sixteen]
      omega
  have bEmissionSeven := folded_emission_overflow
    (ActualColumns b) (ActualWidth b) 7 (by omega) bGrowing
  rw [beSeven] at bEmissionSeven
  have eLower : 6≤ActualColumns (b+1) 7 := by omega
  have eBit8 := carry_bounded (ActualColumns (b+1)) (ActualWidth s)
    eAd.2.2.1 (ActualWidth s-8) (by omega)
  have uBit8 := carry_bounded (ActualColumns s) (ActualWidth s)
    uAd.2.2.1 (ActualWidth s-8) (by omega)
  have vBit8 := carry_bounded (ActualColumns (s+1)) (ActualWidth r)
    vAd.2.2.1 (ActualWidth r-8) (by omega)
  have xBit8 := carry_bounded (ActualColumns (s+2)) (ActualWidth r)
    xAd.2.2.1 (ActualWidth r-8) (by omega)
  have yBit8 := carry_bounded (ActualColumns (s+3)) (ActualWidth r)
    yAd.2.2.1 (ActualWidth r-8) (by omega)
  have eReverseSeven := (folded_carry_transition
    (ActualColumns (b+1)) (ActualWidth s) 7 (by omega) eAd.2.2.2.1).2
  rw [uCutSeven,eHigh7] at eReverseSeven
  have eEmissionSeven := folded_emission_no_overflow
    (ActualColumns (b+1)) (ActualWidth s) 7 (by omega) eAd.2.2.2.1 eFlat
  rw [←euSeven,uCutSeven,eLow7] at eEmissionSeven
  have uReverseSeven := (folded_carry_transition
    (ActualColumns s) (ActualWidth s) 7 (by omega) uAd.2.2.2.1).2
  rw [uCutSeven] at uReverseSeven
  have uDelaySeven := folded_delay_update
    (ActualColumns s) (ActualWidth s) 6 (by omega) uAd.2.2.2.1
  rw [uCutSix,uSix] at uDelaySeven
  have uEmissionSeven := folded_emission_overflow
    (ActualColumns s) (ActualWidth s) 7 (by omega) uGrowing
  rw [uvSeven,uLow7,uDelaySeven,Nat.add_zero] at uEmissionSeven
  have vReverseSeven := (folded_carry_transition
    (ActualColumns (s+1)) (ActualWidth r) 7 (by omega) vAd.2.2.2.1).2
  rw [nCutSeven,vHigh7] at vReverseSeven
  have vEmissionSeven := folded_emission_no_overflow
    (ActualColumns (s+1)) (ActualWidth r) 7 (by omega) vAd.2.2.2.1 vFlat
  rw [←vxSeven,nCutSeven,vLow7,Nat.add_zero] at vEmissionSeven
  have xReverseSeven := (folded_carry_transition
    (ActualColumns (s+2)) (ActualWidth r) 7 (by omega) xAd.2.2.2.1).2
  rw [nCutSeven,xHigh7] at xReverseSeven
  have xEmissionSeven := folded_emission_no_overflow
    (ActualColumns (s+2)) (ActualWidth r) 7 (by omega) xAd.2.2.2.1 xFlat
  rw [←xySeven,nCutSeven,xLow7,Nat.add_zero] at xEmissionSeven
  have yReverseSeven := (folded_carry_transition
    (ActualColumns (s+3)) (ActualWidth r) 7 (by omega) yAd.2.2.2.1).2
  rw [nCutSeven,yHigh7] at yReverseSeven
  have yEmissionSeven := folded_emission_no_overflow
    (ActualColumns (s+3)) (ActualWidth r) 7 (by omega) yAd.2.2.2.1 yFlat
  rw [←ysSeven,nCutSeven,yLow7] at yEmissionSeven
  apply Classical.byContradiction
  intro notSmall
  have large : 4≤ActualColumns r 7 := by omega
  have forced := seventh_large_profile
    (ActualColumns (b+1) 7) (carry (ActualColumns (b+1)) (ActualWidth s-8))
    (ActualColumns s 7) (carry (ActualColumns s) (ActualWidth s-7))
    (carry (ActualColumns s) (ActualWidth s-8))
    (ActualColumns (s+1) 7) (carry (ActualColumns (s+1)) (ActualWidth r-8))
    (ActualColumns (s+2) 7) (carry (ActualColumns (s+2)) (ActualWidth r-8))
    (ActualColumns (s+3) 7) (carry (ActualColumns (s+3)) (ActualWidth r-8))
    (ActualColumns r 7)
    eLower eBit8 uBit8 vBit8 xBit8 yBit8
    eReverseSeven eEmissionSeven uReverseSeven uEmissionSeven
    vReverseSeven vEmissionSeven xReverseSeven xEmissionSeven
    yReverseSeven yEmissionSeven large
  obtain ⟨uSeven,uHigh8,vSeven,vHigh8,xSeven,xHigh8⟩ := forced
  have uLow8 : carry (ActualColumns s) 8=0 := by
    simpa only [uSeven,uLow7] using
      (folded_carry_transition (ActualColumns s) (ActualWidth s)
        7 (by omega) uAd.2.2.2.1).1
  have vLow8 : carry (ActualColumns (s+1)) 8=1 := by
    simpa only [vSeven,vLow7] using
      (folded_carry_transition (ActualColumns (s+1)) (ActualWidth r)
        7 (by omega) vAd.2.2.2.1).1
  have uvEight : nextColumns (ActualColumns s) (ActualWidth s) 8=
      ActualColumns (s+1) 8 :=
    (uMap.2 8 (by rw [cells.vWidth]; omega)).symm
  have vxEight := vMap.2 8 (by rw [xTime,cells.xWidth]; omega)
  rw [xTime,cells.vWidth] at vxEight
  have nCutEight : ActualWidth r-1-8=ActualWidth r-9 := by omega
  have uDelayEight := folded_delay_update
    (ActualColumns s) (ActualWidth s) 7 (by omega) uAd.2.2.2.1
  rw [uCutSeven,uSeven,uHigh8] at uDelayEight
  have uDelayedZero :
      extended (ActualColumns s) (ActualWidth s) (ActualWidth s-8)=0 :=
    uDelayEight
  have uEmissionEight := folded_emission_overflow
    (ActualColumns s) (ActualWidth s) 8 (by omega) uGrowing
  rw [uvEight,uLow8,uDelayedZero,Nat.add_zero] at uEmissionEight
  have vUpper : ActualColumns (s+1) 8≤9 := by
    have remainderBound := Nat.mod_lt (ActualColumns s 8) (by decide : 0<10)
    omega
  have vBit9 := carry_bounded (ActualColumns (s+1)) (ActualWidth r)
    vAd.2.2.1 (ActualWidth r-9) (by omega)
  have xBit9 := carry_bounded (ActualColumns (s+2)) (ActualWidth r)
    xAd.2.2.1 (ActualWidth r-9) (by omega)
  have vReverseEight := (folded_carry_transition
    (ActualColumns (s+1)) (ActualWidth r) 8 (by omega) vAd.2.2.2.1).2
  rw [nCutEight,vHigh8] at vReverseEight
  have vEighth : ActualColumns (s+1) 8=9 ∧
      carry (ActualColumns (s+1)) (ActualWidth r-9)=1 := by omega
  obtain ⟨vEight,vHigh9⟩ := vEighth
  have vEmissionEight := folded_emission_no_overflow
    (ActualColumns (s+1)) (ActualWidth r) 8 (by omega) vAd.2.2.2.1 vFlat
  rw [←vxEight,nCutEight,vLow8,vEight,vHigh9] at vEmissionEight
  have xEight : ActualColumns (s+2) 8=0 := by omega
  have xReverseEight := (folded_carry_transition
    (ActualColumns (s+2)) (ActualWidth r) 8 (by omega) xAd.2.2.2.1).2
  rw [nCutEight,xHigh8,xEight] at xReverseEight
  omega

#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenThreeOneSeventhBound.supplied_zero_seventeen_three_one_seventh_le_three

end P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenThreeOneSeventhBound
