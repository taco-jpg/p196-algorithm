import P196.Actual196NongrowthAdjacency.FreshFourteenSmallFourthPorts

/-! SOURCE_ONLY_UNCOMPILED.
The actual fresh-fourteen source-fourth-zero arm. Two high reflected
cuts at the genuine fifth column force the following reflected cut low.
The original full supplied history is retained; no extra width, return,
free carry or first-hit premise is introduced.
-/
namespace P196.Actual196NongrowthAdjacency.FreshFourteenZeroFourthFifthCut

open DecimalDigits FoldedDecimal
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory
open P196.Actual196NongrowthAdjacency.FreshFourteenSmallFourthPorts

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem zero_fourth_next_reflected_pair
    (b s r W : Nat)
    (ports : FreshFourteenSmallFourthPortsData b s r W)
    (zero : ActualColumns b 3=0)
    (eOne : carry (ActualColumns (s+1)) (ActualWidth r-4)=1)
    (kOne : carry (ActualColumns (s+2)) (ActualWidth r-4)=1) :
    FreshFourteenSmallFourthPortsData b s r W ∧
      ActualColumns (s+1) 4≤15 ∧
      ActualColumns (s+2) 4≤11 ∧
      ActualColumns (s+3) 4≤4 ∧
      carry (ActualColumns (s+3)) (ActualWidth r-4)=0 := by
  have history := ports.1.1.2.1
  have cells := ports.1.1.2.2.1
  have route := ports.1.1.1.2.1.1
  obtain ⟨time,_uHead,_vHead,_xHead,_yHead,_rHead,
    uGrowing,vFlat,xFlat,_yFlat,_vHigh,_xHigh,_yHigh,_width⟩ := route
  have currentRoom := cells.currentRoom
  have nextWidth := cells.nextWidth
  have uRoom : 4<ActualWidth s := by omega
  have nextRoom : 4<ActualWidth r := by omega
  have dBit := cells.middleCuts.nextReflectedBound
  obtain ⟨_atTen,_sourceHigh,_sourceNext,_middle,_middleNext,_middleHigh,
    _current,_vThird,_terminalThird,zeroPorts,_one,_two,_three,_four⟩ :=
    ports.2 (by omega)
  obtain ⟨uFourth,vFourth,xFourth,_xHigh,yFourth,_yHigh,
    _rThird,_rFourth⟩ := zeroPorts zero
  have uSmall : ActualColumns s 3≤5 := by omega
  have vSmall : ActualColumns (s+1) 3≤6 := by omega
  have xRange : 11≤ActualColumns (s+2) 3 ∧
      ActualColumns (s+2) 3≤13 := by omega
  have vLowFour : carry (ActualColumns (s+1)) 4=0 := by
    have step := cells.vCuts.ordinary
    rw [cells.vOrdinaryThree] at step
    omega
  have xLowFour : carry (ActualColumns (s+2)) 4=1 := by
    have step := cells.xCuts.ordinary
    rw [cells.xOrdinaryThree] at step
    omega
  have uAd := history.2.1 s (by omega)
  have vAd := history.2.1 (s+1) (by omega)
  have xAd := history.2.1 (s+2) (by omega)
  have yAd := history.2.1 (s+3) (by omega)
  have uMap := history.2.2.1 s (by omega)
  have vMap := history.2.2.1 (s+1) (by omega)
  have xMap := history.2.2.1 (s+2) (by omega)
  change carry (ActualColumns s) (ActualWidth s)=1 at uGrowing
  change carry (ActualColumns (s+1)) (ActualWidth (s+1))=0 at vFlat
  change carry (ActualColumns (s+2)) (ActualWidth (s+2))=0 at xFlat
  rw [cells.vWidth] at vAd vFlat
  rw [cells.xWidth] at xAd xFlat
  rw [cells.yWidth] at yAd
  have uv : nextColumns (ActualColumns s) (ActualWidth s) 4=
      ActualColumns (s+1) 4 :=
    (uMap.2 4 (by rw [cells.vWidth]; omega)).symm
  have xTime : (s+1)+1=s+2 := by omega
  have yTime : (s+2)+1=s+3 := by omega
  have vMapped := vMap.2 4 (by rw [xTime,cells.xWidth]; omega)
  have xMapped := xMap.2 4 (by rw [yTime,cells.yWidth]; omega)
  rw [xTime,cells.vWidth] at vMapped
  rw [yTime,cells.xWidth] at xMapped

  have delay := folded_delay_update (ActualColumns s) (ActualWidth s)
    3 (by omega) uAd.2.2.2.1
  have delayIndex : ActualWidth s-1-3=ActualWidth s-4 := by omega
  rw [delayIndex] at delay
  have uInner := cells.currentCuts.nextReflectedBound
  have delayedBound :
      extended (ActualColumns s) (ActualWidth s) (ActualWidth s-4)≤6 := by
    rw [delay]
    exact Nat.le_trans (Nat.mod_le _ _) (by omega)
  have digitBound := Nat.mod_lt
    (ActualColumns s 4+carry (ActualColumns s) 4) (by decide : 0<10)
  have uEmission := folded_emission_overflow
    (ActualColumns s) (ActualWidth s) 4 uRoom uGrowing
  rw [uv] at uEmission
  have vFifth : ActualColumns (s+1) 4≤15 := by omega

  have vInner := carry_bounded (ActualColumns (s+1)) (ActualWidth r)
    vAd.2.2.1 (ActualWidth r-1-4) (by omega)
  have vReflected := (folded_carry_transition
    (ActualColumns (s+1)) (ActualWidth r) 4 nextRoom vAd.2.2.2.1).2
  rw [eOne] at vReflected
  have vEmission := folded_emission_no_overflow
    (ActualColumns (s+1)) (ActualWidth r) 4 nextRoom vAd.2.2.2.1 vFlat
  rw [←vMapped,vLowFour] at vEmission
  have xFifth : ActualColumns (s+2) 4≤11 := by omega

  have xInner := carry_bounded (ActualColumns (s+2)) (ActualWidth r)
    xAd.2.2.1 (ActualWidth r-1-4) (by omega)
  have xReflected := (folded_carry_transition
    (ActualColumns (s+2)) (ActualWidth r) 4 nextRoom xAd.2.2.2.1).2
  rw [kOne] at xReflected
  have xEmission := folded_emission_no_overflow
    (ActualColumns (s+2)) (ActualWidth r) 4 nextRoom xAd.2.2.2.1 xFlat
  rw [←xMapped,xLowFour] at xEmission
  have yFifth : ActualColumns (s+3) 4≤4 := by omega

  have yInner := carry_bounded (ActualColumns (s+3)) (ActualWidth r)
    yAd.2.2.1 (ActualWidth r-1-4) (by omega)
  have yReflected := (folded_carry_transition
    (ActualColumns (s+3)) (ActualWidth r) 4 nextRoom yAd.2.2.2.1).2
  have yLow : carry (ActualColumns (s+3)) (ActualWidth r-4)=0 := by omega
  exact ⟨ports,vFifth,xFifth,yFifth,yLow⟩

theorem zero_fourth_source_fourth_upper
    (b s r W : Nat)
    (ports : FreshFourteenSmallFourthPortsData b s r W)
    (zero : ActualColumns b 3=0) :
    FreshFourteenSmallFourthPortsData b s r W ∧
      ActualColumns r 3≤17 := by
  have cells := ports.1.1.2.2.1
  have dBit := cells.middleCuts.nextReflectedBound
  have eBit := cells.vCuts.nextReflectedBound
  have kBit := cells.xCuts.nextReflectedBound
  have lBit := cells.yCuts.nextReflectedBound
  obtain ⟨_atTen,_sourceHigh,_sourceNext,_middle,_middleNext,_middleHigh,
    _current,_vThird,_terminalThird,zeroPorts,_one,_two,_three,_four⟩ :=
    ports.2 (by omega)
  obtain ⟨_u,_v,_x,_xHigh,_y,_yHigh,_rThird,rFourth⟩ := zeroPorts zero
  refine ⟨ports,?_⟩
  by_cases eOne : carry (ActualColumns (s+1)) (ActualWidth r-4)=1
  · by_cases kOne : carry (ActualColumns (s+2)) (ActualWidth r-4)=1
    · have held := zero_fourth_next_reflected_pair b s r W ports zero eOne kOne
      have lZero := held.2.2.2.2
      omega
    · have kZero : carry (ActualColumns (s+2)) (ActualWidth r-4)=0 := by omega
      omega
  · have eZero : carry (ActualColumns (s+1)) (ActualWidth r-4)=0 := by omega
    omega

#print axioms zero_fourth_next_reflected_pair
#print axioms zero_fourth_source_fourth_upper

end P196.Actual196NongrowthAdjacency.FreshFourteenZeroFourthFifthCut
