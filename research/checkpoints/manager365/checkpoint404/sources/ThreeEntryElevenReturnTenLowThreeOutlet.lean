import P196.Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeAlias

/-!
SOURCE_ONLY_UNCOMPILED.
One actual coefficient4 consequence on the SAME lowA2=3 history.
The complete prior alias result is retained first.
Only A3=15, D4=5, reflected D(M-5)=1 is excluded; A3=6 and all
other D4/outlet cases remain. No free outlet or occurrence is assumed.
-/
namespace Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeOutlet

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open NormalizationBridge
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory
open Direct196Nongrowth.ThreeEntryElevenReturnTenTwoHistory
open Direct196Nongrowth.ThreeEntryElevenReturnTenFreshGrowing
open Direct196Nongrowth.ThreeEntryElevenReturnTenFreshLowHistory
open Direct196Nongrowth.ThreeEntryElevenReturnTenFreshNineFourth
open Direct196Nongrowth.ThreeEntryElevenReturnTenFreshLowFourth
open Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeAlias
open Actual196OneGrowthFirstHitSeventeenRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

private structure FlatCell
    (a lo hi loNext hiNext out : Nat) : Prop where
  aBound : a ≤ 18
  loBound : lo ≤ 1
  hiBound : hi ≤ 1
  loNextBound : loNext ≤ 1
  hiNextBound : hiNext ≤ 1
  ordinary : loNext = (a+lo)/10
  reflected : hi = (a+hiNext)/10
  emitted : out = (a+lo)%10+(a+hiNext)%10

private structure GrowCell
    (a lo hi delay loNext hiNext delayNext out : Nat) : Prop where
  aBound : a ≤ 18
  loBound : lo ≤ 1
  hiBound : hi ≤ 1
  loNextBound : loNext ≤ 1
  hiNextBound : hiNext ≤ 1
  ordinary : loNext = (a+lo)/10
  reflected : hi = (a+hiNext)/10
  delayed : delayNext = (a+hiNext)%10
  emitted : out = (a+lo)%10+delay

private theorem actual_flat_cell
    (q : Nat → Nat) (K j out : Nat) (admissible : Admissible K q)
    (room : j<K) (flat : carry q K=0) (map : nextColumns q K j=out) :
    FlatCell (q j) (carry q j) (carry q (K-j))
      (carry q (j+1)) (carry q (K-(j+1))) out := by
  have bits := carry_bounded q K admissible.2.2.1
  have cuts := folded_carry_transition q K j room admissible.2.2.2.1
  have emitted := folded_emission_no_overflow q K j room
    admissible.2.2.2.1 flat
  have index : K-1-j=K-(j+1) := by omega
  rw [index] at cuts emitted
  rw [map] at emitted
  exact ⟨admissible.2.2.1 j room,bits j (by omega),
    bits (K-j) (by omega),bits (j+1) (by omega),
    bits (K-(j+1)) (by omega),cuts.1,cuts.2,emitted⟩

private theorem actual_grow_cell
    (q : Nat → Nat) (K j out : Nat) (admissible : Admissible K q)
    (room : j<K) (growing : carry q K=1) (map : nextColumns q K j=out) :
    GrowCell (q j) (carry q j) (carry q (K-j)) (extended q K (K-j))
      (carry q (j+1)) (carry q (K-(j+1)))
      (extended q K (K-(j+1))) out := by
  have bits := carry_bounded q K admissible.2.2.1
  have cuts := folded_carry_transition q K j room admissible.2.2.2.1
  have delayed := folded_delay_update q K j room admissible.2.2.2.1
  have emitted := folded_emission_overflow q K j room growing
  have index : K-1-j=K-(j+1) := by omega
  rw [index] at cuts delayed
  rw [map] at emitted
  exact ⟨admissible.2.2.1 j room,bits j (by omega),
    bits (K-j) (by omega),bits (j+1) (by omega),
    bits (K-(j+1)) (by omega),cuts.1,cuts.2,delayed,emitted⟩

theorem same_ten_low_three_fifteen_five_outlet
    (a s r W : Nat)
    (fresh : TenFreshNineFourthAt a s r W)
    (low : TenFreshLowHistoryAt a s r W 1) :
    ((TenFreshNineFourthAt a s r W ∧
      TenFreshLowHistoryAt a s r W 1 ∧ TenFreshLowFourthCutsAt a 1) ∧
    ActualColumns (s+1) 2=9 ∧ 2≤ActualColumns (s+1) 3 ∧
    ((ActualColumns a 3=6 ∨ ActualColumns a 3=15) →
      ActualColumns s 3=9 ∧
      carry (ActualColumns s) (ActualWidth s-3)=1 ∧
      carry (ActualColumns s) (ActualWidth s-4)=1 ∧
      ActualColumns (s+1) 3=2)) ∧
    (ActualColumns a 3=15 →
      ActualColumns (a-3) 4=5 →
      carry (ActualColumns (a-3)) (ActualWidth a-5)=0) := by
  have whole := same_ten_fresh_low_three_alias_ports a s r W fresh low
  refine ⟨whole,?_⟩
  intro fifteen dFiveActual
  have ports := whole.2.2.2 (Or.inr fifteen)
  obtain ⟨uNine,uReverseThree,uReverseFour,vTwo⟩ := ports
  have actualHistory := fresh.2.1.1
  have entry := fresh.2.1.2.1
  have columns := fresh.2.1.2.2.1
  have savedLow := low
  have held := fresh.1
  have five := held.1.2.1
  have noFive := fresh.2.2.1
  have noEight := fresh.2.2.2
  obtain ⟨_held,_past,_clock,bitBound,currentThird,
    d,e,f,h,history,current,firstStep,secondStep,thirdStep⟩ := low
  let M := ActualWidth a
  let B := columnSum e M
  let C := columnSum f M
  let D := columnSum h M
  have room : 3<M := by
    change 5≤M at five
    omega
  have cutRoom : 4≤M := by omega
  have reverseRoom : M-4≤M := by omega
  have reflectedIndex : M-1-3=M-4 := by omega
  have currentAd : Admissible M (columnSum d M) :=
    canonical_admissible _ _ _ history.current
  have bAd : Admissible M B :=
    canonical_admissible _ _ _ history.first
  have cAd : Admissible M C :=
    canonical_admissible _ _ _ history.second
  have dAd : Admissible M D :=
    canonical_admissible _ _ _ history.third
  have aBound := currentAd.2.2.1 3 room
  have aColumn := current.2.2.1 3 room
  rw [aColumn] at aBound
  have bBound := bAd.2.2.1 3 room
  have cBound := cAd.2.2.1 3 room
  have dBound := dAd.2.2.1 3 room
  have bOrdBound := carry_bounded B M bAd.2.2.1 4 cutRoom
  have cOrdBound := carry_bounded C M cAd.2.2.1 4 cutRoom
  have dOrdBound := carry_bounded D M dAd.2.2.1 4 cutRoom
  have epsilonBound := carry_bounded B M bAd.2.2.1 (M-4) reverseRoom
  have gammaBound := carry_bounded C M cAd.2.2.1 (M-4) reverseRoom
  have deltaBound := carry_bounded D M dAd.2.2.1 (M-4) reverseRoom
  have bLow : carry B 3=1 := history.first_lower.2.2
  have cLow : carry C 3=0 := history.second_lower.2.2
  have dLow : carry D 3=1 := history.third_lower.2.2
  have bHigh : carry B (M-3)=1-1 := history.first_reverse.2.2
  have cHigh : carry C (M-3)=1 := history.second_reverse.2.2
  have dHigh : carry D (M-3)=1 := history.third_reverse.2.2
  have bCuts := folded_carry_transition B M 3 room bAd.2.2.2.1
  have cCuts := folded_carry_transition C M 3 room cAd.2.2.2.1
  have dCuts := folded_carry_transition D M 3 room dAd.2.2.2.1
  have bEmission := folded_emission_no_overflow B M 3 room
    bAd.2.2.2.1 history.first_mode
  have cEmission := folded_emission_no_overflow C M 3 room
    cAd.2.2.2.1 history.second_mode
  have dEmission := folded_emission_no_overflow D M 3 room
    dAd.2.2.2.1 history.third_mode
  rw [reflectedIndex,bLow,bHigh] at bCuts
  rw [reflectedIndex,cLow,cHigh] at cCuts
  rw [reflectedIndex,dLow,dHigh] at dCuts
  rw [reflectedIndex,bLow] at bEmission
  rw [reflectedIndex,cLow] at cEmission
  rw [reflectedIndex,dLow] at dEmission
  have bMap : nextColumns B M 3=columnSum d M 3 :=
    history.first_columns 3 room
  have cMap : nextColumns C M 3=B 3 :=
    history.second_columns 3 room
  have dMap : nextColumns D M 3=C 3 :=
    history.third_columns 3 room
  have first :
      ActualColumns a 3=(B 3+1)%10+(B 3+carry B (M-4))%10 :=
    aColumn.symm.trans (bMap.symm.trans bEmission)
  have second :
      B 3=(C 3+0)%10+(C 3+carry C (M-4))%10 :=
    cMap.symm.trans cEmission
  have third :
      C 3=(D 3+1)%10+(D 3+carry D (M-4))%10 :=
    dMap.symm.trans dEmission

  have priorPorts :
      B 3=7 ∧ C 3=13 ∧ D 3=16 ∧
      carry B 4=0 ∧ carry C 4=1 ∧ carry D 4=1 ∧
      carry B (M-4)=0 ∧ carry C (M-4)=1 ∧ carry D (M-4)=0 := by
    omega
  obtain ⟨bSeven,cThirteen,dSixteen,bOrdFour,cOrdFour,dOrdFour,
    bHighFour,cHighFour,dHighFour⟩ := priorPorts
  have roomFour : 4<M := by omega
  have roomFive : 5≤M := five
  have reverseFive : M-5≤M := by omega
  have dFiveSame := thirdStep.2.1.2.2.1 4 roomFour
  have dNextSame := thirdStep.2.1.2.2.2 (M-5) reverseFive
  change D 4=ActualColumns (a-3) 4 at dFiveSame
  change carry D (M-5)=carry (ActualColumns (a-3)) (M-5) at dNextSame
  have dFive : D 4=5 := by omega
  have dNextBound := carry_bounded D M dAd.2.2.1 (M-5) reverseFive
  apply Classical.byContradiction
  intro badOutlet
  have dNext : carry D (M-5)=1 := by omega
  have aFourSame := current.2.2.1 4 roomFour
  have bMapFour : nextColumns B M 4=ActualColumns a 4 :=
    (history.first_columns 4 roomFour).trans aFourSame
  have cMapFour : nextColumns C M 4=B 4 := history.second_columns 4 roomFour
  have dMapFour : nextColumns D M 4=C 4 := history.third_columns 4 roomFour
  have bcFour := actual_flat_cell B M 4 (ActualColumns a 4)
    bAd roomFour history.first_mode bMapFour
  have ccFour := actual_flat_cell C M 4 (B 4)
    cAd roomFour history.second_mode cMapFour
  have dcFour := actual_flat_cell D M 4 (C 4)
    dAd roomFour history.third_mode dMapFour
  have de := dcFour.emitted
  have ce := ccFour.emitted
  have ci := ccFour.hiNextBound
  have be := bcFour.emitted
  have bi := bcFour.hiNextBound
  have cTwelve : C 4=12 := by omega
  have bRange : 5≤B 4 ∧ B 4≤6 := by omega
  have aRange : 10≤ActualColumns a 4 ∧ ActualColumns a 4≤13 := by omega
  obtain ⟨asTime,aWidths,aInitialRoom,aHead,aGrowth,aSecond,aLowOne,aLowTwo,
    aHighOne,aBetaTwo,aBetaThree,aLink,aDelayTwo,aAffine,aAlternatives,
    aNonNine,sSecond,sLowTwo,sHighOne,sThird,sLowThree,sRefTwo,nextShift,
    aReflected,aOrdinary,aDelayed,oneEmitted,twoEmitted⟩ := fresh.1.1.1.1
  obtain ⟨route,vSecond,vInner,xSecondEntry,xInnerEntry,ySecond,yInnerEntry,
    sourceCases⟩ := entry
  obtain ⟨time,uHead,vHead,xHead,yHead,sHead,uGrowing,vFlat,xFlat,yFlat,
    vOuter,xOuter,yOuter,entryWidth⟩ := route
  obtain ⟨sourceRoom,width,kWidth,uSecond,vCases,uAffine,uCuts,uDelay,uRefTwo,
    uRefThree,uCases,vLow,vHigh,xLow,yLow,xSecond,yEquation,sEquation,
    pEquation,sOrdinary,sReflected,pLower,pUpper,sCases⟩ := columns
  let A := ActualColumns a
  let N := ActualWidth s
  let K := ActualWidth r
  let U := ActualColumns s
  let V := ActualColumns (s+1)
  let X := ActualColumns (s+2)
  let Y := ActualColumns (s+3)
  have aTime : a+1=s := by omega
  have aActualAd := actualHistory.2.1 a (by omega)
  have uAd := actualHistory.2.1 s (by omega)
  have vAd := actualHistory.2.1 (s+1) (by omega)
  have xAd := actualHistory.2.1 (s+2) (by omega)
  have yAd := actualHistory.2.1 (s+3) (by omega)
  have aMapActual := actualHistory.2.2.1 a (by omega)
  have uMapActual := actualHistory.2.2.1 s (by omega)
  have vMapActual := actualHistory.2.2.1 (s+1) (by omega)
  have xMapActual := actualHistory.2.2.1 (s+2) (by omega)
  change carry A M=1 at aGrowth
  change carry U N=1 at uGrowing
  change carry V (ActualWidth (s+1))=0 at vFlat
  change carry X (ActualWidth (s+2))=0 at xFlat
  have vWidth : ActualWidth (s+1)=K := by
    have step := uMapActual.1
    rw [nextWidth,uGrowing] at step
    simp only [Nat.one_ne_zero,if_false] at step
    change N+1=K at width
    omega
  have xTime : (s+1)+1=s+2 := by omega
  have yTime : (s+2)+1=s+3 := by omega
  have xWidth : ActualWidth (s+2)=K := by
    have step := vMapActual.1
    rw [xTime,nextWidth,vFlat] at step
    simp only [if_true] at step
    omega
  have yWidth : ActualWidth (s+3)=K := by
    have step := xMapActual.1
    rw [yTime,nextWidth,xFlat] at step
    simp only [if_true] at step
    omega
  rw [vWidth] at vAd vFlat
  rw [xWidth] at xAd xFlat
  rw [yWidth] at yAd
  have uRoomFour : 4<N := by
    change N=M+1 at aWidths
    omega
  have kRoomFour : 4<K := by
    change N+1=K at width
    omega
  have auFour : nextColumns A M 4=U 4 := by
    have step := aMapActual.2 4 (by rw [aTime]; exact uRoomFour)
    rw [aTime] at step
    exact step.symm
  have uvFour : nextColumns U N 4=V 4 := by
    have step := uMapActual.2 4 (by rw [vWidth]; exact kRoomFour)
    exact step.symm
  have vxThree : nextColumns V K 3=X 3 := by
    have step := vMapActual.2 3 (by rw [xTime,xWidth]; omega)
    rw [xTime,vWidth] at step
    exact step.symm
  have vxFour : nextColumns V K 4=X 4 := by
    have step := vMapActual.2 4 (by rw [xTime,xWidth]; exact kRoomFour)
    rw [xTime,vWidth] at step
    exact step.symm
  have xyThree : nextColumns X K 3=Y 3 := by
    have step := xMapActual.2 3 (by rw [yTime,yWidth]; omega)
    rw [yTime,xWidth] at step
    exact step.symm
  have xyFour : nextColumns X K 4=Y 4 := by
    have step := xMapActual.2 4 (by rw [yTime,yWidth]; exact kRoomFour)
    rw [yTime,xWidth] at step
    exact step.symm
  have acFour := actual_grow_cell A M 4 (U 4)
    aActualAd roomFour aGrowth auFour
  have ucFour := actual_grow_cell U N 4 (V 4)
    uAd uRoomFour uGrowing uvFour
  have aPrevious := (folded_carry_transition A M 3 room
    aActualAd.2.2.2.1).1
  have uPrevious := (folded_carry_transition U N 3 (by omega)
    uAd.2.2.2.1).1
  have aDelayFour := folded_delay_update A M 3 room aActualAd.2.2.2.1
  have uDelayFour := folded_delay_update U N 3 (by omega) uAd.2.2.2.1
  have aIndex : M-1-3=M-4 := by omega
  have uIndex : N-1-3=N-4 := by omega
  rw [aIndex] at aDelayFour
  rw [uIndex] at uDelayFour
  have currentThree := currentThird
  change A 2=3 at currentThree
  change carry A 3=(A 2+1)/10 at aOrdinary
  change carry U 3=1 at sLowThree
  change A 3=15 at fifteen
  change U 3=9 at uNine
  change carry U (N-4)=1 at uReverseFour
  change 10≤A 4 ∧ A 4≤13 at aRange
  have aOrdFour : carry A 4=1 := by omega
  have aRefFour := acFour.reflected
  have aInnerFive := acFour.hiNextBound
  have aHighFour : carry A (M-4)=1 := by omega
  have aEmissionFour := acFour.emitted
  rw [aDelayFour] at aEmissionFour
  have uRange : 7≤U 4 ∧ U 4≤10 := by omega
  have uOrdFour : carry U 4=1 := by omega
  have uRefFour := ucFour.reflected
  have uInnerFive := ucFour.hiNextBound
  have uLower : 9≤U 4 := by omega
  have uEmissionFour := ucFour.emitted
  rw [uDelayFour] at uEmissionFour
  have vSmallFour : V 4≤1 := by omega
  have vcThree := actual_flat_cell V K 3 (X 3)
    vAd (by omega) vFlat vxThree
  have vcFour := actual_flat_cell V K 4 (X 4)
    vAd kRoomFour vFlat vxFour
  have xcThree := actual_flat_cell X K 3 (Y 3)
    xAd (by omega) xFlat xyThree
  have xcFour := actual_flat_cell X K 4 (Y 4)
    xAd kRoomFour xFlat xyFour
  change V 3=2 at vTwo
  change carry V 3=0 at vLow
  change carry X 3=1 at xLow
  have vOrdinary := vcThree.ordinary
  have vOrdFour : carry V 4=0 := by omega
  have vReflectedFour := vcFour.reflected
  have vInnerFive := vcFour.hiNextBound
  have vReverseFour : carry V (K-4)=0 := by omega
  have vEmissionThree := vcThree.emitted
  have xFour : X 3=4 := by omega
  have xOrdinary := xcThree.ordinary
  have xOrdFour : carry X 4=0 := by omega
  have vEmissionFour := vcFour.emitted
  have xSmallFour : X 4≤3 := by omega
  have xReflectedFour := xcFour.reflected
  have xInnerFive := xcFour.hiNextBound
  have xReverseFour : carry X (K-4)=0 := by omega
  have xEmissionThree := xcThree.emitted
  have yNine : Y 3=9 := by omega
  have xEmissionFour := xcFour.emitted
  have ySmallFour : Y 4≤7 := by omega
  have yCutsThree := (folded_carry_transition Y K 3 (by omega)
    yAd.2.2.2.1).2
  have yCutsFour := (folded_carry_transition Y K 4 kRoomFour
    yAd.2.2.2.1).2
  have yInnerFive := carry_bounded Y K yAd.2.2.1 (K-5) (by omega)
  have yIndexThree : K-1-3=K-4 := by omega
  have yIndexFour : K-1-4=K-5 := by omega
  rw [yIndexThree] at yCutsThree
  rw [yIndexFour] at yCutsFour
  have yReverseFour : carry Y (K-4)=0 := by omega
  have yReverseThree : carry Y (K-3)=0 := by omega
  have xReflectedThree := xcThree.reflected
  have xReverseThree : carry X (K-3)=0 := by omega
  have vNine := whole.2.1
  change V 2=9 at vNine
  change Y 2+19=4*(V 2)+carry X (K-3) at yEquation
  change ActualColumns r 2+19=2*(Y 2)+carry Y (K-3) at sEquation
  have terminalFifteen : ActualColumns r 2=15 := by omega
  rcases sCases with h7 | h8 | h9 | h16 | h17 | h18 <;> omega

end Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeOutlet
