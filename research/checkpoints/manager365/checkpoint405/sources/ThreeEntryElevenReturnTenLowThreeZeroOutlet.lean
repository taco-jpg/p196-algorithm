import P196.Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeOutlet

/-!
SOURCE_ONLY_UNCOMPILED.
The SAME low3/A3=15/D4=5 history now supplies its forced zero outlet.
This result removes the joint next C/B reflected1/1 case and D5=8/9,
while retaining the entire prior62b result. No whole-arm exclusion,
new selector, projected model family, or arbitrary column equality.
-/
namespace Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeZeroOutlet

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
open Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeOutlet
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

def TenLowThreeZeroOutletAt (a s r : Nat) : Prop :=
  let M := ActualWidth a
  let B := ActualColumns (a-1)
  let C := ActualColumns (a-2)
  let D := ActualColumns (a-3)
  let A := ActualColumns a
  let U := ActualColumns s
  let V := ActualColumns (s+1)
  let X := ActualColumns (s+2)
  let Y := ActualColumns (s+3)
  let K := ActualWidth r
  let gamma := carry C (M-5)
  let epsilon := carry B (M-5)
  6≤M ∧ gamma≤1 ∧ epsilon≤1 ∧ gamma+epsilon≤1 ∧
  C 4=11 ∧ B 4=3+gamma ∧ A 4=6+2*gamma+epsilon ∧
  carry D 5=0 ∧ carry C 5=1 ∧ carry B 5=0 ∧
  carry A 5=0 ∧ carry A (M-4)=0 ∧
  U 4=A 4+6 ∧ V 4+3=A 4 ∧
  carry U 5=1 ∧ carry V 5=0 ∧
  X 3=4 ∧ carry X (K-3)=0 ∧ carry Y (K-3)=1 ∧
  ActualColumns r 2=16 ∧ ActualColumns (r+1) 2=14 ∧
  ActualColumns r 3≤2 ∧
  D 5≤7 ∧ carry D 6=0 ∧
  C 5=2*(D 5)+carry D (M-6)

theorem same_ten_low_three_zero_outlet
    (a s r W : Nat)
    (fresh : TenFreshNineFourthAt a s r W)
    (low : TenFreshLowHistoryAt a s r W 1) :
    (((TenFreshNineFourthAt a s r W ∧
      TenFreshLowHistoryAt a s r W 1 ∧ TenFreshLowFourthCutsAt a 1) ∧
    ActualColumns (s+1) 2=9 ∧ 2≤ActualColumns (s+1) 3 ∧
    ((ActualColumns a 3=6 ∨ ActualColumns a 3=15) →
      ActualColumns s 3=9 ∧
      carry (ActualColumns s) (ActualWidth s-3)=1 ∧
      carry (ActualColumns s) (ActualWidth s-4)=1 ∧
      ActualColumns (s+1) 3=2)) ∧
    (ActualColumns a 3=15 →
      ActualColumns (a-3) 4=5 →
      carry (ActualColumns (a-3)) (ActualWidth a-5)=0)) ∧
    (ActualColumns a 3=15 →
      ActualColumns (a-3) 4=5 →
      TenLowThreeZeroOutletAt a s r) := by
  have retained := same_ten_low_three_fifteen_five_outlet a s r W fresh low
  refine ⟨retained,?_⟩
  intro fifteen dFiveActual
  have whole := retained.1
  have forced := retained.2 fifteen dFiveActual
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
  have dNext : carry D (M-5)=0 := by omega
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
  have cEleven : C 4=11 := by omega
  have bFourFormula : B 4=3+carry C (M-5) := by omega
  have aFourFormula :
      ActualColumns a 4=6+2*carry C (M-5)+carry B (M-5) := by omega
  have aRange : 6≤ActualColumns a 4 ∧ ActualColumns a 4≤9 := by omega
  have dOrdinaryFive := dcFour.ordinary
  have cOrdinaryFive := ccFour.ordinary
  have bOrdinaryFive := bcFour.ordinary
  have dOrdFive : carry D 5=0 := by omega
  have cOrdFive : carry C 5=1 := by omega
  have bOrdFive : carry B 5=0 := by omega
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
  change 6≤A 4 ∧ A 4≤9 at aRange
  have aOrdFour : carry A 4=1 := by omega
  have aRefFour := acFour.reflected
  have aInnerFive := acFour.hiNextBound
  have aEmissionFour := acFour.emitted
  rw [aDelayFour] at aEmissionFour
  have uRefFour := ucFour.reflected
  have uInnerFive := ucFour.hiNextBound
  have uLower : 9≤U 4 := by omega
  have aNotNine : A 4≠9 := by
    intro nine
    omega
  have aSmall : 6≤A 4 ∧ A 4≤8 := by omega
  have jointCuts : carry C (M-5)+carry B (M-5)≤1 := by omega
  have aHighFour : carry A (M-4)=0 := by omega
  have uFourth : U 4=A 4+6 := by omega
  have aOrdinaryFive := acFour.ordinary
  have aOrdFive : carry A 5=0 := by omega
  have uOrdFour : carry U 4=1 := by omega
  have uOrdinaryFive := ucFour.ordinary
  have uOrdFive : carry U 5=1 := by omega
  have uEmissionFour := ucFour.emitted
  rw [uDelayFour] at uEmissionFour
  have vFourth : V 4+3=A 4 := by omega
  have vRange : 3≤V 4 ∧ V 4≤5 := by omega
  have vcThree := actual_flat_cell V K 3 (X 3)
    vAd (by omega) vFlat vxThree
  have vcFour := actual_flat_cell V K 4 (X 4)
    vAd kRoomFour vFlat vxFour
  have xcThree := actual_flat_cell X K 3 (Y 3)
    xAd (by omega) xFlat xyThree
  change V 3=2 at vTwo
  change carry V 3=0 at vLow
  change carry X 3=1 at xLow
  have vOrdinaryFour := vcThree.ordinary
  have vOrdFour : carry V 4=0 := by omega
  have vOrdinaryFive := vcFour.ordinary
  have vOrdFive : carry V 5=0 := by omega
  have vReflectedFour := vcFour.reflected
  have vInnerFive := vcFour.hiNextBound
  have vReverseFour : carry V (K-4)=0 := by omega
  have vEmissionThree := vcThree.emitted
  have xFour : X 3=4 := by omega
  have xReflectedThree := xcThree.reflected
  have xInnerFour := xcThree.hiNextBound
  have xReverseThree : carry X (K-3)=0 := by omega
  have yBit := carry_bounded Y K yAd.2.2.1 (K-3) (by omega)
  have vNine := whole.2.1
  change V 2=9 at vNine
  change Y 2+19=4*(V 2)+carry X (K-3) at yEquation
  change ActualColumns r 2+19=2*(Y 2)+carry Y (K-3) at sEquation
  have terminalSixteen : ActualColumns r 2=16 := by
    rcases sCases with h7 | h8 | h9 | h16 | h17 | h18 <;> omega
  have yReverseThree : carry Y (K-3)=1 := by omega
  have sAd := actualHistory.2.1 r (Nat.le_refl r)
  change Admissible K (ActualColumns r) at sAd
  have sBitThree := carry_bounded (ActualColumns r) K sAd.2.2.1
    (K-3) (by omega)
  change carry (ActualColumns r) (K-2)=
    (ActualColumns r 2+carry (ActualColumns r) (K-3))/10 at sReflected
  have pFourteen : ActualColumns (r+1) 2=14 := by omega
  have yMapActual := actualHistory.2.2.1 (s+3) (by omega)
  have rTime : (s+3)+1=r := by omega
  change carry Y (ActualWidth (s+3))=0 at yFlat
  rw [yWidth] at yFlat
  have ysThree : nextColumns Y K 3=ActualColumns r 3 := by
    have step := yMapActual.2 3 (by rw [rTime]; omega)
    rw [rTime,yWidth] at step
    exact step.symm
  have ycThree := actual_flat_cell Y K 3 (ActualColumns r 3)
    yAd (by omega) yFlat ysThree
  have xEmissionThree := xcThree.emitted
  have yModes : Y 3=9 ∨ Y 3=10 := by omega
  have yReflectedThree := ycThree.reflected
  have yInnerFour := ycThree.hiNextBound
  have yEmissionThree := ycThree.emitted
  change carry Y 3=1 at yLow
  have terminalThird : ActualColumns r 3≤2 := by
    rcases yModes with nine | ten <;> omega

  -- Derive coefficient5 room from the SAME physical end, before new cells.
  have dHead : D 0=1 := history.third_prefix.1
  have six : 6≤M := by
    have symmetric := dAd.2.2.2.1 0 (by omega)
    by_cases atFive : M=5
    · have index : M-1-0=4 := by omega
      rw [index] at symmetric
      omega
    · omega
  have roomCoefficientFive : 5<M := by omega
  have aFiveSame := current.2.2.1 5 roomCoefficientFive
  have bMapFive : nextColumns B M 5=ActualColumns a 5 :=
    (history.first_columns 5 roomCoefficientFive).trans aFiveSame
  have cMapFive : nextColumns C M 5=B 5 :=
    history.second_columns 5 roomCoefficientFive
  have dMapFive : nextColumns D M 5=C 5 :=
    history.third_columns 5 roomCoefficientFive
  have bcFive := actual_flat_cell B M 5 (ActualColumns a 5)
    bAd roomCoefficientFive history.first_mode bMapFive
  have ccFive := actual_flat_cell C M 5 (B 5)
    cAd roomCoefficientFive history.second_mode cMapFive
  have dcFive := actual_flat_cell D M 5 (C 5)
    dAd roomCoefficientFive history.third_mode dMapFive
  have dReflectedFive := dcFive.reflected
  have dInnerSix := dcFive.hiNextBound
  have dEmissionFive := dcFive.emitted
  have cReflectedFive := ccFive.reflected
  have cInnerSix := ccFive.hiNextBound
  have cEmissionFive := ccFive.emitted
  have cBoundFive := ccFive.aBound
  have bReflectedFive := bcFive.reflected
  have bInnerSix := bcFive.hiNextBound
  have bBoundFive := bcFive.aBound
  have dSmallFive : D 5≤7 := by
    apply Classical.byContradiction
    intro notSmall
    have cLarge : 16≤C 5 := by omega
    have cHighFive : carry C (M-5)=1 := by omega
    have bLarge : 13≤B 5 := by omega
    have bHighFive : carry B (M-5)=1 := by omega
    omega
  have dOrdinarySix := dcFive.ordinary
  have dOrdSix : carry D 6=0 := by omega
  have cFiveFormula : C 5=2*(D 5)+carry D (M-6) := by omega

  -- Only bounded coefficients and carries are transported to ActualColumns.
  have bFourSame := firstStep.2.1.2.2.1 4 roomFour
  have cFourSame := secondStep.2.1.2.2.1 4 roomFour
  have dFiveSameActual := thirdStep.2.1.2.2.1 5 roomCoefficientFive
  have cFiveSame := secondStep.2.1.2.2.1 5 roomCoefficientFive
  have bOrdFiveSame := firstStep.2.1.2.2.2 5 (by omega)
  have cOrdFiveSame := secondStep.2.1.2.2.2 5 (by omega)
  have dOrdFiveSame := thirdStep.2.1.2.2.2 5 (by omega)
  have dOrdSixSame := thirdStep.2.1.2.2.2 6 (by omega)
  have bReverseFiveSame := firstStep.2.1.2.2.2 (M-5) (by omega)
  have cReverseFiveSame := secondStep.2.1.2.2.2 (M-5) (by omega)
  have dReverseSixSame := thirdStep.2.1.2.2.2 (M-6) (by omega)
  change B 4=ActualColumns (a-1) 4 at bFourSame
  change C 4=ActualColumns (a-2) 4 at cFourSame
  change D 5=ActualColumns (a-3) 5 at dFiveSameActual
  change C 5=ActualColumns (a-2) 5 at cFiveSame
  change carry B 5=carry (ActualColumns (a-1)) 5 at bOrdFiveSame
  change carry C 5=carry (ActualColumns (a-2)) 5 at cOrdFiveSame
  change carry D 5=carry (ActualColumns (a-3)) 5 at dOrdFiveSame
  change carry D 6=carry (ActualColumns (a-3)) 6 at dOrdSixSame
  change carry B (M-5)=carry (ActualColumns (a-1)) (M-5) at bReverseFiveSame
  change carry C (M-5)=carry (ActualColumns (a-2)) (M-5) at cReverseFiveSame
  change carry D (M-6)=carry (ActualColumns (a-3)) (M-6) at dReverseSixSame
  rw [cFourSame] at cEleven
  rw [bFourSame,cReverseFiveSame] at bFourFormula
  rw [cReverseFiveSame,bReverseFiveSame] at aFourFormula jointCuts
  rw [cReverseFiveSame] at ci
  rw [bReverseFiveSame] at bi
  rw [dOrdFiveSame] at dOrdFive
  rw [cOrdFiveSame] at cOrdFive
  rw [bOrdFiveSame] at bOrdFive
  rw [dFiveSameActual] at dSmallFive
  rw [dOrdSixSame] at dOrdSix
  rw [cFiveSame,dFiveSameActual,dReverseSixSame] at cFiveFormula
  exact ⟨six,ci,bi,jointCuts,cEleven,bFourFormula,aFourFormula,
    dOrdFive,cOrdFive,bOrdFive,aOrdFive,aHighFour,uFourth,vFourth,
    uOrdFive,vOrdFive,xFour,xReverseThree,yReverseThree,terminalSixteen,
    pFourteen,terminalThird,dSmallFive,dOrdSix,cFiveFormula⟩

end Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeZeroOutlet
