import P196.Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeNineZero

/-!
SOURCE_ONLY_UNCOMPILED.
Retain the complete supplied P9/next-P0 endpoint and its actual rho/sigma cuts.
The rho0/sigma0 fourth profile is transported through the SAME earlier
Y/X/V flat cells and U/A growing cells, without selecting new history.
-/
namespace Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeNineZeroEarlier

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open P196.Research.Actual196OuterTenReturnSecondColumns
open P196.Research.Actual196OuterTenReturnThirdColumns
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.FirstHitIncomingElevenTemporal
open Direct196Nongrowth.ThreeEntryIncomingAdjacent
open Direct196Nongrowth.ThreeEntryElevenReturnInterior
open Direct196Nongrowth.ThreeEntryElevenReturnSecondHighModel
open Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory
open Direct196Nongrowth.ThreeEntryElevenReturnFourteenBoundary
open Direct196Nongrowth.ThreeEntryElevenReturnTenBoundary
open Direct196Nongrowth.ThreeEntryElevenReturnTenFourEvent
open Direct196Nongrowth.ThreeEntryElevenReturnTenTwoHistory
open Direct196Nongrowth.ThreeEntryElevenReturnTenFreshNine
open Direct196Nongrowth.ThreeEntryElevenReturnTenFreshPredecessor
open Direct196Nongrowth.ThreeEntryElevenReturnTenFreshTwoPrior
open Direct196Nongrowth.ThreeEntryElevenReturnTenFreshGrowing
open Direct196Nongrowth.ThreeEntryElevenReturnTenFreshLowHistory
open Actual196OneGrowthFirstHitSeventeenRestriction
open Direct196Nongrowth.ThreeEntryElevenReturnTenFreshNineFourth
open Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeEndpoint
open NormalizationBridge
open Direct196Nongrowth.ThreeEntryElevenReturnTenFreshLowFourth
open Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeAlias
open Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeSmallEndpoint

open Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeResidual

open Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeTerminalGuard
open Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeNineZero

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

def TenLowThreeNineZeroEarlierPortsAt (a s r : Nat) : Prop :=
  let M := ActualWidth a
  let N := ActualWidth s
  let K := ActualWidth r
  let A := ActualColumns a
  let U := ActualColumns s
  let V := ActualColumns (s+1)
  let X := ActualColumns (s+2)
  let Y := ActualColumns (s+3)
  5≤M ∧ N=M+1 ∧ K=N+1 ∧
  V 4=9 ∧ X 4=9 ∧ Y 4=0 ∧
  carry V (K-5)=1 ∧ carry X (K-5)=1 ∧ carry Y (K-5)=0 ∧
  carry V 5=0 ∧ carry X 5=1 ∧ carry Y 5=0 ∧
  carry U 4=1 ∧
  ((A 4=8 ∧ U 4=16 ∧ carry A (M-4)=0 ∧
      carry U (N-4)=1 ∧ carry A 5=0 ∧ carry U 5=1) ∨
   (A 4=17 ∧ U 4=16 ∧ carry A (M-4)=1 ∧
      carry U (N-4)=1 ∧ carry A 5=1 ∧ carry U 5=1) ∨
   (A 3=17 ∧ A 4=9 ∧ U 4=7 ∧ carry A (M-4)=0 ∧
      carry A (M-5)=0 ∧ carry U (N-4)=0 ∧
      carry A 5=1 ∧ carry U 5=0))

def TenLowThreeNineZeroEarlierAt
    (a s r W L i : Nat) (Q B : Nat → Nat) : Prop :=
  TenLowThreeNineZeroAt a s r W L i Q B ∧
  ((ActualColumns a 3=8 ∨ ActualColumns a 3=17) →
    carry (ActualColumns (s+1)) (ActualWidth r-4)=1 →
    ActualColumns (r+1) 3=9 →
    carry (ActualColumns (r+1)) (W-4)=0 →
    carry (ActualColumns (r+2)) (W-4)=0 →
    carry Q (W-4)=0 →
    TenLowThreeNineZeroEarlierPortsAt a s r)

theorem same_supplied_ten_low_three_nine_zero_earlier
    (a s r W L i : Nat) (Q B : Nat → Nat)
    (held : TenLowThreeNineZeroAt a s r W L i Q B) :
    TenLowThreeNineZeroEarlierAt a s r W L i Q B := by
  refine ⟨held,?_⟩
  intro alternatives vNext pNine pNextZero rhoZero sigmaZero
  have joined := (held.2 alternatives vNext pNine pNextZero).2
    rhoZero sigmaZero
  have residual := held.1.1
  have endpoint := residual.1.1
  have inputs := endpoint.1.1.1.1
  have fresh := inputs.1
  have low := inputs.2.1
  have fourth := fresh.2.1
  have history := fourth.1
  have entry := fourth.2.1
  have five := fresh.1.1.2.1
  have nine := fresh.1.1.1.1
  obtain ⟨asTime,widths,room,aHead,aGrowth,aSecond,aLowOne,aLowTwo,aHighOne,
    aBetaTwo,aBetaThree,aCuts,aDelay,aAffine,aAlternatives,aNonNine,
    sSecond,sLowTwo,sHighOne,sThird,sLowThree,sRefTwo,nextShift,
    aReflected,aOrdinary,aDelayed,oneEmitted,twoEmitted⟩ := nine
  have modes := residual.2.2.1
  obtain ⟨vNine,aNextBound,oneTen,twoEleven,threeTwelve,fourThirteen,
    sevenSixteen,eightSeventeen,eighteen,nineMode⟩ := modes
  have uEleven := (eightSeventeen alternatives).1
  have tail := residual.2.2.2.1
  obtain ⟨oldRoom,vLower,vUpper,vWidth,xWidth,yWidth,vLow,vHigh,xLow,yLow,
    vNextBound,xNextBound,yNextBound,sNextBound,xHiBound,yHiBound,
    xThird,xReverse,yThird,yReverse,sThirdTail,ySecond,sSecondTail,pEquation,
    sOrdinary,sReflected,sReverse,sCases⟩ := tail
  have alias := residual.2.2.2.2 alternatives vNext
  obtain ⟨iTwo,vFour,vNextHeld,xNine,xNext,xHigh,yZero,yHigh,
    yEighteen,sSeventeen,pFifteen,yNextAliasBound,sSmall,sHigh,
    pThird,pModes,fifteen⟩ := alias
  obtain ⟨route,vSecond,vInner,xSecondEntry,xInner,ySecondEntry,yInner,source⟩ :=
    entry
  obtain ⟨time,uHead,vHead,xHead,yHead,sHead,uGrowing,vFlat,xFlat,yFlat,
    vOuter,xOuter,yOuter,entryWidth⟩ := route
  let M := ActualWidth a
  let N := ActualWidth s
  let K := ActualWidth r
  let A := ActualColumns a
  let U := ActualColumns s
  let V := ActualColumns (s+1)
  let X := ActualColumns (s+2)
  let Y := ActualColumns (s+3)
  change 5≤M at five
  change N=M+1 at widths
  change K=N+1 at entryWidth
  change ActualWidth (s+1)=K at vWidth
  change ActualWidth (s+2)=K at xWidth
  change ActualWidth (s+3)=K at yWidth
  have fourM : 4<M := by omega
  have fourN : 4<N := by omega
  have fourK : 4<K := by omega
  have aTime : a+1=s := by omega
  have xTime : (s+1)+1=s+2 := by omega
  have yTime : (s+2)+1=s+3 := by omega
  have rTime : (s+3)+1=r := by omega
  have aAd := history.2.1 a (by omega)
  have uAd := history.2.1 s (by omega)
  have vAd := history.2.1 (s+1) (by omega)
  have xAd := history.2.1 (s+2) (by omega)
  have yAd := history.2.1 (s+3) (by omega)
  have aMap := history.2.2.1 a (by omega)
  have uMap := history.2.2.1 s (by omega)
  have vMap := history.2.2.1 (s+1) (by omega)
  have xMap := history.2.2.1 (s+2) (by omega)
  have yMap := history.2.2.1 (s+3) (by omega)
  change Admissible M A at aAd
  change Admissible N U at uAd
  change carry A M=1 at aGrowth
  change carry U N=1 at uGrowing
  change carry V (ActualWidth (s+1))=0 at vFlat
  change carry X (ActualWidth (s+2))=0 at xFlat
  change carry Y (ActualWidth (s+3))=0 at yFlat
  rw [vWidth] at vAd vFlat
  rw [xWidth] at xAd xFlat
  rw [yWidth] at yAd yFlat
  have au : ∀ j,j<N → nextColumns A M j=U j := by
    intro j bound
    have step := aMap.2 j (by rw [aTime]; exact bound)
    rw [aTime] at step
    exact step.symm
  have uv : ∀ j,j<K → nextColumns U N j=V j := by
    intro j bound
    have step := uMap.2 j (by rw [vWidth]; exact bound)
    exact step.symm
  have vx : ∀ j,j<K → nextColumns V K j=X j := by
    intro j bound
    have step := vMap.2 j (by rw [xTime,xWidth]; exact bound)
    rw [xTime,vWidth] at step
    exact step.symm
  have xy : ∀ j,j<K → nextColumns X K j=Y j := by
    intro j bound
    have step := xMap.2 j (by rw [yTime,yWidth]; exact bound)
    rw [yTime,xWidth] at step
    exact step.symm
  have ys : ∀ j,j<K → nextColumns Y K j=ActualColumns r j := by
    intro j bound
    have step := yMap.2 j (by rw [rTime]; exact bound)
    rw [rTime,yWidth] at step
    exact step.symm
  have acThree := actual_grow_cell A M 3 (U 3) aAd (by omega)
    aGrowth (au 3 (by omega))
  have acFour := actual_grow_cell A M 4 (U 4) aAd fourM
    aGrowth (au 4 fourN)
  have ucThree := actual_grow_cell U N 3 (V 3) uAd (by omega)
    uGrowing (uv 3 (by omega))
  have ucFour := actual_grow_cell U N 4 (V 4) uAd fourN
    uGrowing (uv 4 fourK)
  have vcThree := actual_flat_cell V K 3 (X 3) vAd (by omega)
    vFlat (vx 3 (by omega))
  have vcFour := actual_flat_cell V K 4 (X 4) vAd fourK
    vFlat (vx 4 fourK)
  have xcThree := actual_flat_cell X K 3 (Y 3) xAd (by omega)
    xFlat (xy 3 (by omega))
  have xcFour := actual_flat_cell X K 4 (Y 4) xAd fourK
    xFlat (xy 4 fourK)
  have ycThree := actual_flat_cell Y K 3 (ActualColumns r 3) yAd (by omega)
    yFlat (ys 3 (by omega))
  have ycFour := actual_flat_cell Y K 4 (ActualColumns r 4) yAd fourK
    yFlat (ys 4 fourK)
  change U 3=11 at uEleven
  change carry U 3=1 at sLowThree
  change V 3=4 at vFour
  change X 3=9 at xNine
  change Y 3=0 at yZero
  change carry V 3=0 at vLow
  change carry X 3=1 at xLow
  change carry Y 3=1 at yLow
  change carry V (K-4)=1 at vNext
  change carry X (K-4)=1 at xNext
  change ActualColumns r 3=1+carry Y (K-4) at sSmall
  have sZeroFour := joined.1
  have yCurrentZero : carry Y (K-4)=0 := by omega
  have vOrdinaryThree := vcThree.ordinary
  have xOrdinaryThree := xcThree.ordinary
  have yOrdinaryThree := ycThree.ordinary
  have uOrdinaryThree := ucThree.ordinary
  have vOrdFour : carry V 4=0 := by omega
  have xOrdFour : carry X 4=1 := by omega
  have yOrdFour : carry Y 4=0 := by omega
  have uOrdFour : carry U 4=1 := by omega
  have yNext := ycFour.hiNextBound
  have yReflection := ycFour.reflected
  have yEmission := ycFour.emitted
  have yFourZero : Y 4=0 := by omega
  have yNextZero : carry Y (K-5)=0 := by omega
  have xBound := xcFour.aBound
  have xNextFive := xcFour.hiNextBound
  have xReflection := xcFour.reflected
  have xEmission := xcFour.emitted
  have xFourNine : X 4=9 := by omega
  have xNextOne : carry X (K-5)=1 := by omega
  have vBound := vcFour.aBound
  have vNextFive := vcFour.hiNextBound
  have vReflection := vcFour.reflected
  have vEmission := vcFour.emitted
  have vCases : V 4=9 ∨ V 4=14 := by omega
  have uInner := ucThree.hiNextBound
  have uNext := ucFour.hiNextBound
  have uDelay := ucThree.delayed
  have uEmission := ucFour.emitted
  have vAtMostEleven : V 4≤11 := by omega
  have vFourNine : V 4=9 := by omega
  have vNextOne : carry V (K-5)=1 := by omega
  have uBound := ucFour.aBound
  have uReflection := ucFour.reflected
  have uCases :
      (U 4=7 ∧ carry U (N-4)=0) ∨
      (U 4=16 ∧ carry U (N-4)=1) := by omega
  have vOrdinaryFour := vcFour.ordinary
  have xOrdinaryFour := xcFour.ordinary
  have yOrdinaryFour := ycFour.ordinary
  have uOrdinaryFour := ucFour.ordinary
  have vOrdFive : carry V 5=0 := by omega
  have xOrdFive : carry X 5=1 := by omega
  have yOrdFive : carry Y 5=0 := by omega
  have aLowThird := low.2.2.2.2.1
  change A 2=3 at aLowThird
  change carry A 3=(A 2+1)/10 at aOrdinary
  have aOrdThree : carry A 3=0 := by omega
  have aOrdinaryThree := acThree.ordinary
  have aInner := acThree.hiNextBound
  have aNext := acFour.hiNextBound
  have aBound := acFour.aBound
  have aReflection := acFour.reflected
  have aDelay := acThree.delayed
  have aEmission := acFour.emitted
  have aOrdinaryFour := acFour.ordinary
  change A 3=8 ∨ A 3=17 at alternatives
  refine ⟨five,widths,entryWidth,vFourNine,xFourNine,yFourZero,
    vNextOne,xNextOne,yNextZero,vOrdFive,xOrdFive,yOrdFive,uOrdFour,?_⟩
  rcases alternatives with aEight | aSeventeen
  · have aOrdFour : carry A 4=0 := by omega
    have uSixteen : U 4=16 := by
      rcases uCases with seven | sixteen <;> omega
    have uInnerOne : carry U (N-4)=1 := by omega
    have aCases :
        (A 4=8 ∧ carry A (M-4)=0) ∨
        (A 4=17 ∧ carry A (M-4)=1) := by omega
    rcases aCases with eight | seventeen
    · exact Or.inl ⟨eight.1,uSixteen,eight.2,uInnerOne,
        by omega,by omega⟩
    · exact Or.inr (Or.inl ⟨seventeen.1,uSixteen,seventeen.2,uInnerOne,
        by omega,by omega⟩)
  · have aOrdFour : carry A 4=1 := by omega
    rcases uCases with seven | sixteen
    · have aNine : A 4=9 := by omega
      have aInnerZero : carry A (M-4)=0 := by omega
      have aNextZero : carry A (M-5)=0 := by omega
      exact Or.inr (Or.inr ⟨aSeventeen,aNine,seven.1,aInnerZero,
        aNextZero,seven.2,by omega,by omega⟩)
    · have aCases :
          (A 4=8 ∧ carry A (M-4)=0) ∨
          (A 4=17 ∧ carry A (M-4)=1) := by omega
      rcases aCases with eight | seventeen
      · exact Or.inl ⟨eight.1,sixteen.1,eight.2,sixteen.2,
          by omega,by omega⟩
      · exact Or.inr (Or.inl ⟨seventeen.1,sixteen.1,seventeen.2,sixteen.2,
          by omega,by omega⟩)

def CountOneTenLowThreeNineZeroEarlierData
    (t L W : Nat) (d e g : Nat → Nat) : Prop :=
  ∃ r count : Nat,
    (t-3=r+3*count ∧ OuterElevenEntry r ∧
      (∀ j,j≤count → ActualHead (r+3*j)=11) ∧
      (∀ j,j<count → ThreeStepElevenReturn (r+3*j)) ∧
      W=ActualWidth r+count ∧ count≤1 ∧
      ((∀ u,u<t-3 → ActualHead u≠11) → r=t-3 ∧ count=0) ∧
      (count=1 → ActualColumns r 1=7 ∧ columnSum g W 1=9 ∧ columnSum d L 0=8) ∧
      (columnSum d L 0=9 → count=0)) ∧
    (count=1 →
      ReturnRows (ActualWidth r) W L
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2))
        (columnSum g W) (columnSum e L) ∧
      ∃ i,ReturnInteriorAt (ActualWidth r) W
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2))
        (columnSum g W) i) ∧
    (count=1 → EntryHistoryData r ∧
      (110≤t → 104≤r ∧ 28≤ActualWidth r)) ∧
    (count=1 →
      ∃ i,ReturnInteriorAt (ActualWidth r) W
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2))
        (columnSum g W) i ∧
      (∀ s,FourteenEntrySecond s r →
        i=2 ∧ FourteenEventStates (ActualWidth s) (ActualWidth r) W
          (ActualColumns s) (ActualColumns (s+1)) (ActualColumns r)
          (ActualColumns (r+1)) (ActualColumns (r+2)) (columnSum g W)) ∧
      (∀ s,TenEntrySecond s r → i=2 ∨ i=4) ∧
      (∀ s,TenEntrySecond s r → i=4 →
        TenFourEventData (ActualWidth s) (ActualWidth r) W
          (ActualColumns s) (ActualColumns (s+1)) (ActualColumns (s+2))
          (ActualColumns (s+3)) (ActualColumns r) (ActualColumns (r+1))
          (ActualColumns (r+2)) (columnSum g W)) ∧
      ∀ s,TenEntrySecond s r → i=2 →
        TenTwoExitColumnsAt (ActualWidth s) (ActualWidth r) W
          (ActualColumns s) (ActualColumns (s+1)) (ActualColumns (s+2))
          (ActualColumns (s+3)) (ActualColumns r) (ActualColumns (r+1)) ∧
        TenTwoPastAt s r W ∧
        ∀ a, (s=a+1 ∧ ActualHead a=9 ∧ ActualGrowth a=1 ∧
          ActualWidth s=ActualWidth a+1) → TenFreshNineAt a s ∧ TenFreshPredecessorAt a s ∧ TenFreshTwoDataAt a s ∧ TenFreshGrowingDataAt a s ∧
          (∀ bit,bit<2 → ActualColumns a 2=2+bit →
            TenFreshLowHistoryAt a s r W bit) ∧
          (ActualColumns a 2=3 →
            TenLowThreeNineZeroEarlierAt a s r W L i (columnSum g W) (columnSum e L)))



theorem refine_supplied_count_one_ten_low_three_nine_zero_earlier
    (t L W : Nat) (d e g : Nat → Nat)
    (held : CountOneTenLowThreeNineZeroData t L W d e g) :
    CountOneTenLowThreeNineZeroData t L W d e g ∧
      CountOneTenLowThreeNineZeroEarlierData t L W d e g := by
  refine ⟨held,?_⟩
  obtain ⟨r,count,whole,interior,history,enriched⟩ := held
  refine ⟨r,count,whole,interior,history,?_⟩
  intro one
  obtain ⟨i,event,fourteen,ten,four,two⟩ := enriched one
  refine ⟨i,event,fourteen,ten,four,?_⟩
  intro s entry atTwo
  obtain ⟨columns,past,fresh⟩ := two s entry atTwo
  refine ⟨columns,past,?_⟩
  intro a origin
  obtain ⟨nine,previous,twoPrior,growing,low,endpoint⟩ := fresh a origin
  refine ⟨nine,previous,twoPrior,growing,low,?_⟩
  intro third
  exact same_supplied_ten_low_three_nine_zero_earlier a s r W L i
    (columnSum g W) (columnSum e L) (endpoint third)

theorem refine_supplied_c12_ten_low_three_nine_zero_earlier
    (t L W : Nat) (d e g : Nat → Nat)
    (held : CountOneTenFreshLowData t L W d e g) :
    CountOneTenFreshLowData t L W d e g ∧
      CountOneTenLowThreeEndpointData t L W d e g ∧
      CountOneTenLowThreeSmallEndpointData t L W d e g ∧
      CountOneTenLowThreeResidualData t L W d e g ∧
      CountOneTenLowThreeTerminalGuardData t L W d e g ∧
      CountOneTenLowThreeNineZeroData t L W d e g ∧
      CountOneTenLowThreeNineZeroEarlierData t L W d e g := by
  have prior := refine_supplied_c12_ten_low_three_nine_zero
    t L W d e g held
  have refined := refine_supplied_count_one_ten_low_three_nine_zero_earlier
    t L W d e g prior.2.2.2.2.2
  exact ⟨held,prior.2.1,prior.2.2.1,prior.2.2.2.1,
    prior.2.2.2.2.1,refined.1,refined.2⟩

end Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeNineZeroEarlier
