import P196.Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeSmallEndpoint

/-!
SOURCE_ONLY_UNCOMPILED.
Retain the SAME supplied C12 endpoint and its stronger six/fifteen exclusion.
The residual coefficient list is necessary, not an occurrence assertion.
The genuine X3=9 alias is retained through the original endpoint. Only its
next reflected zero cut is removed in the stated A3=8/17 subcase.
No new selector, raw endpoint premise, transport, or native computation.
-/
namespace Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeResidual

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

private theorem sixteen_small_third_endpoint_impossible
    (K W L : Nat) (S P R Q B : Nat → Nat) (i : Nat)
    (rows : ReturnRows K W L S P R Q B)
    (interior : ReturnInteriorAt K W S P R Q i)
    (sSecond : S 2=16) (pSecond : P 2=14) (sThird : S 3≤2) :
    False := by
  have iTwo : i=2 := by
    have lower := interior.1
    apply Classical.byContradiction
    intro different
    have later : 2<i := by omega
    have earlier := (interior.2.2.2.2.1 2 (by decide) later).1
    omega
  rw [iTwo] at interior
  obtain ⟨sAd,pAd,rAd,qAd,bAd,kw,wl,sGrowing,pFlat,rFlat,qGrowing,bFlat,
    mapS,mapP,mapR,mapQ,sHead,sOne,pHead,pOne,rHead,rOne,qHead,qOne,
    pOuter,rOuter,guard,nonlow,cells⟩ := rows
  obtain ⟨lower,inside,gap,even,eventPrefix,sourcePrefix,pLoTwo,pHiTwo,
    rLoTwo,rHiTwo,qLoTwo,pLower,pUpper,rLower,qUpper,pInner,rInner,
    rEquation,qEquation,qNotThree,qNotEight,fifteenGuard,seventeenGuard⟩ :=
    interior
  have roomS : 3<K := by omega
  have roomP : 3<W := by omega
  have roomR : 3<W := by omega
  have sIndex : K-1-3=K-4 := by omega
  have sPreviousIndex : K-1-2=K-3 := by omega
  have pIndex : W-1-3=W-4 := by omega
  have eventIndex : W-1-2=W-3 := by omega
  rw [eventIndex] at pInner rInner rEquation qEquation

  -- The true S source supplies both quotients and its delayed high digit.
  have sOrdinary := (folded_carry_transition S K 2 (by omega)
    sAd.2.2.2.1).1
  have sLowTwoBound := carry_bounded S K sAd.2.2.1 2 (by omega)
  have sLowThree : carry S 3=1 := by omega
  have sReflected := (folded_carry_transition S K 3 roomS sAd.2.2.2.1).2
  rw [sIndex] at sReflected
  have sigmaBound := carry_bounded S K sAd.2.2.1 (K-4) (by omega)
  have sHighThree : carry S (K-3)=0 := by omega
  have sDelay := folded_delay_update S K 2 (by omega) sAd.2.2.2.1
  rw [sPreviousIndex] at sDelay
  have delayedSix : extended S K (K-3)=6 := by omega
  have pEmission := folded_emission_overflow S K 3 roomS sGrowing
  rw [mapS 3 roomP] at pEmission
  have pThird : P 3=S 3+7 := by omega
  have pSmall : P 3≤9 := by omega

  -- The original first-boundary equations supply the required P/R cuts.
  have rNine : R 2=9 := by omega
  have pHighThree : carry P (W-3)=1 := by omega
  have rHighThree : carry R (W-3)=1 := by omega
  have pReflected := (folded_carry_transition P W 3 roomP pAd.2.2.2.1).2
  rw [pIndex] at pReflected
  have pInnerFour := carry_bounded P W pAd.2.2.1 (W-4) (by omega)
  have pNine : P 3=9 := by omega
  have pHighFour : carry P (W-4)=1 := by omega
  have pOrdinary := (folded_carry_transition P W 2 (by omega)
    pAd.2.2.2.1).1
  have pLowThree : carry P 3=1 := by omega

  -- Keep the genuine coefficient9/1/1 alias through the actual flat map.
  have rEmission := folded_emission_no_overflow P W 3 roomP
    pAd.2.2.2.1 pFlat
  rw [pIndex,mapP 3 roomR] at rEmission
  have rZero : R 3=0 := by omega
  have rReflected := (folded_carry_transition R W 3 roomR rAd.2.2.2.1).2
  rw [pIndex] at rReflected
  have rInnerFour := carry_bounded R W rAd.2.2.1 (W-4) (by omega)
  omega

def TenLowThreeRemainingAt (a : Nat) : Prop :=
  ActualColumns a 3=1 ∨ ActualColumns a 3=2 ∨
  ActualColumns a 3=3 ∨ ActualColumns a 3=4 ∨
  ActualColumns a 3=7 ∨ ActualColumns a 3=8 ∨
  ActualColumns a 3=9 ∨ ActualColumns a 3=10 ∨
  ActualColumns a 3=11 ∨ ActualColumns a 3=12 ∨
  ActualColumns a 3=13 ∨ ActualColumns a 3=16 ∨
  ActualColumns a 3=17 ∨ ActualColumns a 3=18

def TenLowThreeGrowingModesAt (a s : Nat) : Prop :=
  let A := ActualColumns a
  let U := ActualColumns s
  let V := ActualColumns (s+1)
  let M := ActualWidth a
  V 2=9 ∧ carry A (M-4)≤1 ∧
  ((A 3=1 ∨ A 3=10) → U 3=4 ∧ V 3=6) ∧
  ((A 3=2 ∨ A 3=11) → U 3=5 ∧ V 3=7) ∧
  ((A 3=3 ∨ A 3=12) → U 3=6 ∧ V 3=8) ∧
  ((A 3=4 ∨ A 3=13) → U 3=7 ∧ V 3=9) ∧
  ((A 3=7 ∨ A 3=16) → U 3=10 ∧ V 3=3) ∧
  ((A 3=8 ∨ A 3=17) → U 3=11 ∧ V 3=4) ∧
  (A 3=18 → U 3=12 ∧ V 3=5) ∧
  (A 3=9 →
    carry A (M-3)=carry A (M-4) ∧
    U 3=12+carry A (M-4) ∧ V 3=5+carry A (M-4))

private theorem actual_low_three_remaining
    (a s r W : Nat)
    (fresh : TenFreshNineFourthAt a s r W)
    (low : TenFreshLowHistoryAt a s r W 1)
    (removed : ¬(ActualColumns a 3=6 ∨ ActualColumns a 3=15)) :
    TenLowThreeRemainingAt a := by
  have held := fresh.1
  have five := held.1.2.1
  have noFive := fresh.2.2.1
  obtain ⟨_held,_past,_clock,_bit,currentThird,
    d,e,f,h,history,current,firstStep,secondStep,thirdStep⟩ := low
  let M := ActualWidth a
  let B := columnSum e M
  have room : 3<M := by
    change 5≤M at five
    omega
  have bAd : Admissible M B :=
    canonical_admissible _ _ _ history.first
  have aAd : Admissible M (columnSum d M) :=
    canonical_admissible _ _ _ history.current
  have aColumn := current.2.2.1 3 room
  have bMap : nextColumns B M 3=ActualColumns a 3 :=
    (history.first_columns 3 room).trans aColumn
  have cell := actual_flat_cell B M 3 (ActualColumns a 3)
    bAd room history.first_mode bMap
  have bLow : carry B 3=1 := history.first_lower.2.2
  have bHigh : carry B (M-3)=0 := by
    simpa using history.first_reverse.2.2
  have emitted := cell.emitted
  have reflected := cell.reflected
  have nextBound := cell.hiNextBound
  have bBound := cell.aBound
  rw [bLow] at emitted
  rw [bHigh] at reflected
  have positive : 1≤ActualColumns a 3 := by
    by_cases alias : B 3=9
    · omega
    · have small : B 3≤8 := by omega
      omega
  have upper := aAd.2.2.1 3 room
  rw [aColumn] at upper
  have notSix : ActualColumns a 3≠6 := by
    intro six
    exact removed (Or.inl six)
  have notFifteen : ActualColumns a 3≠15 := by
    intro fifteen
    exact removed (Or.inr fifteen)
  dsimp only [TenLowThreeRemainingAt]
  omega

private theorem actual_low_three_growing_modes
    (a s r W : Nat)
    (fresh : TenFreshNineFourthAt a s r W)
    (low : TenFreshLowHistoryAt a s r W 1) :
    TenLowThreeGrowingModesAt a s := by
  have fourth := fresh.2.1
  have history := fourth.1
  have entry := fourth.2.1
  have held := fresh.1
  have five := held.1.2.1
  have nine := held.1.1.1
  obtain ⟨asTime,widths,room,aHead,aGrowth,aSecond,aLowOne,aLowTwo,aHighOne,
    aBetaTwo,aBetaThree,aCuts,aDelay,aAffine,aAlternatives,aNonNine,
    sSecond,sLowTwo,sHighOne,sThird,sLowThree,sRefTwo,nextShift,
    aReflected,aOrdinary,aDelayed,oneEmitted,twoEmitted⟩ := nine
  have entryTime := entry.1.1
  have uGrowing := entry.1.2.2.2.2.2.2.1
  let M := ActualWidth a
  let N := ActualWidth s
  let A := ActualColumns a
  let U := ActualColumns s
  let V := ActualColumns (s+1)
  have aAd := history.2.1 a (by omega)
  have uAd := history.2.1 s (by omega)
  have aMap := history.2.2.1 a (by omega)
  have uMap := history.2.2.1 s (by omega)
  have aTime : a+1=s := by omega
  have aRoom : 3<M := by
    change 5≤M at five
    omega
  have uRoom : 3<N := by
    change N=M+1 at widths
    omega
  change carry A M=1 at aGrowth
  change carry U N=1 at uGrowing
  have vWidth : ActualWidth (s+1)=N+1 := by
    have step := uMap.1
    rw [nextWidth,uGrowing] at step
    simp only [Nat.one_ne_zero,if_false] at step
    exact step
  have au : nextColumns A M 3=U 3 := by
    have step := aMap.2 3 (by rw [aTime]; exact uRoom)
    rw [aTime] at step
    exact step.symm
  have uvTwo : nextColumns U N 2=V 2 := by
    have step := uMap.2 2 (by rw [vWidth]; omega)
    exact step.symm
  have uvThree : nextColumns U N 3=V 3 := by
    have step := uMap.2 3 (by rw [vWidth]; omega)
    exact step.symm
  have ac := actual_grow_cell A M 3 (U 3) aAd aRoom aGrowth au
  have ucTwo := actual_grow_cell U N 2 (V 2) uAd (by omega) uGrowing uvTwo
  have ucThree := actual_grow_cell U N 3 (V 3) uAd uRoom uGrowing uvThree
  have aThree := low.2.2.2.2.1
  change A 2=3 at aThree
  change carry A 3=(A 2+1)/10 at aOrdinary
  change carry A 3=carry A (M-2) at aCuts
  change A 2+8=U 2+9*carry A (M-2) at aAffine
  change extended A M (M-3)=(A 2+carry A (M-3))%10 at aDelayed
  change carry U 3=1 at sLowThree
  change V 2+2=U 2 at nextShift
  have aLowZero : carry A 3=0 := by omega
  have uTwo : U 2=11 := by omega
  have vNine : V 2=9 := by omega
  have aReverse := ac.reflected
  have aInner := ac.hiNextBound
  have aEmission := ac.emitted
  rw [aLowZero,aDelayed] at aEmission
  have uReverse := ucThree.reflected
  have uInner := ucThree.hiNextBound
  have uDelay := ucTwo.delayed
  have uEmission := ucThree.emitted
  rw [sLowThree,uDelay] at uEmission
  refine ⟨vNine,aInner,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro alternatives
    rcases alternatives with one | ten <;> omega
  · intro alternatives
    rcases alternatives with two | eleven <;> omega
  · intro alternatives
    rcases alternatives with three | twelve <;> omega
  · intro alternatives
    rcases alternatives with four | thirteen <;> omega
  · intro alternatives
    rcases alternatives with seven | sixteen <;> omega
  · intro alternatives
    rcases alternatives with eight | seventeen <;> omega
  · intro eighteen
    omega
  · intro nine
    omega


def TenLowThreePhysicalTailAt (s r W : Nat) : Prop :=
  let K := ActualWidth r
  let V := ActualColumns (s+1)
  let X := ActualColumns (s+2)
  let Y := ActualColumns (s+3)
  let S := ActualColumns r
  let P := ActualColumns (r+1)
  3<K ∧ 3≤V 3 ∧ V 3≤9 ∧
  ActualWidth (s+1)=K ∧ ActualWidth (s+2)=K ∧ ActualWidth (s+3)=K ∧
  carry V 3=0 ∧ carry V (K-3)=0 ∧ carry X 3=1 ∧ carry Y 3=1 ∧
  carry V (K-4)≤1 ∧ carry X (K-4)≤1 ∧
  carry Y (K-4)≤1 ∧ carry S (K-4)≤1 ∧
  carry X (K-3)≤1 ∧ carry Y (K-3)≤1 ∧
  X 3=2*(V 3)+carry V (K-4) ∧
  carry X (K-3)=(X 3+carry X (K-4))/10 ∧
  Y 3=(X 3+1)%10+(X 3+carry X (K-4))%10 ∧
  carry Y (K-3)=(Y 3+carry Y (K-4))/10 ∧
  S 3=(Y 3+1)%10+(Y 3+carry Y (K-4))%10 ∧
  Y 2=17+carry X (K-3) ∧
  S 2=15+2*carry X (K-3)+carry Y (K-3) ∧
  P 2+10*carry S 3=S 2+7+carry S (K-2) ∧
  carry S 3=S 2/10 ∧
  carry S (K-2)=(S 2+carry S (K-3))/10 ∧
  carry S (K-3)=(S 3+carry S (K-4))/10 ∧
  (S 2=7 ∨ S 2=8 ∨ S 2=9 ∨ S 2=16 ∨ S 2=17 ∨ S 2=18)

private theorem actual_low_three_physical_tail
    (s r W : Nat)
    (history : EntryHistoryData r) (entry : TenEntrySecond s r)
    (columns : TenTwoExitColumnsAt (ActualWidth s) (ActualWidth r) W
      (ActualColumns s) (ActualColumns (s+1)) (ActualColumns (s+2))
      (ActualColumns (s+3)) (ActualColumns r) (ActualColumns (r+1)))
    (vNine : ActualColumns (s+1) 2=9)
    (vLower : 3≤ActualColumns (s+1) 3)
    (vUpper : ActualColumns (s+1) 3≤9) :
    TenLowThreePhysicalTailAt s r W := by
  obtain ⟨room,width,kWidth,uSecond,vCases,uAffine,uCuts,uDelay,uRefTwo,
    uRefThree,uCases,vLow,vHigh,xLow,yLow,xSecond,yEquation,sEquation,
    pEquation,sOrdinary,sReflected,pLower,pUpper,sCases⟩ := columns
  obtain ⟨route,vSecond,vInner,xSecondEntry,xInner,ySecond,yInner,source⟩ :=
    entry
  obtain ⟨time,uHead,vHead,xHead,yHead,sHead,uGrowing,vFlat,xFlat,yFlat,
    vOuter,xOuter,yOuter,entryWidth⟩ := route
  let K := ActualWidth r
  let V := ActualColumns (s+1)
  let X := ActualColumns (s+2)
  let Y := ActualColumns (s+3)
  let S := ActualColumns r
  have vAd := history.2.1 (s+1) (by omega)
  have xAd := history.2.1 (s+2) (by omega)
  have yAd := history.2.1 (s+3) (by omega)
  have sAd := history.2.1 r (Nat.le_refl r)
  have uMap := history.2.2.1 s (by omega)
  have vMap := history.2.2.1 (s+1) (by omega)
  have xMap := history.2.2.1 (s+2) (by omega)
  have yMap := history.2.2.1 (s+3) (by omega)
  change carry (ActualColumns s) (ActualWidth s)=1 at uGrowing
  change carry V (ActualWidth (s+1))=0 at vFlat
  change carry X (ActualWidth (s+2))=0 at xFlat
  change carry Y (ActualWidth (s+3))=0 at yFlat
  change Admissible K S at sAd
  have vWidth : ActualWidth (s+1)=K := by
    have step := uMap.1
    rw [nextWidth,uGrowing] at step
    simp only [Nat.one_ne_zero,if_false] at step
    change ActualWidth s+1=K at width
    omega
  have xTime : (s+1)+1=s+2 := by omega
  have yTime : (s+2)+1=s+3 := by omega
  have rTime : (s+3)+1=r := by omega
  have xWidth : ActualWidth (s+2)=K := by
    have step := vMap.1
    rw [xTime,nextWidth,vFlat] at step
    simp only [if_true] at step
    omega
  have yWidth : ActualWidth (s+3)=K := by
    have step := xMap.1
    rw [yTime,nextWidth,xFlat] at step
    simp only [if_true] at step
    omega
  rw [vWidth] at vAd vFlat
  rw [xWidth] at xAd xFlat
  rw [yWidth] at yAd yFlat
  have fourthRoom : 3<K := by
    change ActualWidth s+1=K at width
    omega
  have vx : nextColumns V K 3=X 3 := by
    have step := vMap.2 3 (by rw [xTime,xWidth]; exact fourthRoom)
    rw [xTime,vWidth] at step
    exact step.symm
  have xy : nextColumns X K 3=Y 3 := by
    have step := xMap.2 3 (by rw [yTime,yWidth]; exact fourthRoom)
    rw [yTime,xWidth] at step
    exact step.symm
  have ys : nextColumns Y K 3=S 3 := by
    have step := yMap.2 3 (by rw [rTime]; exact fourthRoom)
    rw [rTime,yWidth] at step
    exact step.symm
  have vc := actual_flat_cell V K 3 (X 3) vAd fourthRoom vFlat vx
  have xc := actual_flat_cell X K 3 (Y 3) xAd fourthRoom xFlat xy
  have yc := actual_flat_cell Y K 3 (S 3) yAd fourthRoom yFlat ys
  change V 2=9 at vNine
  change 3≤V 3 at vLower
  change V 3≤9 at vUpper
  change carry V 3=0 at vLow
  change carry V (K-3)=0 at vHigh
  change carry X 3=1 at xLow
  change carry Y 3=1 at yLow
  change Y 2+19=4*(V 2)+carry X (K-3) at yEquation
  change S 2+19=2*(Y 2)+carry Y (K-3) at sEquation
  change ActualColumns (r+1) 2+10*carry S 3=
    S 2+7+carry S (K-2) at pEquation
  change carry S 3=S 2/10 at sOrdinary
  change carry S (K-2)=(S 2+carry S (K-3))/10 at sReflected
  have vEmission := vc.emitted
  have vReverse := vc.reflected
  have vNextBound := vc.hiNextBound
  rw [vLow] at vEmission
  rw [vHigh] at vReverse
  have xThird : X 3=2*(V 3)+carry V (K-4) := by omega
  have xReverse := xc.reflected
  have xEmission := xc.emitted
  rw [xLow] at xEmission
  have yReverse := yc.reflected
  have yEmission := yc.emitted
  rw [yLow] at yEmission
  have ySecondExact : Y 2=17+carry X (K-3) := by omega
  have sSecondExact :
      S 2=15+2*carry X (K-3)+carry Y (K-3) := by omega
  have sNextBound := carry_bounded S K sAd.2.2.1 (K-4) (by omega)
  have sReverse := (folded_carry_transition S K 3 fourthRoom
    sAd.2.2.2.1).2
  have reflectedIndex : K-1-3=K-4 := by omega
  rw [reflectedIndex] at sReverse
  exact ⟨fourthRoom,vLower,vUpper,vWidth,xWidth,yWidth,vLow,vHigh,
    xLow,yLow,vNextBound,xc.hiNextBound,yc.hiNextBound,sNextBound,
    xc.hiBound,yc.hiBound,xThird,xReverse,xEmission,yReverse,yEmission,
    ySecondExact,sSecondExact,pEquation,sOrdinary,sReflected,sReverse,sCases⟩

def TenLowThreeNineAliasEndpointAt (s r W i : Nat) : Prop :=
  let K := ActualWidth r
  let V := ActualColumns (s+1)
  let X := ActualColumns (s+2)
  let Y := ActualColumns (s+3)
  let S := ActualColumns r
  let P := ActualColumns (r+1)
  let R := ActualColumns (r+2)
  i=2 ∧ V 3=4 ∧ carry V (K-4)=1 ∧
  X 3=9 ∧ carry X (K-4)=1 ∧ carry X (K-3)=1 ∧
  Y 3=0 ∧ carry Y (K-3)=0 ∧ Y 2=18 ∧ S 2=17 ∧ P 2=15 ∧
  carry Y (K-4)≤1 ∧ S 3=1+carry Y (K-4) ∧
  carry S (K-3)=0 ∧ P 3=S 3+8 ∧ (P 3=9 ∨ P 3=10) ∧
  carry P (W-3)+carry R (W-3)≤1

private theorem actual_nine_alias_endpoint
    (s r W L i : Nat) (Q B : Nat → Nat)
    (rows : ReturnRows (ActualWidth r) W L
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q B)
    (interior : ReturnInteriorAt (ActualWidth r) W
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q i)
    (tail : TenLowThreePhysicalTailAt s r W)
    (vFour : ActualColumns (s+1) 3=4)
    (vNext : carry (ActualColumns (s+1)) (ActualWidth r-4)=1) :
    TenLowThreeNineAliasEndpointAt s r W i := by
  let K := ActualWidth r
  let V := ActualColumns (s+1)
  let X := ActualColumns (s+2)
  let Y := ActualColumns (s+3)
  let S := ActualColumns r
  let P := ActualColumns (r+1)
  let R := ActualColumns (r+2)
  obtain ⟨room,vLower,vUpper,vWidth,xWidth,yWidth,vLow,vHigh,xLow,yLow,
    vNextBound,xNextBound,yNextBound,sNextBound,xHiBound,yHiBound,
    xThird,xReverse,yThird,yReverse,sThird,ySecond,sSecond,pEquation,
    sOrdinary,sReflected,sReverse,sCases⟩ := tail
  change 3<K at room
  change V 3=4 at vFour
  change carry V (K-4)=1 at vNext
  change carry X (K-4)≤1 at xNextBound
  change carry Y (K-4)≤1 at yNextBound
  change carry S (K-4)≤1 at sNextBound
  change carry Y (K-3)≤1 at yHiBound
  change X 3=2*(V 3)+carry V (K-4) at xThird
  change carry X (K-3)=(X 3+carry X (K-4))/10 at xReverse
  change Y 3=(X 3+1)%10+(X 3+carry X (K-4))%10 at yThird
  change carry Y (K-3)=(Y 3+carry Y (K-4))/10 at yReverse
  change S 3=(Y 3+1)%10+(Y 3+carry Y (K-4))%10 at sThird
  change Y 2=17+carry X (K-3) at ySecond
  change S 2=15+2*carry X (K-3)+carry Y (K-3) at sSecond
  change P 2+10*carry S 3=S 2+7+carry S (K-2) at pEquation
  change carry S 3=S 2/10 at sOrdinary
  change carry S (K-2)=(S 2+carry S (K-3))/10 at sReflected
  change carry S (K-3)=(S 3+carry S (K-4))/10 at sReverse
  have xNine : X 3=9 := by omega
  have xNextOne : carry X (K-4)=1 := by
    apply Classical.byContradiction
    intro different
    have xZero : carry X (K-4)=0 := by omega
    have xHighZero : carry X (K-3)=0 := by omega
    have yNine : Y 3=9 := by omega
    have sSixteen : S 2=16 := by
      rcases sCases with h7 | h8 | h9 | h16 | h17 | h18 <;> omega
    have yHighOne : carry Y (K-3)=1 := by omega
    have yNextOne : carry Y (K-4)=1 := by omega
    have sZero : S 3=0 := by omega
    have sHighZero : carry S (K-3)=0 := by omega
    have pFourteen : P 2=14 := by omega
    exact sixteen_small_third_endpoint_impossible K W L S P R Q B i
      rows interior sSixteen pFourteen (by omega)
  have xHighOne : carry X (K-3)=1 := by omega
  have yZero : Y 3=0 := by omega
  have yHighZero : carry Y (K-3)=0 := by omega
  have yEighteen : Y 2=18 := by omega
  have sSeventeen : S 2=17 := by omega
  have sSmall : S 3=1+carry Y (K-4) := by omega
  have sHighZero : carry S (K-3)=0 := by omega
  have pFifteen : P 2=15 := by omega
  have iTwo : i=2 := by
    have lower := interior.1
    apply Classical.byContradiction
    intro different
    have later : 2<i := by omega
    have eventPrefix := (interior.2.2.2.2.1 2 (by decide) later).1
    change P 2=9 at eventPrefix
    omega
  rw [iTwo] at interior
  obtain ⟨sAd,pAd,rAd,qAd,bAd,kw,wl,sGrowing,pFlat,rFlat,qGrowing,bFlat,
    mapS,mapP,mapR,mapQ,sHead,sOne,pHead,pOne,rHead,rOne,qHead,qOne,
    pOuter,rOuter,guard,nonlow,cells⟩ := rows
  change K+1=W at kw
  have pRoom : 3<W := by omega
  have sourceIndex : K-1-2=K-3 := by omega
  have sDelay := folded_delay_update S K 2 (by omega) sAd.2.2.2.1
  rw [sourceIndex] at sDelay
  have delayedSeven : extended S K (K-3)=7 := by omega
  have sLowThree : carry S 3=1 := by omega
  have pEmission := folded_emission_overflow S K 3 room sGrowing
  rw [mapS 3 pRoom] at pEmission
  have pThird : P 3=S 3+8 := by omega
  have pModes : P 3=9 ∨ P 3=10 := by omega
  obtain ⟨lower,inside,gap,even,eventPrefix,sourcePrefix,pLoTwo,pHiTwo,
    rLoTwo,rHiTwo,qLoTwo,pLower,pUpper,rLower,qUpper,pInner,rInner,
    rEquation,qEquation,qNotThree,qNotEight,fifteenGuard,seventeenGuard⟩ :=
    interior
  have fifteen := fifteenGuard pFifteen
  have eventIndex : W-1-2=W-3 := by omega
  rw [eventIndex] at fifteen
  exact ⟨iTwo,vFour,vNext,xNine,xNextOne,xHighOne,yZero,yHighZero,
    yEighteen,sSeventeen,pFifteen,yNextBound,sSmall,sHighZero,
    pThird,pModes,fifteen⟩


def TenLowThreeResidualAt
    (a s r W L i : Nat) (Q B : Nat → Nat) : Prop :=
  (TenLowThreeOutletEndpointAt a s r W L i Q B ∧
    ¬(ActualColumns a 3=6 ∨ ActualColumns a 3=15)) ∧
  TenLowThreeRemainingAt a ∧ TenLowThreeGrowingModesAt a s ∧
  TenLowThreePhysicalTailAt s r W ∧
  ((ActualColumns a 3=8 ∨ ActualColumns a 3=17) →
    carry (ActualColumns (s+1)) (ActualWidth r-4)=1 →
    TenLowThreeNineAliasEndpointAt s r W i)

theorem same_supplied_ten_low_three_residual
    (a s r W L i : Nat) (Q B : Nat → Nat)
    (held : TenLowThreeOutletEndpointAt a s r W L i Q B ∧
      ¬(ActualColumns a 3=6 ∨ ActualColumns a 3=15)) :
    TenLowThreeResidualAt a s r W L i Q B := by
  have inputs := held.1.1.1.1.1
  have fresh := inputs.1
  have low := inputs.2.1
  have rows := held.1.2.1
  have interior := held.1.2.2.1
  have remaining := actual_low_three_remaining a s r W fresh low held.2
  have growing := actual_low_three_growing_modes a s r W fresh low
  have modes := growing
  obtain ⟨vNine,aNextBound,oneTen,twoEleven,threeTwelve,fourThirteen,
    sevenSixteen,eightSeventeen,eighteen,nine⟩ := modes
  have vLower : 3≤ActualColumns (s+1) 3 := by
    rcases remaining with h1 | h2 | h3 | h4 | h7 | h8 | h9 |
      h10 | h11 | h12 | h13 | h16 | h17 | h18
    · have pair := oneTen (Or.inl h1)
      omega
    · have pair := twoEleven (Or.inl h2)
      omega
    · have pair := threeTwelve (Or.inl h3)
      omega
    · have pair := fourThirteen (Or.inl h4)
      omega
    · have pair := sevenSixteen (Or.inl h7)
      omega
    · have pair := eightSeventeen (Or.inl h8)
      omega
    · have alias := nine h9
      omega
    · have pair := oneTen (Or.inr h10)
      omega
    · have pair := twoEleven (Or.inr h11)
      omega
    · have pair := threeTwelve (Or.inr h12)
      omega
    · have pair := fourThirteen (Or.inr h13)
      omega
    · have pair := sevenSixteen (Or.inr h16)
      omega
    · have pair := eightSeventeen (Or.inr h17)
      omega
    · have pair := eighteen h18
      omega
  have fourth := fresh.2.1
  obtain ⟨history,entry,columns,upperEight,upperNine,affine⟩ := fourth
  have tail := actual_low_three_physical_tail s r W history entry columns
    vNine vLower (upperNine vNine)
  refine ⟨held,remaining,growing,tail,?_⟩
  intro alternatives vNext
  have vFour := (eightSeventeen alternatives).2
  exact actual_nine_alias_endpoint s r W L i Q B
    rows interior tail vFour vNext

def CountOneTenLowThreeResidualData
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
            TenLowThreeResidualAt a s r W L i (columnSum g W) (columnSum e L)))

theorem refine_supplied_count_one_ten_low_three_residual
    (t L W : Nat) (d e g : Nat → Nat)
    (held : CountOneTenLowThreeSmallEndpointData t L W d e g) :
    CountOneTenLowThreeSmallEndpointData t L W d e g ∧
      CountOneTenLowThreeResidualData t L W d e g := by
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
  exact same_supplied_ten_low_three_residual a s r W L i
    (columnSum g W) (columnSum e L) (endpoint third)

theorem refine_supplied_c12_ten_low_three_residual
    (t L W : Nat) (d e g : Nat → Nat)
    (held : CountOneTenFreshLowData t L W d e g) :
    CountOneTenFreshLowData t L W d e g ∧
      CountOneTenLowThreeEndpointData t L W d e g ∧
      CountOneTenLowThreeSmallEndpointData t L W d e g ∧
      CountOneTenLowThreeResidualData t L W d e g := by
  have prior := refine_supplied_c12_ten_low_three_small_endpoint
    t L W d e g held
  have enriched := refine_supplied_count_one_ten_low_three_residual
    t L W d e g prior.2.2
  exact ⟨held,prior.2.1,enriched.1,enriched.2⟩

end Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeResidual
