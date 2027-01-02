import P196.Direct196Nongrowth.ThreeEntryElevenReturnSixteenThirdProfile
import P196.Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeResidual

/-! SOURCE_ONLY_UNCOMPILED. SAME A3=7/16 supplies V3=3.
Both S3=7/8 alternatives survive. No new caller assumption. -/
namespace Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeSevenSixteen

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

open Direct196Nongrowth.ThreeEntryElevenReturnSixteenThirdProfile
open Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeResidual

def TenLowThreeSevenSixteenAt (s r W i : Nat) : Prop :=
  let K := ActualWidth r
  let V := ActualColumns (s+1)
  let X := ActualColumns (s+2)
  let Y := ActualColumns (s+3)
  let S := ActualColumns r
  let P := ActualColumns (r+1)
  K+1=W ∧ i=2 ∧ V 3=3 ∧ carry V (K-4)=0 ∧
  X 3=6 ∧ carry X (K-3)=0 ∧ carry X (K-4)=0 ∧
  Y 3=13 ∧ carry Y (K-3)=1 ∧ Y 2=17 ∧
  S 2=16 ∧ P 2=14 ∧ carry S 3=1 ∧ carry S (K-3)=0 ∧
  ((S 3=7 ∧ P 3=14 ∧ carry Y (K-4)=0) ∨
   (S 3=8 ∧ P 3=15 ∧ carry Y (K-4)=1))

private theorem actual_v_three_profile
    (s r W L i : Nat) (Q B : Nat → Nat)
    (rows : ReturnRows (ActualWidth r) W L
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q B)
    (interior : ReturnInteriorAt (ActualWidth r) W
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q i)
    (tail : TenLowThreePhysicalTailAt s r W)
    (vThree : ActualColumns (s+1) 3=3) :
    TenLowThreeSevenSixteenAt s r W i := by
  let K := ActualWidth r
  let V := ActualColumns (s+1)
  let X := ActualColumns (s+2)
  let Y := ActualColumns (s+3)
  let S := ActualColumns r
  let P := ActualColumns (r+1)
  let R := ActualColumns (r+2)
  have width := rows.2.2.2.2.2.1
  change K+1=W at width
  obtain ⟨room,vLower,vUpper,vWidth,xWidth,yWidth,vLow,vHigh,xLow,yLow,
    vNextBound,xNextBound,yNextBound,sNextBound,xHiBound,yHiBound,
    xThird,xReverse,yThird,yReverse,sThird,ySecond,sSecond,pEquation,
    sOrdinary,sReflected,sReverse,sCases⟩ := tail
  change V 3=3 at vThree
  change carry V (K-4)≤1 at vNextBound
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
  have xRange : 6≤X 3 ∧ X 3≤7 := by omega
  have xHighZero : carry X (K-3)=0 := by omega
  have yLinear : Y 3=2*(X 3)+1+carry X (K-4) := by omega
  have yRange : 13≤Y 3 ∧ Y 3≤16 := by omega
  have sLinear : S 3+20=2*(Y 3)+1+carry Y (K-4) := by omega
  have sUpper : S 3≤14 := by omega
  have sSixteen : S 2=16 := by
    rcases sCases with h7 | h8 | h9 | h16 | h17 | h18 <;> omega
  have yHighOne : carry Y (K-3)=1 := by omega
  have sLowOne : carry S 3=1 := by omega
  have sHighBound : carry S (K-3)≤1 := by omega
  have sRefTwo : carry S (K-2)=1 := by omega
  have pFourteen : P 2=14 := by omega
  have profile := same_sixteen_fourteen_third_profile K W L S P R Q B i
    rows interior sSixteen pFourteen
  have sSmall : S 3=7 ∨ S 3=8 := by
    rcases profile.2.2 with h7 | h8 | h16 | h17 | h18 <;> omega
  have yThirteen : Y 3=13 := by omega
  have xSix : X 3=6 := by omega
  have xNextZero : carry X (K-4)=0 := by omega
  have vNextZero : carry V (K-4)=0 := by omega
  have ySeventeen : Y 2=17 := by omega
  have sHighZero : carry S (K-3)=0 := by omega
  have ports :
      (S 3=7 ∧ P 3=14 ∧ carry Y (K-4)=0) ∨
      (S 3=8 ∧ P 3=15 ∧ carry Y (K-4)=1) := by
    rcases profile.2.2 with h7 | h8 | h16 | h17 | h18 <;> omega
  exact ⟨width,profile.1,vThree,vNextZero,xSix,xHighZero,xNextZero,
    yThirteen,yHighOne,ySeventeen,sSixteen,pFourteen,sLowOne,sHighZero,
    ports⟩

def TenLowThreeSevenSixteenDataAt
    (a s r W L i : Nat) (Q B : Nat → Nat) : Prop :=
  TenLowThreeResidualAt a s r W L i Q B ∧
  ((ActualColumns a 3=7 ∨ ActualColumns a 3=16) →
    TenLowThreeSevenSixteenAt s r W i)

theorem same_supplied_ten_low_three_seven_sixteen
    (a s r W L i : Nat) (Q B : Nat → Nat)
    (held : TenLowThreeResidualAt a s r W L i Q B) :
    TenLowThreeSevenSixteenDataAt a s r W L i Q B := by
  refine ⟨held,?_⟩
  intro alternatives
  have modes := held.2.2.1
  obtain ⟨vNine,aNextBound,oneTen,twoEleven,threeTwelve,fourThirteen,
    sevenSixteen,eightSeventeen,eighteen,nine⟩ := modes
  have vThree := (sevenSixteen alternatives).2
  have endpoint := held.1.1
  have rows := endpoint.2.1
  have interior := endpoint.2.2.1
  have tail := held.2.2.2.1
  exact actual_v_three_profile s r W L i Q B rows interior tail vThree

def CountOneTenLowThreeSevenSixteenData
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
            TenLowThreeSevenSixteenDataAt a s r W L i (columnSum g W) (columnSum e L)))

theorem refine_supplied_count_one_ten_low_three_seven_sixteen
    (t L W : Nat) (d e g : Nat → Nat)
    (held : CountOneTenLowThreeResidualData t L W d e g) :
    CountOneTenLowThreeResidualData t L W d e g ∧
      CountOneTenLowThreeSevenSixteenData t L W d e g := by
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
  exact same_supplied_ten_low_three_seven_sixteen a s r W L i
    (columnSum g W) (columnSum e L) (endpoint third)

theorem refine_supplied_c12_ten_low_three_seven_sixteen
    (t L W : Nat) (d e g : Nat → Nat)
    (held : CountOneTenFreshLowData t L W d e g) :
    CountOneTenFreshLowData t L W d e g ∧
      CountOneTenLowThreeEndpointData t L W d e g ∧
      CountOneTenLowThreeSmallEndpointData t L W d e g ∧
      CountOneTenLowThreeResidualData t L W d e g ∧
      CountOneTenLowThreeSevenSixteenData t L W d e g := by
  have prior := refine_supplied_c12_ten_low_three_residual t L W d e g held
  have strengthened := refine_supplied_count_one_ten_low_three_seven_sixteen
    t L W d e g prior.2.2.2
  exact ⟨held,prior.2.1,prior.2.2.1,strengthened.1,strengthened.2⟩

end Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeSevenSixteen
