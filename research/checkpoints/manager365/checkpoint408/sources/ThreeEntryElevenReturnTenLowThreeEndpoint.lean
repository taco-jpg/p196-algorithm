import P196.Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeZeroOutlet

/-!
SOURCE_ONLY_UNCOMPILED.
Consume the SAME original endpoint, not a projected cut path.
The full supplied 34a result and both original endpoint records are
retained. The no-new-raw-premise attachment refines the existing C12
selected record; the six local fresh/low inputs alone are not asserted
to supply an endpoint. The separate 694 projected diagnostics are unused.
-/
namespace Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeEndpoint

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
open Direct196Nongrowth.ThreeEntryElevenReturnTenFreshLowFourth
open Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeAlias
open Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeOutlet
open Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeZeroOutlet

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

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

def TenLowThreeOutletEndpointAt
    (a s r W L i : Nat) (Q B : Nat → Nat) : Prop :=
  ((((TenFreshNineFourthAt a s r W ∧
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
      TenLowThreeZeroOutletAt a s r)) ∧
  ReturnRows (ActualWidth r) W L
    (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q B ∧
  ReturnInteriorAt (ActualWidth r) W
    (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q i ∧
  (ActualColumns a 3=15 → ActualColumns (a-3) 4=5 → False)

theorem same_ten_low_three_outlet_endpoint
    (a s r W L i : Nat) (Q B : Nat → Nat)
    (fresh : TenFreshNineFourthAt a s r W)
    (low : TenFreshLowHistoryAt a s r W 1)
    (rows : ReturnRows (ActualWidth r) W L
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q B)
    (interior : ReturnInteriorAt (ActualWidth r) W
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q i) :
    TenLowThreeOutletEndpointAt a s r W L i Q B := by
  have retained := same_ten_low_three_zero_outlet a s r W fresh low
  refine ⟨retained,rows,interior,?_⟩
  intro fifteen dFive
  have actual := retained.2 fifteen dFive
  obtain ⟨six,gammaBound,epsilonBound,joint,cEleven,bFormula,aFormula,
    dLoFive,cLoFive,bLoFive,aLoFive,aHiFour,uFormula,vFormula,uLoFive,vLoFive,
    xThree,xHiThree,yHiThree,sSecond,pSecond,sThird,dFifth,dLoSix,cFifth⟩ := actual
  exact sixteen_small_third_endpoint_impossible (ActualWidth r) W L
    (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q B i
    rows interior sSecond pSecond sThird

def CountOneTenLowThreeEndpointData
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
            TenLowThreeOutletEndpointAt a s r W L i (columnSum g W) (columnSum e L)))

theorem refine_supplied_count_one_ten_low_three_endpoint
    (t L W : Nat) (d e g : Nat → Nat)
    (held : CountOneTenFreshLowData t L W d e g) :
    CountOneTenFreshLowData t L W d e g ∧
      CountOneTenLowThreeEndpointData t L W d e g := by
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
  obtain ⟨nine,previous,twoPrior,growing,low⟩ := fresh a origin
  refine ⟨nine,previous,twoPrior,growing,low,?_⟩
  intro third
  have fourth := same_ten_fresh_nine_fourth a s r W
    (history one).1 entry growing columns
  have sameLow : TenFreshLowHistoryAt a s r W 1 :=
    low 1 (by decide) (by omega)
  exact same_ten_low_three_outlet_endpoint a s r W L i
    (columnSum g W) (columnSum e L) fourth sameLow (interior one).1 event

def SelectedTenLowThreeEndpointData
    (t L W : Nat) (d e g : Nat → Nat) : Prop :=
  SelectedTenFreshLowData t L W d e g ∧
  (columnSum g W 0=11 → CountOneTenLowThreeEndpointData t L W d e g)

theorem refine_supplied_selected_ten_low_three_endpoint
    (t L W : Nat) (d e g : Nat → Nat)
    (held : SelectedTenFreshLowData t L W d e g) :
    SelectedTenLowThreeEndpointData t L W d e g := by
  refine ⟨held,?_⟩
  intro outer
  exact (refine_supplied_count_one_ten_low_three_endpoint
    t L W d e g (held.2 outer)).2


end Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeEndpoint
