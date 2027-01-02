import P196.Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeSevenSixteen
import P196.Direct196Nongrowth.ThreeEntryElevenReturnSevenSixteenCarry

/-!
SOURCE_ONLY_UNCOMPILED.
The SAME supplied SevenSixteen record is retained first. Its A3=7/16 arm
adds equality of the actual P and Y reflected outlets. The generic original-row
theorem consumes the full ReturnRows guard; no new row, cut, endpoint premise,
or first-interior selector is introduced. Every other CountOne arm is retained.
-/
namespace Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeSevenSixteenSync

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
open Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeSevenSixteen
open Direct196Nongrowth.ThreeEntryElevenReturnSevenSixteenCarry

def TenLowThreeSevenSixteenSyncAt
    (a s r W L i : Nat) (Q B : Nat → Nat) : Prop :=
  TenLowThreeSevenSixteenDataAt a s r W L i Q B ∧
  ((ActualColumns a 3=7 ∨ ActualColumns a 3=16) →
    carry (ActualColumns (r+1)) (W-4)=
      carry (ActualColumns (s+3)) (ActualWidth r-4))

theorem same_supplied_ten_low_three_seven_sixteen_sync
    (a s r W L i : Nat) (Q B : Nat → Nat)
    (held : TenLowThreeSevenSixteenDataAt a s r W L i Q B) :
    TenLowThreeSevenSixteenSyncAt a s r W L i Q B := by
  refine ⟨held,?_⟩
  intro alternatives
  have residual := held.1
  have endpoint := residual.1.1
  have rows := endpoint.2.1
  have interior := endpoint.2.2.1
  have profile := held.2 alternatives
  obtain ⟨kw,iTwo,vThree,vReverse,xSix,xHigh,xNext,yThirteen,yHigh,
    ySecond,sSixteen,pFourteen,sLow,sHigh,profileCases⟩ := profile
  have pCases : ActualColumns (r+1) 3=14 ∨ ActualColumns (r+1) 3=15 := by
    rcases profileCases with fourteen | fifteen
    · exact Or.inl fourteen.2.1
    · exact Or.inr fifteen.2.1
  have actual := same_fourteen_third_carry (ActualWidth r) W L
    (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q B i
    rows interior pFourteen pCases
  have pRelation := actual.2.1
  rcases profileCases with fourteen | fifteen <;> omega

def CountOneTenLowThreeSevenSixteenSyncData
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
            TenLowThreeSevenSixteenSyncAt a s r W L i (columnSum g W) (columnSum e L)))

theorem refine_supplied_count_one_ten_low_three_seven_sixteen_sync
    (t L W : Nat) (d e g : Nat → Nat)
    (held : CountOneTenLowThreeSevenSixteenData t L W d e g) :
    CountOneTenLowThreeSevenSixteenData t L W d e g ∧
      CountOneTenLowThreeSevenSixteenSyncData t L W d e g := by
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
  exact same_supplied_ten_low_three_seven_sixteen_sync a s r W L i
    (columnSum g W) (columnSum e L) (endpoint third)

theorem refine_supplied_residual_ten_low_three_seven_sixteen_sync
    (t L W : Nat) (d e g : Nat → Nat)
    (held : CountOneTenLowThreeResidualData t L W d e g) :
    CountOneTenLowThreeResidualData t L W d e g ∧
      CountOneTenLowThreeSevenSixteenData t L W d e g ∧
      CountOneTenLowThreeSevenSixteenSyncData t L W d e g := by
  have prior := refine_supplied_count_one_ten_low_three_seven_sixteen
    t L W d e g held
  have synced := refine_supplied_count_one_ten_low_three_seven_sixteen_sync
    t L W d e g prior.2
  exact ⟨held,synced.1,synced.2⟩

theorem refine_supplied_c12_ten_low_three_seven_sixteen_sync
    (t L W : Nat) (d e g : Nat → Nat)
    (held : CountOneTenFreshLowData t L W d e g) :
    CountOneTenFreshLowData t L W d e g ∧
      CountOneTenLowThreeEndpointData t L W d e g ∧
      CountOneTenLowThreeSmallEndpointData t L W d e g ∧
      CountOneTenLowThreeResidualData t L W d e g ∧
      CountOneTenLowThreeSevenSixteenData t L W d e g ∧
      CountOneTenLowThreeSevenSixteenSyncData t L W d e g := by
  have prior := refine_supplied_c12_ten_low_three_seven_sixteen
    t L W d e g held
  have synced := refine_supplied_count_one_ten_low_three_seven_sixteen_sync
    t L W d e g prior.2.2.2.2
  exact ⟨held,prior.2.1,prior.2.2.1,prior.2.2.2.1,synced.1,synced.2⟩

end Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeSevenSixteenSync
