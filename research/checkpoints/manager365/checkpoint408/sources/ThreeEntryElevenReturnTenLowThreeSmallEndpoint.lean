import P196.Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeEndpoint

/-!
SOURCE_ONLY_UNCOMPILED; substantive supplied-record core.
Retain the selected endpoint result. Derive the stronger actual S3 bound
from the SAME V/X/Y cells, keeping the coefficient9 reflected alias.
The supplied C12 refinement is appended without a new endpoint premise.
-/
namespace Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeSmallEndpoint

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

private theorem sixteen_six_third_endpoint_impossible
    (K W L : Nat) (S P R Q B : Nat → Nat) (i : Nat)
    (rows : ReturnRows K W L S P R Q B)
    (interior : ReturnInteriorAt K W S P R Q i)
    (sSecond : S 2=16) (pSecond : P 2=14) (sThird : S 3≤6) :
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
  have pSmall : P 3≤13 := by omega

  -- The original first-boundary equations supply the required P/R cuts.
  have rNine : R 2=9 := by omega
  have pHighThree : carry P (W-3)=1 := by omega
  have rHighThree : carry R (W-3)=1 := by omega
  have pReflected := (folded_carry_transition P W 3 roomP pAd.2.2.2.1).2
  rw [pIndex] at pReflected
  have pInnerFour := carry_bounded P W pAd.2.2.1 (W-4) (by omega)
  have pOrdinary := (folded_carry_transition P W 2 (by omega)
    pAd.2.2.2.1).1
  have pLowThree : carry P 3=1 := by omega

  -- The reflected quotient keeps the coefficient9 alias in the same cell.
  have rEmission := folded_emission_no_overflow P W 3 roomP
    pAd.2.2.2.1 pFlat
  rw [pIndex,mapP 3 roomR] at rEmission
  have rSmall : R 3≤8 := by
    by_cases alias : P 3=9
    · have pNextOne : carry P (W-4)=1 := by omega
      have zero : R 3=0 := by omega
      omega
    · have ten : 10≤P 3 := by omega
      omega
  have rReflected := (folded_carry_transition R W 3 roomR rAd.2.2.2.1).2
  rw [pIndex] at rReflected
  have rInnerFour := carry_bounded R W rAd.2.2.1 (W-4) (by omega)
  omega

private theorem actual_v_two_endpoint_ports
    (s r W : Nat)
    (history : EntryHistoryData r) (entry : TenEntrySecond s r)
    (columns : TenTwoExitColumnsAt (ActualWidth s) (ActualWidth r) W
      (ActualColumns s) (ActualColumns (s+1)) (ActualColumns (s+2))
      (ActualColumns (s+3)) (ActualColumns r) (ActualColumns (r+1)))
    (vNine : ActualColumns (s+1) 2=9)
    (vTwo : ActualColumns (s+1) 3=2) :
    ActualColumns r 2=16 ∧ ActualColumns (r+1) 2=14 ∧
      ActualColumns r 3≤6 := by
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
  change V 3=2 at vTwo
  change carry V 3=0 at vLow
  change carry X 3=1 at xLow
  change carry Y 3=1 at yLow
  change Y 2+19=4*(V 2)+carry X (K-3) at yEquation
  change S 2+19=2*(Y 2)+carry Y (K-3) at sEquation
  change ActualColumns (r+1) 2+10*carry S 3=
    S 2+7+carry S (K-2) at pEquation
  change carry S 3=S 2/10 at sOrdinary
  change carry S (K-2)=(S 2+carry S (K-3))/10 at sReflected
  have vEmission := vc.emitted
  have vNextBit := vc.hiNextBound
  rw [vLow] at vEmission
  have xRange : 4≤X 3 ∧ X 3≤5 := by omega
  have xReflected := xc.reflected
  have xNextBit := xc.hiNextBound
  have xHigh : carry X (K-3)=0 := by omega
  have yBit := yc.hiBound
  have sSixteen : S 2=16 := by
    rcases sCases with h7 | h8 | h9 | h16 | h17 | h18 <;> omega
  have yHigh : carry Y (K-3)=1 := by omega
  have sInner := carry_bounded S K sAd.2.2.1 (K-3) (by omega)
  have pFourteen : ActualColumns (r+1) 2=14 := by omega
  have xEmission := xc.emitted
  rw [xLow] at xEmission
  have yTwelve : Y 3≤12 := by omega
  have yReflected := yc.reflected
  have yNextBit := yc.hiNextBound
  have yNine : 9≤Y 3 := by omega
  have yEmission := yc.emitted
  rw [yLow] at yEmission
  have sSmall : S 3≤6 := by
    by_cases alias : Y 3=9
    · have yNextOne : carry Y (K-4)=1 := by omega
      have zero : S 3=0 := by omega
      omega
    · have ten : 10≤Y 3 := by omega
      omega
  exact ⟨sSixteen,pFourteen,sSmall⟩

theorem same_ten_low_three_six_fifteen_endpoint
    (a s r W L i : Nat) (Q B : Nat → Nat)
    (fresh : TenFreshNineFourthAt a s r W)
    (low : TenFreshLowHistoryAt a s r W 1)
    (rows : ReturnRows (ActualWidth r) W L
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q B)
    (interior : ReturnInteriorAt (ActualWidth r) W
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q i) :
    TenLowThreeOutletEndpointAt a s r W L i Q B ∧
      ¬(ActualColumns a 3=6 ∨ ActualColumns a 3=15) := by
  have retained := same_ten_low_three_outlet_endpoint a s r W L i Q B
    fresh low rows interior
  refine ⟨retained,?_⟩
  intro alternatives
  have original := retained.1.1.1
  have vNine := original.2.1
  obtain ⟨uNine,uHigh,uNext,vTwo⟩ := original.2.2.2 alternatives
  have history := fresh.2.1.1
  have entry := fresh.2.1.2.1
  have columns := fresh.2.1.2.2.1
  obtain ⟨sSecond,pSecond,sThird⟩ :=
    actual_v_two_endpoint_ports s r W history entry columns vNine vTwo
  exact sixteen_six_third_endpoint_impossible (ActualWidth r) W L
    (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q B i
    rows interior sSecond pSecond sThird

def CountOneTenLowThreeSmallEndpointData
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
            (TenLowThreeOutletEndpointAt a s r W L i (columnSum g W) (columnSum e L) ∧
              ¬(ActualColumns a 3=6 ∨ ActualColumns a 3=15))))

theorem refine_supplied_count_one_ten_low_three_small_endpoint
    (t L W : Nat) (d e g : Nat → Nat)
    (held : CountOneTenLowThreeEndpointData t L W d e g) :
    CountOneTenLowThreeEndpointData t L W d e g ∧
      CountOneTenLowThreeSmallEndpointData t L W d e g := by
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
  have boundary := endpoint third
  refine ⟨boundary,?_⟩
  have parentInputs := boundary.1.1.1.1
  exact (same_ten_low_three_six_fifteen_endpoint a s r W L i
    (columnSum g W) (columnSum e L) parentInputs.1 parentInputs.2.1
    (interior one).1 event).2

theorem refine_supplied_c12_ten_low_three_small_endpoint
    (t L W : Nat) (d e g : Nat → Nat)
    (held : CountOneTenFreshLowData t L W d e g) :
    CountOneTenFreshLowData t L W d e g ∧
      CountOneTenLowThreeEndpointData t L W d e g ∧
      CountOneTenLowThreeSmallEndpointData t L W d e g := by
  have previous := refine_supplied_count_one_ten_low_three_endpoint
    t L W d e g held
  have strengthened := refine_supplied_count_one_ten_low_three_small_endpoint
    t L W d e g previous.2
  exact ⟨held,strengthened.1,strengthened.2⟩

end Direct196Nongrowth.ThreeEntryElevenReturnTenLowThreeSmallEndpoint
