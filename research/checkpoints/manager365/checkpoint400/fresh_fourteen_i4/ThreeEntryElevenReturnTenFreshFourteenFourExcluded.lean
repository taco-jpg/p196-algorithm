import P196.Direct196Nongrowth.ThreeEntryElevenReturnTenFreshFourteenSecond

/-!
SOURCE_ONLY_UNCOMPILED.
The SAME supplied i4 event cannot have the original fresh14->5->10 origin.
Both source-second3/12 and all four TenFourCellAt alternatives are retained
until actual physical cells force middle column4>=6 and middle column4<=5.
Every deeper room follows from the original event's strict center bound.
The full prior endpoint and supplied TenFourEventData remain first.
No actual-origin freshness or whole-i4/count-one closure is claimed.
-/
namespace Direct196Nongrowth.ThreeEntryElevenReturnTenFreshFourteenFourExcluded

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

open Direct196Nongrowth.ThreeEntryElevenReturnTenFreshElevenExcluded

open Direct196Nongrowth.ThreeEntryElevenReturnTenFreshFourteenSecond

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

/-- The supplied i4 event is incompatible with the SAME fresh14 origin.
All rows, widths and cuts are the original actual ones; no predecessor is selected. -/
theorem ten_fresh_fourteen_four_impossible
    (b s r W L i : Nat) (Q B : Nat → Nat)
    (origin : TenFreshFourteenOrigin b s) (entry : TenEntrySecond s r)
    (rows : ReturnRows (ActualWidth r) W L
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q B)
    (event : ReturnInteriorAt (ActualWidth r) W
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q i)
    (atFour : i=4)
    (four : TenFourEventData (ActualWidth s) (ActualWidth r) W
      (ActualColumns s) (ActualColumns (s+1)) (ActualColumns (s+2))
      (ActualColumns (s+3)) (ActualColumns r) (ActualColumns (r+1))
      (ActualColumns (r+2)) Q) : False := by
  have profile := same_ten_fresh_fourteen_second b s r origin entry
  rcases profile with
    ⟨_origin,_entry,ad,_maps,_sourceRoom,_middleRoom,_terminalRoom,
      grownWidth,sameWidth,_sourceUpper,_sourceHigh,_sourceInner,_sourceReflected,
      _sourceLow,_sourceNext,_growSecond,_middleHigh,_middleLow,
      mOrd2,mRef2,_middleReflected,_terminalEquation,_middleSecond,
      _terminalSecond,_terminalHigh,_terminalOrd2,sourceModes⟩
  rcases origin with ⟨time,sourceHead,middleHead,growing,flat,_width⟩
  rcases entry.1 with
    ⟨_rTime,_uHead,_vHead,_xHead,_yHead,_sHead,_uGrowing,_vFlat,_xFlat,
      _yFlat,_vHigh,_xHigh,_yHigh,entryWidth⟩
  let A := ActualColumns b
  let M := ActualColumns (b+1)
  let U := ActualColumns s
  let N := ActualWidth b
  let K := ActualWidth (b+1)
  have aAd : Admissible N A := ad b (by omega)
  have mAd : Admissible K M := ad (b+1) (by omega)
  have uAd : Admissible K U := by
    have supplied := ad s (Nat.le_refl s)
    rw [sameWidth] at supplied
    exact supplied
  have width : K=N+1 := grownWidth
  have widthR : ActualWidth r=K+1 := by
    simpa only [sameWidth] using entryWidth
  have widthW : ActualWidth r+1=W := rows.2.2.2.2.2.1
  have center : 2*i+2<W := event.2.2.1
  have room : 7<N := by omega
  have middleRoom : 8<K := by omega
  change carry A N=1 at growing
  change carry M K=0 at flat
  change carry M 2=0 at mOrd2
  change carry M (K-1-1)=0 at mRef2
  have mIndex1 : K-1-1=K-2 := by omega
  rw [mIndex1] at mRef2

  have aBit (j : Nat) (inside : j≤N) : carry A j≤1 :=
    carry_bounded A N aAd.2.2.1 j inside
  have mBit (j : Nat) (inside : j≤K) : carry M j≤1 :=
    carry_bounded M K mAd.2.2.1 j inside
  have uBit (j : Nat) (inside : j≤K) : carry U j≤1 :=
    carry_bounded U K uAd.2.2.1 j inside
  have terminalTime : (b+1)+1=s := by omega
  have flatMap (j : Nat) (inside : j<K) : nextColumns M K j=U j := by
    change ActualColumns ((b+1)+1) j=ActualColumns s j
    rw [terminalTime]
  have flatCell (j : Nat) (inside : j<K) :
      U j=(M j+carry M j)%10+(M j+carry M (K-1-j))%10 := by
    have raw := folded_emission_no_overflow M K j inside mAd.2.2.2.1 flat
    rw [flatMap j inside] at raw
    exact raw
  have growingCell (j : Nat) (positive : 0<j) (inside : j<N) :
      M j=(A j+carry A j)%10+(A (j-1)+carry A (N-j))%10 := by
    have priorRoom : j-1<N := by omega
    have delayed := folded_delay_update A N (j-1) priorRoom aAd.2.2.2.1
    have index : j-1+1=j := by omega
    have reflected : N-1-(j-1)=N-j := by omega
    rw [index,reflected] at delayed
    change nextColumns A N j=_
    rw [folded_emission_overflow A N j inside growing,delayed]

  rcases four with ⟨pre,cells,_downstream⟩
  rw [sameWidth] at pre cells
  rcases pre with
    ⟨_v2,_x2,_y2,_s2,_v3,_x3,_y3,_s3,uTwo,uOrd3,_uDelay3,
      uThree,uOrd4,_rest⟩
  change U 2=1+9*carry U (K-2) at uTwo
  change carry U 3=carry U (K-2) at uOrd3
  change U 3=9+9*carry U (K-3) at uThree
  change carry U 4=carry U (K-3) at uOrd4
  rcases cells with ⟨_v5,_x5,_y5,_s5,uFourEquation,_uOrd5,_uDelay5,choices⟩
  change U 4+9=ActualColumns (s+1) 4+9*carry U (K-4) at uFourEquation
  have vFourUpper : ActualColumns (s+1) 4≤11 := by
    rcases choices with first | second | third | fourth <;> omega
  have uBeta2 := uBit (K-2) (Nat.sub_le _ _)
  have uBeta3 := uBit (K-3) (Nat.sub_le _ _)
  have uBeta4 := uBit (K-4) (Nat.sub_le _ _)
  have uFourUpper : U 4≤11 := by omega

  have sourceChoices :
      (A 1=3 ∧ carry A 2=0) ∨ (A 1=12 ∧ carry A 2=1) := by
    rcases sourceModes with ⟨second,_high,ordinary⟩ | ⟨second,_high,ordinary⟩
    · exact Or.inl ⟨second,ordinary⟩
    · exact Or.inr ⟨second,ordinary⟩
  have aBeta2 := aBit (N-2) (Nat.sub_le _ _)
  have aBeta3 := aBit (N-3) (Nat.sub_le _ _)
  have aBeta4 := aBit (N-4) (Nat.sub_le _ _)
  have growTwo := growingCell 2 (by omega) (by omega)
  have middleTwoLower : 2≤M 2 := by
    rcases sourceChoices with low | high <;> omega
  have mIndex2 : K-1-2=K-3 := by omega
  have mTwoQuotients := folded_carry_transition M K 2 (by omega) mAd.2.2.2.1
  rw [mIndex2] at mTwoQuotients
  have mBeta3 := mBit (K-3) (Nat.sub_le _ _)
  have flatTwo := flatCell 2 (by omega)
  rw [mIndex2] at flatTwo
  have mTwoOrdinary := mTwoQuotients.1
  have mTwoReflected := mTwoQuotients.2
  have middleTwo : M 2=5 := by omega
  have middleRef3 : carry M (K-3)=0 := by omega
  have middleOrd3 : carry M 3=0 := by omega
  have terminalRef2 : carry U (K-2)=1 := by omega
  have terminalTwo : U 2=10 := by omega
  have terminalOrd3 : carry U 3=1 := by omega
  have terminalOrdinary4 : carry U 4=(U 3+carry U 3)/10 := by rfl
  have terminalRef3 : carry U (K-3)=1 := by omega
  have terminalThree : U 3=18 := by omega

  have mIndex3 : K-1-3=K-4 := by omega
  have mThreeQuotients := folded_carry_transition M K 3 (by omega) mAd.2.2.2.1
  rw [mIndex3] at mThreeQuotients
  have mBeta4 := mBit (K-4) (Nat.sub_le _ _)
  have flatThree := flatCell 3 (by omega)
  rw [mIndex3] at flatThree
  have mThreeOrdinary := mThreeQuotients.1
  have mThreeReflected := mThreeQuotients.2
  have middleThree : M 3=9 := by omega
  have middleRef4 : carry M (K-4)=0 := by omega
  have middleOrd4 : carry M 4=0 := by omega

  have aIndex2 : N-1-2=N-3 := by omega
  have aTwoQuotients := folded_carry_transition A N 2 (by omega) aAd.2.2.2.1
  rw [aIndex2] at aTwoQuotients
  have aTwoUpper : A 2≤18 := aAd.2.2.1 2 (by omega)
  have aTwoOrdinary := aTwoQuotients.1
  have aTwoReflected := aTwoQuotients.2
  have sourceTwo : A 2=2+9*carry A (N-2) := by
    rcases sourceChoices with low | high <;> omega
  have sourceOrd3 : carry A 3=carry A (N-2) := by
    rcases sourceChoices with low | high <;> omega
  have growThree := growingCell 3 (by omega) (by omega)
  have aIndex3 : N-1-3=N-4 := by omega
  have aThreeQuotients := folded_carry_transition A N 3 (by omega) aAd.2.2.2.1
  rw [aIndex3] at aThreeQuotients
  have aThreeUpper : A 3≤18 := aAd.2.2.1 3 (by omega)
  have aThreeReflected := aThreeQuotients.2
  have sourceThree : A 3=7+9*carry A (N-3) := by omega
  have growFour := growingCell 4 (by omega) (by omega)
  have middleFourLower : 6≤M 4 := by omega

  have mIndex4 : K-1-4=K-5 := by omega
  have mFourQuotients := folded_carry_transition M K 4 (by omega) mAd.2.2.2.1
  rw [mIndex4] at mFourQuotients
  have mFourReflected := mFourQuotients.2
  have mBeta5 := mBit (K-5) (Nat.sub_le _ _)
  have flatFour := flatCell 4 (by omega)
  rw [mIndex4] at flatFour
  have middleFourUpper : M 4≤5 := by omega
  omega


/-- Retain the entire supplied physical event before the fresh-origin restriction. -/
theorem same_ten_four_fresh_fourteen_restriction
    (s r W L i : Nat) (Q B : Nat → Nat) (entry : TenEntrySecond s r)
    (rows : ReturnRows (ActualWidth r) W L
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q B)
    (event : ReturnInteriorAt (ActualWidth r) W
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q i)
    (atFour : i=4)
    (four : TenFourEventData (ActualWidth s) (ActualWidth r) W
      (ActualColumns s) (ActualColumns (s+1)) (ActualColumns (s+2))
      (ActualColumns (s+3)) (ActualColumns r) (ActualColumns (r+1))
      (ActualColumns (r+2)) Q) :
    TenFourEventData (ActualWidth s) (ActualWidth r) W
      (ActualColumns s) (ActualColumns (s+1)) (ActualColumns (s+2))
      (ActualColumns (s+3)) (ActualColumns r) (ActualColumns (r+1))
      (ActualColumns (r+2)) Q ∧ (∀ b,¬TenFreshFourteenOrigin b s) := by
  refine ⟨four,?_⟩
  intro b origin
  exact ten_fresh_fourteen_four_impossible b s r W L i Q B
    origin entry rows event atFour four

def CountOneTenFreshFourteenFourData (t L W : Nat) (d e g : Nat → Nat) : Prop :=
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
          (ActualColumns (r+2)) (columnSum g W) ∧
        (∀ b,¬TenFreshFourteenOrigin b s)) ∧
      ∀ s,TenEntrySecond s r → i=2 →
        TenTwoExitColumnsAt (ActualWidth s) (ActualWidth r) W
          (ActualColumns s) (ActualColumns (s+1)) (ActualColumns (s+2))
          (ActualColumns (s+3)) (ActualColumns r) (ActualColumns (r+1)) ∧
        TenTwoPastAt s r W ∧
        (∀ a, (s=a+1 ∧ ActualHead a=9 ∧ ActualGrowth a=1 ∧
          ActualWidth s=ActualWidth a+1) → TenFreshNineAt a s ∧ TenFreshPredecessorAt a s ∧ TenFreshTwoDataAt a s ∧ TenFreshGrowingDataAt a s) ∧
        TenFreshEntryDataAt s r ∧
        (∀ b,TenFreshFourteenOrigin b s → TenFreshFourteenSecondAt b s r))

theorem refine_supplied_count_one_ten_fresh_fourteen_four
    (t L W : Nat) (d e g : Nat → Nat)
    (held : CountOneTenFreshFourteenData t L W d e g) :
    CountOneTenFreshFourteenData t L W d e g ∧
      CountOneTenFreshFourteenFourData t L W d e g := by
  refine ⟨held,?_⟩
  obtain ⟨r,count,whole,interior,history,enriched⟩ := held
  refine ⟨r,count,whole,interior,history,?_⟩
  intro one
  obtain ⟨i,event,fourteen,ten,four,two⟩ := enriched one
  refine ⟨i,event,fourteen,ten,?_,two⟩
  intro s entry atFour
  exact same_ten_four_fresh_fourteen_restriction s r W L i
    (columnSum g W) (columnSum e L) entry (interior one).1 event atFour
    (four s entry atFour)

def SelectedTenFreshFourteenFourData (t L W : Nat) (d e g : Nat → Nat) : Prop :=
  SelectedTenFreshFourteenData t L W d e g ∧
  (columnSum g W 0=11 → CountOneTenFreshFourteenFourData t L W d e g)

theorem refine_supplied_selected_ten_fresh_fourteen_four
    (t L W : Nat) (d e g : Nat → Nat)
    (held : SelectedTenFreshFourteenData t L W d e g) :
    SelectedTenFreshFourteenFourData t L W d e g := by
  refine ⟨held,?_⟩
  intro outer
  exact (refine_supplied_count_one_ten_fresh_fourteen_four
    t L W d e g (held.2 outer)).2

theorem first_hit_ten_fresh_fourteen_four
    (t L : Nat) (d : Nat → Nat)
    (time : 110≤t) (canonical : Canonical (orbit 196 t) d L)
    (minimal : ∀ u,u≤t → ¬Palindrome (orbit 196 u))
    (palindrome : Palindrome (orbit 196 (t+1))) :
    ((((((((((((IncomingEntryCases t L d ∧ IncomingAdjacentCases t L d) ∧
      (∀ (W : Nat) (e g : Nat → Nat),
        IncomingEntryProfiledRun t L 3 W d e g →
        Canonical (orbit 196 (t-3)) g W →
        carry (columnSum g W) W=1 → SelectedEntryHistoryData t L W d e g)) ∧
      (∀ (W : Nat) (e g : Nat → Nat),
        IncomingEntryProfiledRun t L 3 W d e g →
        Canonical (orbit 196 (t-3)) g W →
        carry (columnSum g W) W=1 → SelectedFourteenBoundaryData t L W d e g)) ∧
    (∀ (W : Nat) (e g : Nat → Nat),
      IncomingEntryProfiledRun t L 3 W d e g →
      Canonical (orbit 196 (t-3)) g W →
      carry (columnSum g W) W=1 → SelectedTenBoundaryData t L W d e g)) ∧
    (∀ (W : Nat) (e g : Nat → Nat),
      IncomingEntryProfiledRun t L 3 W d e g →
      Canonical (orbit 196 (t-3)) g W →
      carry (columnSum g W) W=1 → SelectedTenFourEventData t L W d e g)) ∧
    (∀ (W : Nat) (e g : Nat → Nat),
      IncomingEntryProfiledRun t L 3 W d e g →
      Canonical (orbit 196 (t-3)) g W →
      carry (columnSum g W) W=1 → SelectedTenTwoHistoryData t L W d e g)) ∧
    (∀ (W : Nat) (e g : Nat → Nat),
      IncomingEntryProfiledRun t L 3 W d e g →
      Canonical (orbit 196 (t-3)) g W →
      carry (columnSum g W) W=1 → SelectedTenFreshNineData t L W d e g)) ∧
    (∀ (W : Nat) (e g : Nat → Nat),
      IncomingEntryProfiledRun t L 3 W d e g →
      Canonical (orbit 196 (t-3)) g W →
      carry (columnSum g W) W=1 → SelectedTenFreshPredecessorData t L W d e g)) ∧
    (∀ (W : Nat) (e g : Nat → Nat),
      IncomingEntryProfiledRun t L 3 W d e g →
      Canonical (orbit 196 (t-3)) g W →
      carry (columnSum g W) W=1 → SelectedTenFreshTwoData t L W d e g)) ∧
    (∀ (W : Nat) (e g : Nat → Nat),
      IncomingEntryProfiledRun t L 3 W d e g →
      Canonical (orbit 196 (t-3)) g W →
      carry (columnSum g W) W=1 → SelectedTenFreshGrowingData t L W d e g)) ∧
    (∀ (W : Nat) (e g : Nat → Nat),
      IncomingEntryProfiledRun t L 3 W d e g →
      Canonical (orbit 196 (t-3)) g W →
      carry (columnSum g W) W=1 → SelectedTenFreshEntryData t L W d e g)) ∧
    (∀ (W : Nat) (e g : Nat → Nat),
      IncomingEntryProfiledRun t L 3 W d e g →
      Canonical (orbit 196 (t-3)) g W →
      carry (columnSum g W) W=1 → SelectedTenFreshFourteenData t L W d e g)) ∧
    (∀ (W : Nat) (e g : Nat → Nat),
      IncomingEntryProfiledRun t L 3 W d e g →
      Canonical (orbit 196 (t-3)) g W →
      carry (columnSum g W) W=1 → SelectedTenFreshFourteenFourData t L W d e g) := by
  have held := first_hit_ten_fresh_fourteen t L d time canonical minimal palindrome
  refine ⟨held,?_⟩
  intro W e g old incoming growing
  exact refine_supplied_selected_ten_fresh_fourteen_four t L W d e g
    (held.2 W e g old incoming growing)

end Direct196Nongrowth.ThreeEntryElevenReturnTenFreshFourteenFourExcluded
