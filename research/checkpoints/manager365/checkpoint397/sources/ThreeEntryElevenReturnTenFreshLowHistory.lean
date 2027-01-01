import P196.Direct196Nongrowth.ThreeEntryElevenReturnTenFreshGrowing

/-!
SOURCE_ONLY_UNCOMPILED.
This is an attachment of the existing SeventeenLowHistory theorem, not
a new three-row inverse proof. Every returned canonical row is aligned
with the SAME supplied actual row using bounded canonical uniqueness.
The original C11 result, selected r/count/i and all other modes remain.
-/
namespace Direct196Nongrowth.ThreeEntryElevenReturnTenFreshLowHistory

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
open Actual196OneGrowthFirstHitSeventeenRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

def ActualCanonicalAlignment (u L : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 u) d L ∧ L=ActualWidth u ∧
  (∀ j,j<L → columnSum d L j=ActualColumns u j) ∧
  (∀ j,j≤L → carry (columnSum d L) j=carry (ActualColumns u) j)

private theorem align_supplied_canonical
    (s r W u L : Nat) (d : Nat → Nat)
    (past : TenTwoPastAt s r W) (inside : u≤s)
    (canonical : Canonical (orbit 196 u) d L) :
    ActualCanonicalAlignment u L d := by
  obtain ⟨_root,_canonical,_width,_columns,earlier,_steps,_trace⟩ := past
  obtain ⟨e,actualCanonical,actualColumns⟩ := earlier u inside
  obtain ⟨width,digits⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique canonical actualCanonical
  have columns : ∀ j,j<L → columnSum d L j=ActualColumns u j := by
    intro j room
    have reflectedRoom : L-1-j<L := by omega
    have same : columnSum d L j=columnSum e L j := by
      simp only [columnSum,reflected]
      rw [digits j room,digits (L-1-j) reflectedRoom]
    have mapped := actualColumns j (by omega)
    rw [← width] at mapped
    exact same.trans mapped
  exact ⟨canonical,width,columns,
    carry_congr_upto (columnSum d L) (ActualColumns u) L columns⟩

def ActualFlatStepAt (u v L : Nat) (d e : Nat → Nat) : Prop :=
  u+1=v ∧ ActualCanonicalAlignment u L d ∧
  ActualCanonicalAlignment v L e ∧ ActualGrowth u=0 ∧
  nextWidth (ActualColumns u) (ActualWidth u)=ActualWidth v ∧
  (∀ j,j<ActualWidth v →
    nextColumns (ActualColumns u) (ActualWidth u) j=ActualColumns v j)

private theorem align_supplied_flat_step
    (u v L : Nat) (d e : Nat → Nat)
    (time : u+1=v) (source : ActualCanonicalAlignment u L d)
    (target : ActualCanonicalAlignment v L e)
    (mode : carry (columnSum d L) L=0)
    (map : ∀ j,j<L → nextColumns (columnSum d L) L j=columnSum e L j) :
    ActualFlatStepAt u v L d e := by
  have sourceWidth : L=ActualWidth u := source.2.1
  have targetWidth : L=ActualWidth v := target.2.1
  have actualMode : carry (ActualColumns u) L=0 :=
    (source.2.2.2 L (Nat.le_refl L)).symm.trans mode
  have growth : ActualGrowth u=0 := by
    change carry (ActualColumns u) (ActualWidth u)=0
    rw [← sourceWidth]
    exact actualMode
  have nextWidthEq : nextWidth (ActualColumns u) (ActualWidth u)=ActualWidth v := by
    rw [← sourceWidth,← targetWidth]
    simp only [nextWidth,actualMode,if_true]
  refine ⟨time,source,target,growth,nextWidthEq,?_⟩
  intro j room
  have currentRoom : j<L := by omega
  have reflectedRoom : L-1-j<L := by omega
  have outputEqual :=
    output_congr_upto (columnSum d L) (ActualColumns u) L source.2.2.1
  have same :
      nextColumns (ActualColumns u) L j=nextColumns (columnSum d L) L j := by
    simp only [nextColumns,actualMode,mode,if_true,columnSum,reflected]
    rw [← outputEqual j currentRoom,← outputEqual (L-1-j) reflectedRoom]
  have joined := (same.trans (map j currentRoom)).trans
    (target.2.2.1 j currentRoom)
  simpa only [sourceWidth] using joined

def TenFreshLowHistoryAt (a s r W bit : Nat) : Prop :=
  TenFreshGrowingDataAt a s ∧ TenTwoPastAt s r W ∧
  3≤a ∧ bit<2 ∧ ActualColumns a 2=2+bit ∧
  ∃ d e f h : Nat → Nat,
    SeventeenLowHistory a (ActualWidth a) bit d e f h ∧
    ActualCanonicalAlignment a (ActualWidth a) d ∧
    ActualFlatStepAt (a-1) a (ActualWidth a) e d ∧
    ActualFlatStepAt (a-2) (a-1) (ActualWidth a) f e ∧
    ActualFlatStepAt (a-3) (a-2) (ActualWidth a) h f

theorem same_ten_fresh_low_history
    (a s r W bit : Nat) (past : TenTwoPastAt s r W)
    (held : TenFreshGrowingDataAt a s) (clock : 3≤a)
    (bitBound : bit<2) (third : ActualColumns a 2=2+bit) :
    TenFreshLowHistoryAt a s r W bit := by
  have five : 5≤ActualWidth a := held.1.2.1
  have nine := held.1.1.1
  obtain ⟨sourceTime,_width,_room,aHead,_growth,aSecond,_rest⟩ := nine
  have retainedPast := past
  obtain ⟨_root,_canonical,_selfWidth,_columns,earlier,_steps,_trace⟩ := retainedPast
  have inside : a≤s := by omega
  obtain ⟨d,canonical,columns⟩ := earlier a inside
  have head : columnSum d (ActualWidth a) 0=9 :=
    (columns 0 (by omega)).trans aHead
  have second : columnSum d (ActualWidth a) 1=17 :=
    (columns 1 (by omega)).trans aSecond
  have currentThird : columnSum d (ActualWidth a) 2=2+bit :=
    (columns 2 (by omega)).trans third
  obtain ⟨e,f,h,history⟩ :=
    Actual196OneGrowthFirstHitSeventeenRestriction.actual_nine_seventeen_low_history
      a (ActualWidth a) bit d clock five bitBound canonical head second currentThird
  have current : ActualCanonicalAlignment a (ActualWidth a) d :=
    ⟨canonical,rfl,columns,
      carry_congr_upto (columnSum d (ActualWidth a)) (ActualColumns a)
        (ActualWidth a) columns⟩
  have firstAligned := align_supplied_canonical s r W (a-1) (ActualWidth a) e
    past (by omega) history.first
  have secondAligned := align_supplied_canonical s r W (a-2) (ActualWidth a) f
    past (by omega) history.second
  have thirdAligned := align_supplied_canonical s r W (a-3) (ActualWidth a) h
    past (by omega) history.third
  have firstStep := align_supplied_flat_step (a-1) a (ActualWidth a) e d
    (by omega) firstAligned current history.first_mode history.first_columns
  have secondStep := align_supplied_flat_step (a-2) (a-1) (ActualWidth a) f e
    (by omega) secondAligned firstAligned history.second_mode history.second_columns
  have thirdStep := align_supplied_flat_step (a-3) (a-2) (ActualWidth a) h f
    (by omega) thirdAligned secondAligned history.third_mode history.third_columns
  exact ⟨held,past,clock,bitBound,third,d,e,f,h,history,current,
    firstStep,secondStep,thirdStep⟩

def CountOneTenFreshLowData (t L W : Nat) (d e g : Nat → Nat) : Prop :=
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
            TenFreshLowHistoryAt a s r W bit))

theorem refine_supplied_count_one_ten_fresh_low
    (t L W : Nat) (d e g : Nat → Nat) (time : 110≤t)
    (held : CountOneTenFreshGrowingData t L W d e g) :
    CountOneTenFreshGrowingData t L W d e g ∧
      CountOneTenFreshLowData t L W d e g := by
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
  obtain ⟨nine,previous,twoPrior,growing⟩ := fresh a origin
  refine ⟨nine,previous,twoPrior,growing,?_⟩
  intro bit bitBound third
  have actualTime : t-3=r+3*count := whole.1
  have entryTime : r=s+4 := entry.1.1
  have sourceTime : s=a+1 := origin.1
  have clock : 3≤a := by omega
  exact same_ten_fresh_low_history a s r W bit past growing clock bitBound third

def SelectedTenFreshLowData (t L W : Nat) (d e g : Nat → Nat) : Prop :=
  SelectedTenFreshGrowingData t L W d e g ∧
  (columnSum g W 0=11 → CountOneTenFreshLowData t L W d e g)

theorem refine_supplied_selected_ten_fresh_low
    (t L W : Nat) (d e g : Nat → Nat) (time : 110≤t)
    (held : SelectedTenFreshGrowingData t L W d e g) :
    SelectedTenFreshLowData t L W d e g := by
  refine ⟨held,?_⟩
  intro outer
  exact (refine_supplied_count_one_ten_fresh_low
    t L W d e g time (held.2 outer)).2

theorem first_hit_ten_fresh_low_history
    (t L : Nat) (d : Nat → Nat)
    (time : 110≤t) (canonical : Canonical (orbit 196 t) d L)
    (minimal : ∀ u,u≤t → ¬Palindrome (orbit 196 u))
    (palindrome : Palindrome (orbit 196 (t+1))) :
    ((((((((((IncomingEntryCases t L d ∧ IncomingAdjacentCases t L d) ∧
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
      carry (columnSum g W) W=1 → SelectedTenFreshLowData t L W d e g) := by
  have held := first_hit_ten_fresh_growing t L d time canonical minimal palindrome
  refine ⟨held,?_⟩
  intro W e g old incoming growing
  exact refine_supplied_selected_ten_fresh_low t L W d e g time
    (held.2 W e g old incoming growing)

end Direct196Nongrowth.ThreeEntryElevenReturnTenFreshLowHistory
