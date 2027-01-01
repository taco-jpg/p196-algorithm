import P196.Direct196Nongrowth.ThreeEntryElevenReturnTenFreshElevenExcluded

/-!
SOURCE_ONLY_UNCOMPILED.
The SAME fresh14 -> 5 -> 10 route can supply only terminal second16.
Its actual middle second is8 with reflected high/inner0/0. The source
second is3 with high0 or12 with high1; the real reflected quotient remains
in the record. No source-high0 assumption or fresh14 exclusion is added.
The supplied original r/count/i/s and every fresh9/C11 field are retained.
-/
namespace Direct196Nongrowth.ThreeEntryElevenReturnTenFreshFourteenSecond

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

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

/- Eight literal generic physical helpers from e55cb9f59130c58f9e200b3fa5b6531679d3452d.
No head11-specific source bound is used in this module. -/

private theorem seed_canonical : Canonical 196 SeedDigits 3 := by
  have hb : ∀ i : Fin 3, SeedDigits i.val ≤ 9 := by decide
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro i hi
  exact hb ⟨i,hi⟩

private theorem actual_admissible (t : Nat) :
    Admissible (ActualWidth t) (ActualColumns t) := by
  exact CarryHistory.iterPairs_admissible (columnSum SeedDigits 3) 3 t
    (NormalizationBridge.canonical_admissible 196 SeedDigits 3 seed_canonical)

private theorem actual_second_room (t : Nat) : 1<ActualWidth t := by
  have initial := NormalizationBridge.canonical_admissible
    196 SeedDigits 3 seed_canonical
  have bound := DecimalWidthGrowth.width_lower_bound
    (columnSum SeedDigits 3) 3 t initial
  change t+4*3≤4*ActualWidth t+4 at bound
  omega

private theorem actual_high_bit (t : Nat) : ActualHigh t≤1 := by
  have admissible := actual_admissible t
  exact carry_bounded (ActualColumns t) (ActualWidth t)
    admissible.2.2.1 (ActualWidth t-1) (Nat.sub_le _ _)

private theorem actual_inner_bit (t : Nat) :
    carry (ActualColumns t) (ActualWidth t-1-1)≤1 := by
  have admissible := actual_admissible t
  exact carry_bounded (ActualColumns t) (ActualWidth t)
    admissible.2.2.1 (ActualWidth t-1-1)
    (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _))

private theorem actual_reflected_second (t : Nat) :
    ActualHigh t=
      (ActualColumns t 1+
        carry (ActualColumns t) (ActualWidth t-1-1))/10 := by
  have admissible := actual_admissible t
  exact (folded_carry_transition (ActualColumns t) (ActualWidth t)
    1 (actual_second_room t) admissible.2.2.2.1).2

private theorem actual_growing_second (t : Nat)
    (growing : ActualGrowth t=1) (large : 10≤ActualHead t) :
    ActualColumns (t+1) 1=
      (ActualColumns t 1+1)%10+(ActualHead t+ActualHigh t)%10 := by
  let Q := ActualColumns t
  let W := ActualWidth t
  have admissible : Admissible W Q := actual_admissible t
  have headBound : ActualHead t≤18 := admissible.2.2.1 0 admissible.1
  have low : carry Q 1=1 := by
    change (ActualHead t+0)/10=1
    omega
  have delayed : extended Q W (W-1)=
      (ActualHead t+ActualHigh t)%10 := by
    simpa only [Nat.zero_add,Nat.sub_zero] using
      (folded_delay_update Q W 0 admissible.1 admissible.2.2.2.1)
  change nextColumns Q W 1=_
  rw [folded_emission_overflow Q W 1 (actual_second_room t) growing,
    delayed,low]

private theorem actual_flat_second (t : Nat)
    (flat : ActualGrowth t=0) (small : ActualHead t≤9) :
    ActualColumns (t+1) 1=
      ActualColumns t 1%10+
      (ActualColumns t 1+
        carry (ActualColumns t) (ActualWidth t-1-1))%10 := by
  have admissible := actual_admissible t
  have low : carry (ActualColumns t) 1=0 := by
    change ActualHead t/10=0
    exact Nat.div_eq_of_lt (Nat.lt_succ_of_le small)
  change nextColumns (ActualColumns t) (ActualWidth t) 1=_
  simpa only [low,Nat.add_zero] using
    (folded_emission_no_overflow (ActualColumns t) (ActualWidth t)
      1 (actual_second_room t) admissible.2.2.2.1 flat)

/-- The complete original second OuterTenEntry route, at the supplied clock. -/
def TenFreshFourteenOrigin (b s : Nat) : Prop :=
  s=b+2 ∧ ActualHead b=14 ∧ ActualHead (b+1)=5 ∧
  ActualGrowth b=1 ∧ ActualGrowth (b+1)=0 ∧
  ActualWidth s=ActualWidth b+1

/-- SAME actual source/middle/terminal cells. The source reflected carry is
retained, so source second3/high0 and second12/high1 are distinct alternatives. -/
def TenFreshFourteenSecondAt (b s r : Nat) : Prop :=
  TenFreshFourteenOrigin b s ∧ TenEntrySecond s r ∧
  (∀ u,u≤s → Admissible (ActualWidth u) (ActualColumns u)) ∧
  (∀ u,u<s →
    ActualWidth (u+1)=nextWidth (ActualColumns u) (ActualWidth u) ∧
    ∀ j,j<ActualWidth (u+1) →
      ActualColumns (u+1) j=nextColumns (ActualColumns u) (ActualWidth u) j) ∧
  1<ActualWidth b ∧ 1<ActualWidth (b+1) ∧ 1<ActualWidth s ∧
  ActualWidth (b+1)=ActualWidth b+1 ∧
  ActualWidth s=ActualWidth (b+1) ∧
  ActualColumns b 1≤18 ∧ ActualHigh b≤1 ∧
  carry (ActualColumns b) (ActualWidth b-1-1)≤1 ∧
  ActualHigh b=
    (ActualColumns b 1+carry (ActualColumns b) (ActualWidth b-1-1))/10 ∧
  carry (ActualColumns b) 1=1 ∧
  carry (ActualColumns b) 2=(ActualColumns b 1+1)/10 ∧
  ActualColumns (b+1) 1=(ActualColumns b 1+1)%10+4+ActualHigh b ∧
  ActualHigh (b+1)=0 ∧
  carry (ActualColumns (b+1)) 1=0 ∧
  carry (ActualColumns (b+1)) 2=0 ∧
  carry (ActualColumns (b+1)) (ActualWidth (b+1)-1-1)=0 ∧
  ActualHigh (b+1)=
    (ActualColumns (b+1) 1+
      carry (ActualColumns (b+1)) (ActualWidth (b+1)-1-1))/10 ∧
  ActualColumns s 1=2*ActualColumns (b+1) 1+
    carry (ActualColumns (b+1)) (ActualWidth (b+1)-1-1) ∧
  ActualColumns (b+1) 1=8 ∧ ActualColumns s 1=16 ∧
  ActualHigh s=1 ∧ carry (ActualColumns s) 2=1 ∧
  ((ActualColumns b 1=3 ∧ ActualHigh b=0 ∧
      carry (ActualColumns b) 2=0) ∨
   (ActualColumns b 1=12 ∧ ActualHigh b=1 ∧
      carry (ActualColumns b) 2=1))

theorem same_ten_fresh_fourteen_second
    (b s r : Nat) (origin : TenFreshFourteenOrigin b s)
    (entry : TenEntrySecond s r) :
    TenFreshFourteenSecondAt b s r := by
  have retainedOrigin := origin
  have retainedEntry := entry
  rcases origin with ⟨time,sourceHead,middleHead,growing,flat,width⟩
  rcases entry with
    ⟨route,_first,_firstCut,_second,_secondCut,_third,_thirdCut,entryModes⟩
  have terminalHead : ActualHead s=10 := route.2.1
  have sourceAd := actual_admissible b
  have middleAd := actual_admissible (b+1)
  have sourceRoom := actual_second_room b
  have middleRoom := actual_second_room (b+1)
  have terminalRoom := actual_second_room s
  have middleWidth : ActualWidth (b+1)=ActualWidth b+1 := by
    have endOne : carry (ActualColumns b) (ActualWidth b)=1 := growing
    change nextWidth (ActualColumns b) (ActualWidth b)=_
    simp [nextWidth,endOne]
  have terminalWidth : ActualWidth s=ActualWidth (b+1) := by omega
  have sourceUpper : ActualColumns b 1≤18 :=
    sourceAd.2.2.1 1 sourceRoom
  have sourceHigh := actual_high_bit b
  have sourceInner := actual_inner_bit b
  have sourceReflected := actual_reflected_second b
  have sourceLow : carry (ActualColumns b) 1=1 := by
    change (ActualHead b+0)/10=1
    rw [sourceHead]
    decide
  have sourceNext : carry (ActualColumns b) 2=
      (ActualColumns b 1+1)/10 := by
    change (ActualColumns b 1+carry (ActualColumns b) 1)/10=_
    rw [sourceLow]
  have growingCell := actual_growing_second b growing (by omega)
  rw [sourceHead] at growingCell
  have growingEquation :
      ActualColumns (b+1) 1=(ActualColumns b 1+1)%10+4+ActualHigh b := by
    omega
  have middleLower : 4≤ActualColumns (b+1) 1 := by omega
  have middleLow : carry (ActualColumns (b+1)) 1=0 := by
    change (ActualHead (b+1)+0)/10=0
    rw [middleHead]
    decide
  have terminalTime : (b+1)+1=s := by omega
  have middleHigh : ActualHigh (b+1)=0 := by
    have endZero : carry (ActualColumns (b+1)) (ActualWidth (b+1))=0 := flat
    have raw := next_column_no_overflow
      (ActualColumns (b+1)) (ActualWidth (b+1)) 0
      middleAd.1 middleAd.2.2.2.1 endZero
    have initial : carry (ActualColumns (b+1)) 0=0 := rfl
    have equation :
        ActualHead ((b+1)+1)+10*carry (ActualColumns (b+1)) 1=
          2*ActualHead (b+1)+ActualHigh (b+1) := by
      simpa only [Nat.zero_add,Nat.sub_zero,endZero,initial,Nat.add_zero] using raw
    rw [terminalTime,terminalHead,middleHead,middleLow] at equation
    omega
  have middleInnerBound := actual_inner_bit (b+1)
  have middleReflected := actual_reflected_second (b+1)
  have middleSum :
      ActualColumns (b+1) 1+
        carry (ActualColumns (b+1)) (ActualWidth (b+1)-1-1)<10 := by
    omega
  have flatCell := actual_flat_second (b+1) flat (by omega)
  rw [terminalTime] at flatCell
  have terminalEquation :
      ActualColumns s 1=2*ActualColumns (b+1) 1+
        carry (ActualColumns (b+1)) (ActualWidth (b+1)-1-1) := by
    omega
  have terminalChoices : ActualColumns s 1=7 ∨ ActualColumns s 1=16 := by
    rcases entryModes with ⟨second,_high,_ordinary⟩ | ⟨second,_high,_ordinary⟩
    · exact Or.inl second
    · exact Or.inr second
  have terminalSecond : ActualColumns s 1=16 := by omega
  have middleSecond : ActualColumns (b+1) 1=8 := by omega
  have middleInner :
      carry (ActualColumns (b+1)) (ActualWidth (b+1)-1-1)=0 := by omega
  have middleNext : carry (ActualColumns (b+1)) 2=0 := by
    change (ActualColumns (b+1) 1+carry (ActualColumns (b+1)) 1)/10=0
    rw [middleSecond,middleLow]
    decide
  have terminalPorts : ActualHigh s=1 ∧ carry (ActualColumns s) 2=1 := by
    rcases entryModes with ⟨second,high,ordinary⟩ | ⟨second,high,ordinary⟩
    · omega
    · exact ⟨high,ordinary⟩
  have sourceModes :
      (ActualColumns b 1=3 ∧ ActualHigh b=0 ∧
        carry (ActualColumns b) 2=0) ∨
      (ActualColumns b 1=12 ∧ ActualHigh b=1 ∧
        carry (ActualColumns b) 2=1) := by
    omega
  refine ⟨retainedOrigin,retainedEntry,?_,?_,
    sourceRoom,middleRoom,terminalRoom,middleWidth,terminalWidth,
    sourceUpper,sourceHigh,sourceInner,sourceReflected,sourceLow,sourceNext,
    growingEquation,middleHigh,middleLow,middleNext,middleInner,middleReflected,
    terminalEquation,middleSecond,terminalSecond,
    terminalPorts.1,terminalPorts.2,sourceModes⟩
  · intro u _
    exact actual_admissible u
  · intro u _
    exact ⟨rfl,fun _ _ => rfl⟩

/-- The fresh14 route cannot supply the retained terminal-second7 family. -/
theorem ten_fresh_fourteen_terminal_seven_impossible
    (b s r : Nat) (origin : TenFreshFourteenOrigin b s)
    (entry : TenEntrySecond s r) (seven : ActualColumns s 1=7) : False := by
  have profile := same_ten_fresh_fourteen_second b s r origin entry
  rcases profile with
    ⟨_origin,_entry,_ad,_maps,_room0,_room1,_room2,_width0,_width1,
      _upper,_high,_inner,_reflected,_low,_next,_growing,_middleHigh,
      _middleLow,_middleNext,_middleInner,_middleReflected,_terminal,
      _middleSecond,terminalSecond,_terminalHigh,_terminalNext,_sourceModes⟩
  omega

def CountOneTenFreshFourteenData (t L W : Nat) (d e g : Nat → Nat) : Prop :=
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
        (∀ a, (s=a+1 ∧ ActualHead a=9 ∧ ActualGrowth a=1 ∧
          ActualWidth s=ActualWidth a+1) → TenFreshNineAt a s ∧ TenFreshPredecessorAt a s ∧ TenFreshTwoDataAt a s ∧ TenFreshGrowingDataAt a s) ∧
        TenFreshEntryDataAt s r ∧
        (∀ b,TenFreshFourteenOrigin b s → TenFreshFourteenSecondAt b s r))

theorem refine_supplied_count_one_ten_fresh_fourteen
    (t L W : Nat) (d e g : Nat → Nat)
    (held : CountOneTenFreshEntryData t L W d e g) :
    CountOneTenFreshEntryData t L W d e g ∧
      CountOneTenFreshFourteenData t L W d e g := by
  refine ⟨held,?_⟩
  obtain ⟨r,count,whole,interior,history,enriched⟩ := held
  refine ⟨r,count,whole,interior,history,?_⟩
  intro one
  obtain ⟨i,event,fourteen,ten,four,two⟩ := enriched one
  refine ⟨i,event,fourteen,ten,four,?_⟩
  intro s entry atTwo
  obtain ⟨columns,past,fresh,reduction⟩ := two s entry atTwo
  exact ⟨columns,past,fresh,reduction,
    fun b origin => same_ten_fresh_fourteen_second b s r origin entry⟩

def SelectedTenFreshFourteenData (t L W : Nat) (d e g : Nat → Nat) : Prop :=
  SelectedTenFreshEntryData t L W d e g ∧
  (columnSum g W 0=11 → CountOneTenFreshFourteenData t L W d e g)

theorem refine_supplied_selected_ten_fresh_fourteen
    (t L W : Nat) (d e g : Nat → Nat)
    (held : SelectedTenFreshEntryData t L W d e g) :
    SelectedTenFreshFourteenData t L W d e g := by
  refine ⟨held,?_⟩
  intro outer
  exact (refine_supplied_count_one_ten_fresh_fourteen
    t L W d e g (held.2 outer)).2

theorem first_hit_ten_fresh_fourteen
    (t L : Nat) (d : Nat → Nat)
    (time : 110≤t) (canonical : Canonical (orbit 196 t) d L)
    (minimal : ∀ u,u≤t → ¬Palindrome (orbit 196 u))
    (palindrome : Palindrome (orbit 196 (t+1))) :
    (((((((((((IncomingEntryCases t L d ∧ IncomingAdjacentCases t L d) ∧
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
      carry (columnSum g W) W=1 → SelectedTenFreshFourteenData t L W d e g) := by
  have held := first_hit_ten_fresh_entry t L d time canonical minimal palindrome
  refine ⟨held,?_⟩
  intro W e g old incoming growing
  exact refine_supplied_selected_ten_fresh_fourteen t L W d e g
    (held.2 W e g old incoming growing)

end Direct196Nongrowth.ThreeEntryElevenReturnTenFreshFourteenSecond
