import P196.Direct196Nongrowth.ThreeEntryElevenReturnTenFreshGrowing
import Actual196FirstHitElevenReturnSourceSevenCore

/-!
SOURCE_ONLY_UNCOMPILED.
The original actual fresh11 -> 2 -> 5 -> 10 entry is incompatible with
TenEntrySecond's actual second7/16. The public source-seven theorem gives
the SAME head11 source second<=15; its original proof is reused.
All fresh9/fresh14 alternatives, supplied witnesses and the whole C11
conclusion remain. No native execution or whole count-one closure is claimed.
-/
namespace Direct196Nongrowth.ThreeEntryElevenReturnTenFreshElevenExcluded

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

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

/- The following eight private helpers are byte-literal copies from
Actual196FirstHitElevenReturnSourceSevenCore. They are local declarations,
not references to another module's private constants. -/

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

/-- The entire original third OuterTenEntry alternative, at its supplied clock. -/
def TenFreshElevenOrigin (b s : Nat) : Prop :=
  s=b+3 ∧ ActualHead b=11 ∧ ActualHead (b+1)=2 ∧ ActualHead (b+2)=5 ∧
  ActualGrowth b=1 ∧ ActualGrowth (b+1)=0 ∧ ActualGrowth (b+2)=0 ∧
  ActualWidth s=ActualWidth b+1

/-- Full actual admissibility and maps accompany the second-column restriction.
Both possible outputs of the coefficient9 final cell remain in the last list. -/
def TenFreshElevenSecondAt (b s : Nat) : Prop :=
  TenFreshElevenOrigin b s ∧
  (∀ u,u≤s → Admissible (ActualWidth u) (ActualColumns u)) ∧
  (∀ u,u<s →
    ActualWidth (u+1)=nextWidth (ActualColumns u) (ActualWidth u) ∧
    ∀ j,j<ActualWidth (u+1) →
      ActualColumns (u+1) j=nextColumns (ActualColumns u) (ActualWidth u) j) ∧
  1<ActualWidth b ∧ 1<ActualWidth (b+1) ∧ 1<ActualWidth (b+2) ∧
  ActualColumns b 1≤15 ∧ ActualHigh b≤1 ∧
  carry (ActualColumns b) (ActualWidth b-1-1)≤1 ∧
  ActualHigh b=
    (ActualColumns b 1+carry (ActualColumns b) (ActualWidth b-1-1))/10 ∧
  ActualColumns (b+1) 1=
    (ActualColumns b 1+1)%10+(11+ActualHigh b)%10 ∧
  ActualColumns (b+1) 1≤10 ∧ ActualHigh (b+1)=1 ∧
  carry (ActualColumns (b+1)) (ActualWidth (b+1)-1-1)≤1 ∧
  ActualHigh (b+1)=
    (ActualColumns (b+1) 1+
      carry (ActualColumns (b+1)) (ActualWidth (b+1)-1-1))/10 ∧
  (ActualColumns (b+1) 1=9 ∨ ActualColumns (b+1) 1=10) ∧
  ActualColumns (b+2) 1=
    ActualColumns (b+1) 1%10+
    (ActualColumns (b+1) 1+
      carry (ActualColumns (b+1)) (ActualWidth (b+1)-1-1))%10 ∧
  (ActualColumns (b+2) 1=0 ∨ ActualColumns (b+2) 1=1 ∨
    ActualColumns (b+2) 1=9) ∧
  carry (ActualColumns (b+2)) (ActualWidth (b+2)-1-1)≤1 ∧
  ActualColumns s 1=
    ActualColumns (b+2) 1%10+
    (ActualColumns (b+2) 1+
      carry (ActualColumns (b+2)) (ActualWidth (b+2)-1-1))%10 ∧
  (ActualColumns s 1=0 ∨ ActualColumns s 1=1 ∨
    ActualColumns s 1=2 ∨ ActualColumns s 1=3 ∨
    ActualColumns s 1=9 ∨ ActualColumns s 1=18)

theorem same_ten_fresh_eleven_second
    (b s : Nat) (origin : TenFreshElevenOrigin b s) :
    TenFreshElevenSecondAt b s := by
  have retained := origin
  rcases origin with ⟨time,h0,h1,h2,g0,g1,g2,width⟩
  have sourceRoom := actual_second_room b
  have firstRoom := actual_second_room (b+1)
  have secondRoom := actual_second_room (b+2)
  have sourceUpper :=
    Direct196Nongrowth.FirstHitElevenReturnSourceSeven.actual_outer_eleven_second_le_fifteen
      b h0
  have sourceHigh := actual_high_bit b
  have sourceInner := actual_inner_bit b
  have sourceReflected := actual_reflected_second b
  have firstCell := actual_growing_second b g0 (by omega)
  rw [h0] at firstCell
  have firstUpper : ActualColumns (b+1) 1≤10 := by omega
  have firstHigh : ActualHigh (b+1)=1 := by
    have ad := actual_admissible (b+1)
    have low : carry (ActualColumns (b+1)) 1=0 := by
      change (ActualHead (b+1)+0)/10=0
      rw [h1]
      decide
    have flat : carry (ActualColumns (b+1)) (ActualWidth (b+1))=0 := g1
    have raw := next_column_no_overflow
      (ActualColumns (b+1)) (ActualWidth (b+1)) 0
      ad.1 ad.2.2.2.1 flat
    have initial : carry (ActualColumns (b+1)) 0=0 := rfl
    have equation :
        ActualHead ((b+1)+1)+10*carry (ActualColumns (b+1)) 1=
          2*ActualHead (b+1)+ActualHigh (b+1) := by
      simpa only [Nat.zero_add,Nat.sub_zero,flat,initial,Nat.add_zero] using raw
    have next : (b+1)+1=b+2 := by omega
    rw [next,h2,h1,low] at equation
    omega
  have firstInner := actual_inner_bit (b+1)
  have firstReflected := actual_reflected_second (b+1)
  have firstModes : ActualColumns (b+1) 1=9 ∨
      ActualColumns (b+1) 1=10 := by omega
  have secondCell := actual_flat_second (b+1) g1 (by omega)
  have secondTime : (b+1)+1=b+2 := by omega
  rw [secondTime] at secondCell
  have secondModes :
      ActualColumns (b+2) 1=0 ∨ ActualColumns (b+2) 1=1 ∨
        ActualColumns (b+2) 1=9 := by omega
  have secondInner := actual_inner_bit (b+2)
  have terminalCell := actual_flat_second (b+2) g2 (by omega)
  have terminalTime : (b+2)+1=s := by omega
  rw [terminalTime] at terminalCell
  have terminalModes :
      ActualColumns s 1=0 ∨ ActualColumns s 1=1 ∨
      ActualColumns s 1=2 ∨ ActualColumns s 1=3 ∨
      ActualColumns s 1=9 ∨ ActualColumns s 1=18 := by omega
  refine ⟨retained,?_,?_,sourceRoom,firstRoom,secondRoom,
    sourceUpper,sourceHigh,sourceInner,sourceReflected,firstCell,firstUpper,
    firstHigh,firstInner,firstReflected,firstModes,secondCell,secondModes,
    secondInner,terminalCell,terminalModes⟩
  · intro u _
    exact actual_admissible u
  · intro u _
    exact ⟨rfl,fun _ _ => rfl⟩

theorem ten_fresh_eleven_impossible
    (b s r : Nat) (origin : TenFreshElevenOrigin b s)
    (entry : TenEntrySecond s r) : False := by
  have profile := same_ten_fresh_eleven_second b s origin
  rcases profile with
    ⟨_origin,_ad,_maps,_room0,_room1,_room2,_upper,_high,_inner,_reflected,
      _grow,_firstUpper,_firstHigh,_firstInner,_firstReflected,_firstModes,
      _flat,_secondModes,_secondInner,_terminal,terminalModes⟩
  rcases entry with
    ⟨_route,_first,_firstCut,_second,_secondCut,_third,_thirdCut,entryModes⟩
  rcases entryModes with ⟨second,_high,_ordinary⟩ | ⟨second,_high,_ordinary⟩
  · omega
  · omega

/-- The entire supplied fresh entry, with only its impossible third route removed. -/
def TenFreshEntryDataAt (s r : Nat) : Prop :=
  TenEntrySecond s r ∧ OuterTenEntry s ∧
  ((∃ a : Nat,
    s=a+1 ∧ ActualHead a=9 ∧ ActualGrowth a=1 ∧
    ActualWidth s=ActualWidth a+1) ∨
   (∃ a : Nat,
    s=a+2 ∧ ActualHead a=14 ∧ ActualHead (a+1)=5 ∧
    ActualGrowth a=1 ∧ ActualGrowth (a+1)=0 ∧
    ActualWidth s=ActualWidth a+1)) ∧
  (∀ b,¬TenFreshElevenOrigin b s)

theorem same_ten_fresh_entry_reduction
    (s r : Nat) (entry : TenEntrySecond s r) (fresh : OuterTenEntry s) :
    TenFreshEntryDataAt s r := by
  refine ⟨entry,fresh,?_,?_⟩
  · rcases fresh with nine | fourteen | eleven
    · exact Or.inl nine
    · exact Or.inr fourteen
    · obtain ⟨b,origin⟩ := eleven
      exact False.elim (ten_fresh_eleven_impossible b s r origin entry)
  · intro b origin
    exact ten_fresh_eleven_impossible b s r origin entry

def CountOneTenFreshEntryData (t L W : Nat) (d e g : Nat → Nat) : Prop :=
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
        TenFreshEntryDataAt s r)

theorem refine_supplied_count_one_ten_fresh_entry
    (t L W : Nat) (d e g : Nat → Nat)
    (held : CountOneTenFreshGrowingData t L W d e g) :
    CountOneTenFreshGrowingData t L W d e g ∧
      CountOneTenFreshEntryData t L W d e g := by
  refine ⟨held,?_⟩
  obtain ⟨r,count,whole,interior,history,enriched⟩ := held
  refine ⟨r,count,whole,interior,history,?_⟩
  intro one
  obtain ⟨i,event,fourteen,ten,four,two⟩ := enriched one
  refine ⟨i,event,fourteen,ten,four,?_⟩
  intro s entry atTwo
  obtain ⟨columns,past,fresh⟩ := two s entry atTwo
  have origin : OuterTenEntry s := by
    obtain ⟨digits,canonical,sameWidth,representation,earlierRows,maps,
      a,pastCount,pastTime,pastEntry,heads,edges,width,first,
      seconds,support,third,fourth,zero,last,countZero,same,origin⟩ := past
    exact origin
  exact ⟨columns,past,fresh,same_ten_fresh_entry_reduction s r entry origin⟩

def SelectedTenFreshEntryData (t L W : Nat) (d e g : Nat → Nat) : Prop :=
  SelectedTenFreshGrowingData t L W d e g ∧
  (columnSum g W 0=11 → CountOneTenFreshEntryData t L W d e g)

theorem refine_supplied_selected_ten_fresh_entry
    (t L W : Nat) (d e g : Nat → Nat)
    (held : SelectedTenFreshGrowingData t L W d e g) :
    SelectedTenFreshEntryData t L W d e g := by
  refine ⟨held,?_⟩
  intro outer
  exact (refine_supplied_count_one_ten_fresh_entry
    t L W d e g (held.2 outer)).2

theorem first_hit_ten_fresh_entry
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
      carry (columnSum g W) W=1 → SelectedTenFreshEntryData t L W d e g) := by
  have held := first_hit_ten_fresh_growing t L d time canonical minimal palindrome
  refine ⟨held,?_⟩
  intro W e g old incoming growing
  exact refine_supplied_selected_ten_fresh_entry t L W d e g
    (held.2 W e g old incoming growing)

end Direct196Nongrowth.ThreeEntryElevenReturnTenFreshElevenExcluded
