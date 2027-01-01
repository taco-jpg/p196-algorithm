import P196.Direct196Nongrowth.ThreeEntryElevenReturnSecondHighModel

/-!
SOURCE_ONLY_UNCOMPILED.
This is a variable-width restriction on the SAME selected count-one history.
It retains both original pre-S routes and derives their actual second-column
and carry correlations. No count-one exclusion or extra occurrence premise
is asserted. The fixed C2 model is diagnostic, not the target of this result.
-/
namespace Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.FirstHitIncomingElevenTemporal
open Direct196Nongrowth.ThreeEntryIncomingAdjacent
open Direct196Nongrowth.ThreeEntryElevenReturnInterior
open Direct196Nongrowth.ThreeEntryElevenReturnSecondHighModel

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

/- The following seven private helpers are literal source copies from
Actual196FirstHitElevenReturnSourceSevenCore, also byte-identical to the
corresponding helpers in Actual196OuterTenReturnSecondColumnsCore. -/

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

private theorem actual_width_bound (t : Nat) :
    t+8≤4*ActualWidth t := by
  have initial := NormalizationBridge.canonical_admissible
    196 SeedDigits 3 seed_canonical
  have bound := DecimalWidthGrowth.width_lower_bound
    (columnSum SeedDigits 3) 3 t initial
  change t+4*3≤4*ActualWidth t+4 at bound
  omega

/-- The entire original two-step entry, followed by its new actual
second-column and carry correlations. -/
def FourteenEntrySecond (s r : Nat) : Prop :=
  (r=s+2 ∧ ActualHead s=14 ∧ ActualHead (s+1)=5 ∧ ActualHead r=11 ∧
    ActualGrowth s=1 ∧ ActualGrowth (s+1)=0 ∧ ActualHigh (s+1)=1 ∧
    ActualWidth r=ActualWidth s+1) ∧
  ActualColumns (s+1) 1=13 ∧
  carry (ActualColumns (s+1)) (ActualWidth (s+1)-1-1)=1 ∧
  ((ActualColumns s 1=8 ∧ ActualHigh s=0 ∧ carry (ActualColumns s) 2=0) ∨
    (ActualColumns s 1=17 ∧ ActualHigh s=1 ∧ carry (ActualColumns s) 2=1))

/-- The entire original four-step entry. This exits at head11, so a
FourStepTenReturn theorem ending at head10 is not a supplier for this route. -/
def TenEntrySecond (s r : Nat) : Prop :=
  (r=s+4 ∧ ActualHead s=10 ∧ ActualHead (s+1)=1 ∧
    ActualHead (s+2)=2 ∧ ActualHead (s+3)=5 ∧ ActualHead r=11 ∧
    ActualGrowth s=1 ∧ ActualGrowth (s+1)=0 ∧
    ActualGrowth (s+2)=0 ∧ ActualGrowth (s+3)=0 ∧
    ActualHigh (s+1)=0 ∧ ActualHigh (s+2)=1 ∧ ActualHigh (s+3)=1 ∧
    ActualWidth r=ActualWidth s+1) ∧
  ActualColumns (s+1) 1=8 ∧
  carry (ActualColumns (s+1)) (ActualWidth (s+1)-1-1)=0 ∧
  ActualColumns (s+2) 1=16 ∧
  carry (ActualColumns (s+2)) (ActualWidth (s+2)-1-1)=1 ∧
  ActualColumns (s+3) 1=13 ∧
  carry (ActualColumns (s+3)) (ActualWidth (s+3)-1-1)=1 ∧
  ((ActualColumns s 1=7 ∧ ActualHigh s=0 ∧ carry (ActualColumns s) 2=0) ∨
    (ActualColumns s 1=16 ∧ ActualHigh s=1 ∧ carry (ActualColumns s) 2=1))

/-- All preceding rows remain the original actual196 rows, with complete
admissibility (including true centers) and complete actual transition maps. -/
def EntryHistoryData (r : Nat) : Prop :=
  OuterElevenEntry r ∧
  (∀ u,u≤r → Admissible (ActualWidth u) (ActualColumns u)) ∧
  (∀ u,u<r →
    ActualWidth (u+1)=nextWidth (ActualColumns u) (ActualWidth u) ∧
    ∀ j,j<ActualWidth (u+1) →
      ActualColumns (u+1) j=nextColumns (ActualColumns u) (ActualWidth u) j) ∧
  r+8≤4*ActualWidth r ∧
  ((∃ s,FourteenEntrySecond s r) ∨ (∃ s,TenEntrySecond s r))

theorem same_actual_entry_second
    (r : Nat) (entry : OuterElevenEntry r)
    (second : ActualColumns r 1=7) :
    EntryHistoryData r := by
  refine ⟨entry,?_,?_,actual_width_bound r,?_⟩
  · intro u _
    exact actual_admissible u
  · intro u _
    exact ⟨rfl,fun _ _ => rfl⟩
  · rcases entry with fourteen | ten
    · obtain ⟨s,time,h0,h1,hr,g0,g1,a1,width⟩ := fourteen
      have flatSecond := actual_flat_second (s+1) g1 (by omega)
      have join : (s+1)+1=r := by omega
      rw [join,second] at flatSecond
      have secondBound :=
        (actual_admissible (s+1)).2.2.1 1 (actual_second_room (s+1))
      have innerBound := actual_inner_bit (s+1)
      have reflected := actual_reflected_second (s+1)
      rw [a1] at reflected
      have middle : ActualColumns (s+1) 1=13 ∧
          carry (ActualColumns (s+1)) (ActualWidth (s+1)-1-1)=1 := by omega
      have growingSecond := actual_growing_second s g0 (by omega)
      rw [middle.1,h0] at growingSecond
      have sourceBound := (actual_admissible s).2.2.1 1 (actual_second_room s)
      have sourceInner := actual_inner_bit s
      have sourceReflected := actual_reflected_second s
      have lowCarry : carry (ActualColumns s) 1=1 := by
        change (ActualHead s+0)/10=1
        omega
      have sourceNext : carry (ActualColumns s) 2=
          (ActualColumns s 1+1)/10 := by
        change (ActualColumns s 1+carry (ActualColumns s) 1)/10=_
        rw [lowCarry]
      have sourceModes :
          (ActualColumns s 1=8 ∧ ActualHigh s=0 ∧ carry (ActualColumns s) 2=0) ∨
          (ActualColumns s 1=17 ∧ ActualHigh s=1 ∧ carry (ActualColumns s) 2=1) := by
        omega
      exact Or.inl ⟨s,⟨time,h0,h1,hr,g0,g1,a1,width⟩,
        middle.1,middle.2,sourceModes⟩
    · obtain ⟨s,time,h0,h1,h2,h3,hr,g0,g1,g2,g3,a1,a2,a3,width⟩ := ten
      have flatThree := actual_flat_second (s+3) g3 (by omega)
      have joinThree : (s+3)+1=r := by omega
      rw [joinThree,second] at flatThree
      have boundThree :=
        (actual_admissible (s+3)).2.2.1 1 (actual_second_room (s+3))
      have innerThree := actual_inner_bit (s+3)
      have reflectedThree := actual_reflected_second (s+3)
      rw [a3] at reflectedThree
      have third : ActualColumns (s+3) 1=13 ∧
          carry (ActualColumns (s+3)) (ActualWidth (s+3)-1-1)=1 := by omega
      have flatTwo := actual_flat_second (s+2) g2 (by omega)
      have joinTwo : (s+2)+1=s+3 := by omega
      rw [joinTwo,third.1] at flatTwo
      have boundTwo :=
        (actual_admissible (s+2)).2.2.1 1 (actual_second_room (s+2))
      have innerTwo := actual_inner_bit (s+2)
      have reflectedTwo := actual_reflected_second (s+2)
      rw [a2] at reflectedTwo
      have middle : ActualColumns (s+2) 1=16 ∧
          carry (ActualColumns (s+2)) (ActualWidth (s+2)-1-1)=1 := by omega
      have flatOne := actual_flat_second (s+1) g1 (by omega)
      have joinOne : (s+1)+1=s+2 := by omega
      rw [joinOne,middle.1] at flatOne
      have boundOne :=
        (actual_admissible (s+1)).2.2.1 1 (actual_second_room (s+1))
      have innerOne := actual_inner_bit (s+1)
      have reflectedOne := actual_reflected_second (s+1)
      rw [a1] at reflectedOne
      have first : ActualColumns (s+1) 1=8 ∧
          carry (ActualColumns (s+1)) (ActualWidth (s+1)-1-1)=0 := by omega
      have growingSecond := actual_growing_second s g0 (by omega)
      rw [first.1,h0] at growingSecond
      have sourceBound := (actual_admissible s).2.2.1 1 (actual_second_room s)
      have sourceInner := actual_inner_bit s
      have sourceReflected := actual_reflected_second s
      have lowCarry : carry (ActualColumns s) 1=1 := by
        change (ActualHead s+0)/10=1
        omega
      have sourceNext : carry (ActualColumns s) 2=
          (ActualColumns s 1+1)/10 := by
        change (ActualColumns s 1+carry (ActualColumns s) 1)/10=_
        rw [lowCarry]
      have sourceModes :
          (ActualColumns s 1=7 ∧ ActualHigh s=0 ∧ carry (ActualColumns s) 2=0) ∨
          (ActualColumns s 1=16 ∧ ActualHigh s=1 ∧ carry (ActualColumns s) 2=1) := by
        omega
      exact Or.inr ⟨s,⟨time,h0,h1,h2,h3,hr,g0,g1,g2,g3,a1,a2,a3,width⟩,
        first.1,first.2,middle.1,middle.2,third.1,third.2,sourceModes⟩

/-- The complete original count-bearing terminal tuple and first-boundary
record remain literal. The new history uses that SAME r and count. -/
def CountOneEntryData (t L W : Nat) (d e g : Nat → Nat) : Prop :=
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
      (110≤t → 104≤r ∧ 28≤ActualWidth r))

private theorem refine_count_one_entry
    (t L W : Nat) (d e g : Nat → Nat)
    (held : CountOneTerminalData t L W d e g) :
    CountOneEntryData t L W d e g := by
  obtain ⟨r,count,whole,interior⟩ := held
  obtain ⟨time,entry,heads,edges,width,bound,first,oneResult,nineResult⟩ := whole
  refine ⟨r,count,⟨time,entry,heads,edges,width,bound,first,oneResult,nineResult⟩,
    interior,?_⟩
  intro one
  refine ⟨same_actual_entry_second r entry (oneResult one).1,?_⟩
  intro late
  have actualBound := actual_width_bound r
  omega

/-- The entire strengthened C2 selected conclusion is first. -/
def SelectedEntryHistoryData (t L W : Nat) (d e g : Nat → Nat) : Prop :=
  (SelectedInteriorData t L W d e g ∧
    (∀ (K : Nat) (S P R : Nat → Nat),
      ReturnRows K W L S P R (columnSum g W) (columnSum e L) →
      ReturnRowsWithSecondHigh K W L S P R
        (columnSum g W) (columnSum e L))) ∧
  (columnSum g W 0=11 → CountOneEntryData t L W d e g)

theorem same_selected_eleven_entry_history
    (t L W : Nat) (d e g : Nat → Nat)
    (old : IncomingEntryProfiledRun t L 3 W d e g)
    (canonical : Canonical (orbit 196 (t-3)) g W)
    (growing : carry (columnSum g W) W=1) :
    SelectedEntryHistoryData t L W d e g := by
  have retained := same_selected_eleven_second_high t L W d e g old canonical growing
  refine ⟨retained,?_⟩
  intro outer
  exact refine_count_one_entry t L W d e g (retained.1.2.2 outer)

theorem first_hit_eleven_entry_history
    (t L : Nat) (d : Nat → Nat)
    (time : 110≤t) (canonical : Canonical (orbit 196 t) d L)
    (minimal : ∀ u,u≤t → ¬Palindrome (orbit 196 u))
    (palindrome : Palindrome (orbit 196 (t+1))) :
    (IncomingEntryCases t L d ∧ IncomingAdjacentCases t L d) ∧
    (∀ (W : Nat) (e g : Nat → Nat),
      IncomingEntryProfiledRun t L 3 W d e g →
      Canonical (orbit 196 (t-3)) g W →
      carry (columnSum g W) W=1 → SelectedEntryHistoryData t L W d e g) := by
  refine ⟨first_hit_incoming_adjacent_cases t L d time canonical minimal palindrome,?_⟩
  intro W e g old incoming growing
  exact same_selected_eleven_entry_history t L W d e g old incoming growing

#print axioms same_actual_entry_second
#print axioms same_selected_eleven_entry_history
#print axioms first_hit_eleven_entry_history

end Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory
