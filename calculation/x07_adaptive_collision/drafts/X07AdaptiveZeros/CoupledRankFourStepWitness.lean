import P196.X07AdaptiveZeros.CoupledStartingRowPredecessor

/-!
A complete positive predecessor of the supplied three-step starting row.
The old three-step normalization certificates are reused unchanged after
one new full-row normalization. The resulting ordinary history has four
steps and five canonical rows.

The new first prefix1,10,4 is outside the saved mask. This unmasked
physical history therefore does not extend the old all-masked history.
-/
namespace X07AdaptiveZeros.CoupledRankFourStepWitness
open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open PaperBandBudgets PaperRegularNoReturn SevenColumnProjection
open CoupledRankThreeStepWitness

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def halfWord : List Nat :=
  [1,10,4,5,2,5,3,0,0,0,0,0,0,3,5,2,5] ++ List.replicate 13 0

def pairedWord : List Nat := halfWord ++ halfWord.reverse

def columns : Nat → Nat := digitAt pairedWord

theorem word_length : pairedWord.length=60 := by
  decide +kernel

private theorem finite_table : ∀ i : Fin 60,
    columns i.val≤18 ∧ columns i.val=columns (60-1-i.val) ∧
      nextColumns columns 60 i.val=initialColumns i.val := by
  decide +kernel

theorem source_admissible : Admissible 60 columns := by
  refine ⟨by decide,by decide,?_,?_,?_⟩
  · intro i hi
    exact (finite_table ⟨i,hi⟩).1
  · intro i hi
    exact (finite_table ⟨i,hi⟩).2.1
  · intro i hi hmid
    omega

theorem exact_predecessor :
    carry columns 60=0 ∧ nextWidth columns 60=60 ∧
      ∀ i, i<60 → nextColumns columns 60 i=initialColumns i := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro i hi
  exact (finite_table ⟨i,hi⟩).2.2

theorem source_prefix : wordPrefix columns 3=[1,10,4] := by
  decide +kernel

/-- The mask failure is retained, not silently replaced by a different
realization or by the accepted masks of the three later rows. -/
theorem source_outside_mask :
    ¬Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix columns 3) := by
  simpa only [source_prefix] using
    CoupledStartingRowPredecessor.predecessor_prefix_outside_mask

theorem source_gap : gapStep columns 60 (7,13)=(7,13) := by
  decide +kernel

theorem source_band : Band columns 7 13 0 := by
  intro i hlo hhi
  have hi : i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 := by omega
  rcases hi with hi | hi | hi | hi | hi | hi <;> subst i <;> decide +kernel

theorem extended_gap_history :
    gapStep columns 60 (7,13)=(7,13) ∧
      gapStep initialColumns 60 (7,13)=(7,13) ∧
      gapStep middleColumns 60 (7,13)=(8,12) ∧
      gapStep criticalColumns 60 (8,12)=(9,12) :=
  ⟨source_gap,CoupledRankThreeStepWitness.gap_history⟩

private theorem canonical_odd_column_not_palindrome
    (n : Nat) (d : Nat → Nat) (L i : Nat)
    (hc : DecimalDigits.Canonical n d L) (hi : i<L)
    (hodd : columnSum d L i%2=1) :
    ¬Lychrel196.Palindrome n := by
  intro hp
  have hs := (palindrome_value_iff d L hc.2.1
    (Or.inr hc.2.2.1)).mp (by rw [hc.2.2.2]; exact hp)
  have hsym := hs i hi
  simp only [columnSum,reflected] at hodd
  omega

/-- One ordinary positive predecessor realizes the complete old starting
paired row, not merely its eight-column inverse certificate. -/
theorem canonical_predecessor_realized :
    ∃ n d0 d1, 0<n ∧
      DecimalDigits.Canonical n d0 60 ∧
      (∀ i, i<60 → columnSum d0 60 i=columns i) ∧
      ¬Lychrel196.Palindrome n ∧
      DecimalDigits.Canonical (Lychrel196.step n) d1 60 ∧
      (∀ i, i<60 → columnSum d1 60 i=initialColumns i) := by
  have ha := source_admissible
  obtain ⟨n,d0,hn,hcan0,hrep0⟩ := valid_word_realizable columns 60
    ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2
  obtain ⟨d1,hcan1,hr1⟩ := representation_next n d0 columns 60 hcan0 hrep0
  rw [exact_predecessor.2.1] at hcan1 hr1
  have hrep1 : ∀ i, i<60 → columnSum d1 60 i=initialColumns i := by
    intro i hi
    exact (hr1 i hi).trans (exact_predecessor.2.2 i hi)
  have hnp0 : ¬Lychrel196.Palindrome n := by
    apply canonical_odd_column_not_palindrome n d0 60 0 hcan0 (by decide)
    rw [hrep0 0 (by decide)]
    decide +kernel
  exact ⟨n,d0,d1,hn,hcan0,hrep0,hnp0,hcan1,hrep1⟩

/-- Compose the existing suffix normalization endpoints with this actual
predecessor using successive canonical transports. The critical row is the third
ordinary image, but the first row's missing mask remains explicit above. -/
theorem canonical_four_step_realized :
    ∃ n d0 d1 d2 d3 d4, 0<n ∧
      DecimalDigits.Canonical n d0 60 ∧
      (∀ i, i<60 → columnSum d0 60 i=columns i) ∧
      ¬Lychrel196.Palindrome n ∧
      DecimalDigits.Canonical (Lychrel196.step n) d1 60 ∧
      (∀ i, i<60 → columnSum d1 60 i=initialColumns i) ∧
      ¬Lychrel196.Palindrome (Lychrel196.step n) ∧
      DecimalDigits.Canonical (Lychrel196.step (Lychrel196.step n)) d2 60 ∧
      (∀ i, i<60 → columnSum d2 60 i=middleColumns i) ∧
      ¬Lychrel196.Palindrome (Lychrel196.step (Lychrel196.step n)) ∧
      DecimalDigits.Canonical
        (Lychrel196.step (Lychrel196.step (Lychrel196.step n))) d3 60 ∧
      (∀ i, i<60 → columnSum d3 60 i=criticalColumns i) ∧
      ¬Lychrel196.Palindrome
        (Lychrel196.step (Lychrel196.step (Lychrel196.step n))) ∧
      DecimalDigits.Canonical
        (Lychrel196.step (Lychrel196.step (Lychrel196.step (Lychrel196.step n)))) d4 61 ∧
      (∀ i, i<61 → columnSum d4 61 i=afterColumns i) := by
  obtain ⟨n,d0,d1,hn,hcan0,hrep0,hnp0,hcan1,hrep1⟩ :=
    canonical_predecessor_realized
  obtain ⟨d2,hcan2,hr2⟩ := representation_next (Lychrel196.step n)
    d1 initialColumns 60 hcan1 hrep1
  rw [first_step.2.1] at hcan2 hr2
  have hrep2 : ∀ i, i<60 → columnSum d2 60 i=middleColumns i := by
    intro i hi
    exact (hr2 i hi).trans (first_step.2.2 i hi)
  obtain ⟨d3,hcan3,hr3⟩ := representation_next
    (Lychrel196.step (Lychrel196.step n)) d2 middleColumns 60 hcan2 hrep2
  rw [second_step.2.1] at hcan3 hr3
  have hrep3 : ∀ i, i<60 → columnSum d3 60 i=criticalColumns i := by
    intro i hi
    exact (hr3 i hi).trans (second_step.2.2 i hi)
  obtain ⟨d4,hcan4,hrep4⟩ := representation_next
    (Lychrel196.step (Lychrel196.step (Lychrel196.step n)))
    d3 criticalColumns 60 hcan3 hrep3
  rw [critical_next_width] at hcan4 hrep4
  have hnp1 : ¬Lychrel196.Palindrome (Lychrel196.step n) := by
    apply canonical_odd_column_not_palindrome
      (Lychrel196.step n) d1 60 0 hcan1 (by decide)
    rw [hrep1 0 (by decide)]
    decide +kernel
  have hnp2 : ¬Lychrel196.Palindrome (Lychrel196.step (Lychrel196.step n)) := by
    apply canonical_odd_column_not_palindrome
      (Lychrel196.step (Lychrel196.step n)) d2 60 1 hcan2 (by decide)
    rw [hrep2 1 (by decide)]
    decide +kernel
  have hnp3 : ¬Lychrel196.Palindrome
      (Lychrel196.step (Lychrel196.step (Lychrel196.step n))) := by
    apply canonical_odd_column_not_palindrome
      (Lychrel196.step (Lychrel196.step (Lychrel196.step n)))
      d3 60 3 hcan3 (by decide)
    rw [hrep3 3 (by decide)]
    decide +kernel
  exact ⟨n,d0,d1,d2,d3,d4,hn,hcan0,hrep0,hnp0,hcan1,hrep1,hnp1,
    hcan2,hrep2,hnp2,hcan3,hrep3,hnp3,hcan4,hrep4⟩

#print axioms word_length
#print axioms source_admissible
#print axioms exact_predecessor
#print axioms source_prefix
#print axioms source_outside_mask
#print axioms source_gap
#print axioms source_band
#print axioms extended_gap_history
#print axioms canonical_predecessor_realized
#print axioms canonical_four_step_realized
end X07AdaptiveZeros.CoupledRankFourStepWitness
