import P196.Direct196Nongrowth.KFourUnitFourK34Physical
import P196.Direct196Nongrowth.KFourUnitFourEarlierHighActual
import P196.Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore

/-!
Fixed K34 binding to literal existing physical predicates. These are the
unrelated seed's local rows, not actual orbit196 rows. The complete
FirstHighCut, departure, final_low and E18 lower arm are retained.
The first seven-escape is s = k = 5.
SOURCE_ONLY_UNCOMPILED. No original29 or original13 counterexample.
-/
namespace Direct196Nongrowth.KFourUnitFourK34RawFrame

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourK34Physical
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.KFourUnitFourEarlierImageCore
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourEarlierHighActual
open Direct196Nongrowth.KFourUnitFourPositiveInterior
open Direct196Nongrowth.KFourUnitFourPositiveInteriorCore
open Direct196Nongrowth.KFourPositiveSecondCore
open Direct196Nongrowth.KFourPositiveContinuationCore
open Direct196Nongrowth.KFourPositiveQuartetCore
open Direct196Nongrowth.KFourPositiveExitResetCore
open Direct196Nongrowth.KFourUnitFourCoupledExitCore
open Direct196Nongrowth.KFourUnitFourSmallCouplingCore
open Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore

set_option autoImplicit false
set_option Elab.async false

private abbrev P := wordRow 0
private abbrev Q := wordRow 1
private abbrev Z := wordRow 2
private abbrev Y := wordRow 3
private abbrev A := wordRow 4
private abbrev B := wordRow 5
private abbrev G := wordRow 6
private abbrev E := wordRow 7


private theorem next_nongrowing_congr
    (q r : Nat → Nat) (L : Nat)
    (hqr : ∀ i, i < L → q i = r i) (hr : carry r L = 0)
    (i : Nat) (hi : i < L) :
    nextColumns q L i = nextColumns r L i := by
  have hq : carry q L = 0 :=
    (carry_congr_upto q r L hqr L (Nat.le_refl L)).trans hr
  have hlo := output_congr_upto q r L hqr i hi
  have hhi := output_congr_upto q r L hqr (L - 1 - i) (by omega)
  simp only [nextColumns, hq, hr, if_true, columnSum, reflected]
  rw [hlo, hhi]

private theorem f_row (i : Nat) (hi : i < 37) :
    row1 E 37 i = wordRow 8 i := by
  exact word_columns 7 (by decide) i hi

private theorem h_row (i : Nat) (hi : i < 37) :
    row2 E 37 i = wordRow 9 i := by
  change nextColumns (row1 E 37) 37 i = wordRow 9 i
  calc
    nextColumns (row1 E 37) 37 i =
        nextColumns (wordRow 8) 37 i :=
      next_nongrowing_congr (row1 E 37) (wordRow 8) 37
        f_row (by decide +kernel) i hi
    _ = wordRow 9 i := word_columns 8 (by decide) i hi

private theorem d_row (i : Nat) (hi : i < 37) :
    row3 E 37 i = wordRow 10 i := by
  change nextColumns (row2 E 37) 37 i = wordRow 10 i
  calc
    nextColumns (row2 E 37) 37 i =
        nextColumns (wordRow 9) 37 i :=
      next_nongrowing_congr (row2 E 37) (wordRow 9) 37
        h_row (by decide +kernel) i hi
    _ = wordRow 10 i := word_columns 9 (by decide) i hi

private theorem f_carry (i : Nat) (hi : i ≤ 37) :
    carry (row1 E 37) i = carry (wordRow 8) i :=
  carry_congr_upto (row1 E 37) (wordRow 8) 37 f_row i hi

private theorem h_carry (i : Nat) (hi : i ≤ 37) :
    carry (row2 E 37) i = carry (wordRow 9) i :=
  carry_congr_upto (row2 E 37) (wordRow 9) 37 h_row i hi

private theorem d_bounded : ∀ i : Fin 37, wordRow 10 i ≤ 9 := by
  decide +kernel


theorem control_four_rows :
    FourStepRows (wordRow 0) (wordRow 1) (wordRow 2)
      (wordRow 3) (wordRow 4) 34 := by
  refine {
    p_admissible := word_admissible 0 (by decide)
    w_admissible := word_admissible 1 (by decide)
    z_admissible := word_admissible 2 (by decide)
    y_admissible := word_admissible 3 (by decide)
    a_admissible := word_admissible 4 (by decide)
    p_nongrowth := by decide +kernel
    w_growth := by decide +kernel
    z_nongrowth := by decide +kernel
    y_nongrowth := by decide +kernel
    pw_columns := ?_
    wz_columns := ?_
    zy_columns := ?_
    ya_columns := ?_ }
  · intro i hi
    exact word_columns 0 (by decide) i hi
  · intro i hi
    exact word_columns 1 (by decide) i hi
  · intro i hi
    exact word_columns 2 (by decide) i hi
  · intro i hi
    exact word_columns 3 (by decide) i hi

theorem control_final_low : LowWordContext (wordRow 7) 37 := by
  refine {
    admissible := word_admissible 7 (by decide)
    source_nongrowing := by decide +kernel
    first_nongrowing := ?_
    second_nongrowing := ?_
    whole_low := ?_ }
  · rw [f_carry 37 (Nat.le_refl 37)]
    decide +kernel
  · rw [h_carry 37 (Nat.le_refl 37)]
    decide +kernel
  · intro i hi
    rw [d_row i hi]
    exact d_bounded ⟨i, hi⟩

theorem control_coupled_rows :
    CoupledRows (wordRow 4) (wordRow 5) (wordRow 6) (wordRow 7) 35 36 := by
  refine {
    incoming_admissible := word_admissible 4 (by decide)
    incoming_growing := by decide +kernel
    width := by decide
    incoming_columns := ?_
    outgoing := ?_
    final_low := control_final_low }
  · intro i hi
    exact word_columns 4 (by decide) i hi
  · refine {
      source_admissible := word_admissible 5 (by decide)
      middle_admissible := word_admissible 6 (by decide)
      source_nongrowing := by decide +kernel
      middle_growing := by decide +kernel
      source_columns := ?_
      middle_columns := ?_ }
    · intro i hi
      exact word_columns 5 (by decide) i hi
    · intro i hi
      exact word_columns 6 (by decide) i hi


theorem control_first_high : FirstHighCut (wordRow 0) 34 3 3 := by
  refine {
    start := by decide
    valid := by decide
    half := by decide
    large := by decide +kernel
    before := ?_
    low_carries := ?_
    next_low := by decide +kernel
    reflected := by decide +kernel
    reflected_bit := by decide +kernel
    low_digit := by decide +kernel
    high_digit := by decide +kernel
    pair := by decide +kernel
    pair_bound := by decide +kernel
    previous := ?_
    centre := ?_ }
  · intro i hi
    have h : ∀ n : Fin 3, wordRow 0 n ≤ 9 := by decide +kernel
    exact h ⟨i, hi⟩
  · intro i hi
    have h : ∀ n : Fin 4, carry (wordRow 0) n = 0 := by decide +kernel
    exact h ⟨i, by omega⟩
  · intro _
    decide +kernel
  · intro h
    omega

theorem control_earlier_prefix :
    SameIncomingDigits (wordDigits 0) (wordDigits 1) 34 34 ∧
    SameIncomingDigits (wordDigits 1) (wordDigits 2) 34 35 ∧
    EarlierPrefix (wordDigits 0) (wordDigits 1) 34 34 ∧
    PreviousPrefixCases (wordDigits 1) (wordDigits 2) 34 35 ∧
    CoupledEarlierThird (wordDigits 0) (wordDigits 1) (wordDigits 2) 34 34 35 ∧
    EarlierHighAlternatives (wordRow 0) (wordRow 1) (wordRow 2) 34 3 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact canonical_step_digits (wordNumber 0) (wordNumber 1) 34 34
      (wordDigits 0) (wordDigits 1) (word_canonical 0 (by decide))
      (word_canonical 1 (by decide)) (word_step 0 (by decide))
  · exact canonical_step_digits (wordNumber 1) (wordNumber 2) 34 35
      (wordDigits 1) (wordDigits 2) (word_canonical 1 (by decide))
      (word_canonical 2 (by decide)) (word_step 1 (by decide))
  · constructor <;> simp only [EarlierThird] <;> decide +kernel
  · unfold PreviousPrefixCases NongrowingThird GrowingThird
    decide +kernel
  · unfold CoupledEarlierThird
    decide +kernel
  · unfold EarlierHighAlternatives
    apply Or.inr
    decide +kernel

theorem control_incoming_ports :
    RetainedIncomingPorts 36 35 35 35
      (wordDigits 5) (wordDigits 4) (wordDigits 2) (wordDigits 3) := by
  unfold RetainedIncomingPorts
  decide +kernel


private theorem nine_cut : NineCut B G 36 3 := by
  constructor <;> decide +kernel

private theorem nine_exit : NineExit B G E 36 3 := by
  constructor <;> decide +kernel

private theorem incoming_cut : IncomingNineCut A 35 3 := by
  constructor <;> decide +kernel

private theorem triple_cut : TripleLowCut E 37 3 := by
  unfold TripleLowCut
  rw [f_carry 3 (by decide), h_carry 3 (by decide)]
  decide +kernel

private theorem triple_guard :
    Direct196Nongrowth.TripleLowGuard
      (2 * A 3 + backCarry B 36 4 - 9)
      (carry E 33) (carry (row1 E 37) 33) (carry (row2 E 37) 33) := by
  rw [f_carry 33 (by decide), h_carry 33 (by decide)]
  unfold Direct196Nongrowth.TripleLowGuard
  decide +kernel

theorem control_departure :
    RetainedDepartureAt (wordRow 4) (wordRow 5) (wordRow 6)
      (wordRow 7) (wordRow 3) (wordRow 2) 35 36 3 5 := by
  unfold RetainedDepartureAt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · intro i hlo hhi
    have he : i = 2 := by omega
    subst i
    decide +kernel
  · intro i hlo hhi
    have he : i = 2 := by omega
    subst i
    decide +kernel
  · exact nine_cut
  · exact nine_exit
  · decide
  · decide
  · decide
  · decide +kernel
  · intro i hlo hhi
    omega
  · exact incoming_cut
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact triple_cut
  · intro i hlo hhi
    have he : i = 2 := by omega
    subst i
    rw [f_row 2 (by decide), h_row 2 (by decide)]
    decide +kernel
  · exact triple_guard
  · decide +kernel
  · decide +kernel
  · intro he
    have hv : E 3 = 5 := by decide +kernel
    omega
  · intro he
    have hv : E 3 = 5 := by decide +kernel
    omega
  · intro he
    have hv : E 3 = 5 := by decide +kernel
    omega
  · intro he
    have hv : E 3 = 5 := by decide +kernel
    omega
  · intro he
    have hv : E 3 = 5 := by decide +kernel
    omega
  · intro he
    have hv : E 3 = 5 := by decide +kernel
    omega
  · intro he
    have hv : E 3 = 5 := by decide +kernel
    omega


private theorem following_cell : IncomingFollowingCell A B 35 3 := by
  constructor <;> decide +kernel

private theorem step_ports : StepPorts B G E 36 4 := by
  constructor <;> decide +kernel

private theorem phase_four : FiveOutputPhase E 37 4 := by
  unfold FiveOutputPhase
  rw [f_carry 4 (by decide), h_carry 4 (by decide)]
  decide +kernel

private theorem phase_five : FiveOutputPhase E 37 5 := by
  unfold FiveOutputPhase
  rw [f_carry 5 (by decide), h_carry 5 (by decide)]
  decide +kernel

private theorem lower_cut : LowerMiddleNineCut G E 36 5 := by
  unfold LowerMiddleNineCut
  decide +kernel

theorem control_seven_following :
    SevenFiveFollowing (wordRow 4) (wordRow 5) (wordRow 6) (wordRow 7)
      35 36 3 5 := by
  unfold SevenFiveFollowing
  refine ⟨following_cell, step_ports, ?_, ?_, phase_four, Or.inr ?_⟩
  · decide +kernel
  · decide +kernel
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, Or.inl ?_⟩
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · refine ⟨?_, ?_, ?_, ?_, phase_five, lower_cut, ?_⟩
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · refine ⟨5, by decide, by decide, by decide, lower_cut, ?_, ?_, ?_, ?_⟩
        · decide +kernel
        · decide +kernel
        · rw [d_row 5 (by decide)]
          decide +kernel
        · intro n hlo hhi
          omega

theorem control_eighteen_next :
    LowerFourNextColumns (wordRow 1) (wordRow 2) (wordRow 3)
      (wordRow 4) (wordRow 5) (wordRow 6) (wordRow 7) 34 36 := by
  unfold LowerFourNextColumns
  rw [f_carry 6 (by decide), h_carry 6 (by decide)]
  decide +kernel


theorem control_selected_ports :
    wordRow 1 1 = 18 ∧ wordRow 1 2 = 9 ∧
    wordRow 4 3 = 7 ∧ wordRow 7 1 = 1 ∧ wordRow 7 3 = 5 ∧
    wordRow 7 4 = 4 ∧ wordRow 7 5 = 18 ∧ wordRow 2 7 = 3 ∧
    wordRow 6 7 ≤ 17 ∧
    wordDigits 1 3 = wordRow 0 3 - 10 ∧
    wordDigits 1 (34 - 1 - 3) =
      wordRow 0 3 - 10 + carry (wordRow 0) (34 - 1 - 3) ∧
    wordRow 1 3 = 2 * (wordRow 0 3 - 10) +
      carry (wordRow 0) (34 - 1 - 3) ∧
    (wordRow 0 2 ≤ 8 ∧ carry (wordRow 0) (34 - 3 + 1) = 0 ∧
      wordRow 1 2 = 2 * wordRow 0 2 + 1) ∧
    wordRow 2 3 + 10 * (carry (wordRow 1) 4 + carry (wordRow 1) 32) =
      2 * (wordRow 0 3 - 10) + carry (wordRow 0) 30 +
      wordRow 1 2 + carry (wordRow 1) 3 + carry (wordRow 1) 31 ∧
    wordRow 5 0 = 5 ∧ wordRow 5 1 = 4 ∧ wordRow 5 2 = 9 ∧
    wordDigits 5 0 = 4 ∧ wordDigits 10 0 = 4 ∧
    wordRow 10 0 = 8 ∧ carry (wordRow 10) 37 = 0 := by
  decide +kernel

/-- P is at 102; the supplied w/Q is at 103; D and the palindrome
are at 112 and 113. These equalities pin the relative clock only. -/
theorem control_clock_alignment :
    112 - 10 = (102 : Nat) ∧ 112 - 9 = 103 ∧
    112 - 8 = 104 ∧ 112 - 7 = 105 ∧ 112 - 6 = 106 ∧
    112 - 5 = 107 ∧ 112 - 4 = 108 ∧ 112 - 3 = 109 ∧
    112 - 2 = 110 ∧ 112 - 1 = 111 ∧ 112 + 0 = 112 ∧ 112 + 1 = 113 := by
  decide +kernel


/-- The raw frame is inhabited by one complete symmetric physical
history. Exact actual196 canonical anchors and the earlier global
first-hit history are deliberately absent, not replaced by surrogates. -/
def FixedRawFrame : Prop :=
  (∀ n, n < 12 → Canonical (wordNumber n) (wordDigits n) (wordWidth n)) ∧
    (∀ n, n < 11 → step (wordNumber n) = wordNumber (n + 1)) ∧
    (∀ n, n < 11 →
      nextWidth (wordRow n) (wordWidth n) = wordWidth (n + 1) ∧
      (∀ i, i < wordWidth (n + 1) →
        nextColumns (wordRow n) (wordWidth n) i = wordRow (n + 1) i)) ∧
    (SameIncomingDigits (wordDigits 0) (wordDigits 1) 34 34 ∧
    SameIncomingDigits (wordDigits 1) (wordDigits 2) 34 35 ∧
    EarlierPrefix (wordDigits 0) (wordDigits 1) 34 34 ∧
    PreviousPrefixCases (wordDigits 1) (wordDigits 2) 34 35 ∧
    CoupledEarlierThird (wordDigits 0) (wordDigits 1) (wordDigits 2) 34 34 35 ∧
    EarlierHighAlternatives (wordRow 0) (wordRow 1) (wordRow 2) 34 3 5) ∧
    RetainedIncomingPorts 36 35 35 35
      (wordDigits 5) (wordDigits 4) (wordDigits 2) (wordDigits 3) ∧
    FourStepRows (wordRow 0) (wordRow 1) (wordRow 2)
      (wordRow 3) (wordRow 4) 34 ∧
    CoupledRows (wordRow 4) (wordRow 5) (wordRow 6) (wordRow 7) 35 36 ∧
    LowWordContext (wordRow 7) 37 ∧
    FirstHighCut (wordRow 0) 34 3 3 ∧
    RetainedDepartureAt (wordRow 4) (wordRow 5) (wordRow 6)
      (wordRow 7) (wordRow 3) (wordRow 2) 35 36 3 5 ∧
    SevenFiveFollowing (wordRow 4) (wordRow 5) (wordRow 6) (wordRow 7)
      35 36 3 5 ∧
    LowerFourNextColumns (wordRow 1) (wordRow 2) (wordRow 3)
      (wordRow 4) (wordRow 5) (wordRow 6) (wordRow 7) 34 36 ∧
    (wordRow 1 1 = 18 ∧ wordRow 1 2 = 9 ∧
    wordRow 4 3 = 7 ∧ wordRow 7 1 = 1 ∧ wordRow 7 3 = 5 ∧
    wordRow 7 4 = 4 ∧ wordRow 7 5 = 18 ∧ wordRow 2 7 = 3 ∧
    wordRow 6 7 ≤ 17 ∧
    wordDigits 1 3 = wordRow 0 3 - 10 ∧
    wordDigits 1 (34 - 1 - 3) =
      wordRow 0 3 - 10 + carry (wordRow 0) (34 - 1 - 3) ∧
    wordRow 1 3 = 2 * (wordRow 0 3 - 10) +
      carry (wordRow 0) (34 - 1 - 3) ∧
    (wordRow 0 2 ≤ 8 ∧ carry (wordRow 0) (34 - 3 + 1) = 0 ∧
      wordRow 1 2 = 2 * wordRow 0 2 + 1) ∧
    wordRow 2 3 + 10 * (carry (wordRow 1) 4 + carry (wordRow 1) 32) =
      2 * (wordRow 0 3 - 10) + carry (wordRow 0) 30 +
      wordRow 1 2 + carry (wordRow 1) 3 + carry (wordRow 1) 31 ∧
    wordRow 5 0 = 5 ∧ wordRow 5 1 = 4 ∧ wordRow 5 2 = 9 ∧
    wordDigits 5 0 = 4 ∧ wordDigits 10 0 = 4 ∧
    wordRow 10 0 = 8 ∧ carry (wordRow 10) 37 = 0) ∧
    (112 - 10 = (102 : Nat) ∧ 112 - 9 = 103 ∧
    112 - 8 = 104 ∧ 112 - 7 = 105 ∧ 112 - 6 = 106 ∧
    112 - 5 = 107 ∧ 112 - 4 = 108 ∧ 112 - 3 = 109 ∧
    112 - 2 = 110 ∧ 112 - 1 = 111 ∧ 112 + 0 = 112 ∧ 112 + 1 = 113) ∧
    (110 ≤ (112 : Nat) ∧ 112 + 2 ≤ 4 * wordWidth 1 ∧
      2 * wordWidth 1 + 2 ≤ 112 ∧ 28 ≤ wordWidth 1 ∧
      112 - 10 = 102 ∧ 112 - 9 = 103 ∧ 112 + 1 = 113) ∧
    (Palindrome (orbit (wordNumber 0) 11) ∧
      (∀ n, n < 11 → ¬ Palindrome (orbit (wordNumber 0) n))) ∧
    (∀ n, n < 12 →
      wordNumber n % 11 = orbit 196 (102 + n) % 11 ∧
      wordNumber n % 9 = orbit 196 (102 + n) % 9)

theorem fixed_raw_frame : FixedRawFrame := by
  unfold FixedRawFrame
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    exact word_canonical n hn
  · intro n hn
    exact word_step n hn
  · intro n hn
    refine ⟨word_next_width n hn, ?_⟩
    intro i hi
    exact word_columns n hn i hi
  · exact control_earlier_prefix
  · exact control_incoming_ports
  · exact control_four_rows
  · exact control_coupled_rows
  · exact control_final_low
  · exact control_first_high
  · exact control_departure
  · exact control_seven_following
  · exact control_eighteen_next
  · exact control_selected_ports
  · exact control_clock_alignment
  · exact word_age_clock
  · exact word_first_palindrome
  · intro n hn
    exact word_clock_residues n hn

theorem raw_low_z_control :
    FixedRawFrame ∧ wordRow 2 7 ≤ 4 ∧ 10 ≤ wordRow 7 5 ∧
      row3 (wordRow 7) 37 5 ≤ 9 := by
  refine ⟨fixed_raw_frame, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · rw [d_row 5 (by decide)]
    decide +kernel


#print axioms control_four_rows
#print axioms control_final_low
#print axioms control_coupled_rows
#print axioms control_first_high
#print axioms control_earlier_prefix
#print axioms control_incoming_ports
#print axioms control_departure
#print axioms control_seven_following
#print axioms control_eighteen_next
#print axioms control_selected_ports
#print axioms control_clock_alignment
#print axioms FixedRawFrame
#print axioms fixed_raw_frame
#print axioms raw_low_z_control

end Direct196Nongrowth.KFourUnitFourK34RawFrame
