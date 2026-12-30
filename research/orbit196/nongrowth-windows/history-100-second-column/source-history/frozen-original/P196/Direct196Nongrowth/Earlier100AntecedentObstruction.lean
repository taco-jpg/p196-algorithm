import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-! Four-generation obstruction for an earlier100 antecedent branch.
Every inverse is the actual complete nextColumns transition. -/
namespace P196.Direct196Nongrowth.Earlier100AntecedentObstruction
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalPrefixObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000

private theorem growing_outer_cases (q : Nat → Nat) (N : Nat)
    (ha : Admissible N q) (hc : carry q N = 1) :
    (q 0 = 9 ∧ nextColumns q N 0 = 10) ∨
      (10 ≤ q 0 ∧ nextColumns q N 0 + 9 = q 0) := by
  have hb := carry_bounded q N ha.2.2.1 (N - 1) (Nat.sub_le N 1)
  have hx := ha.2.2.1 0 ha.1
  have hHigh := (folded_carry_transition q N 0 ha.1 ha.2.2.2.1).2
  simp only [Nat.sub_zero, hc] at hHigh
  have hLow : carry q 1 = q 0 / 10 := rfl
  have hEq := next_column_overflow_outer q N ha.1 hc
  omega

private theorem flat_outer (q : Nat → Nat) (N : Nat)
    (ha : Admissible N q) (hc : carry q N = 0) :
    carry q 1 = 0 ∧ nextColumns q N 0 = 2 * q 0 + carry q (N - 1) := by
  have hHigh := (folded_carry_transition q N 0 ha.1 ha.2.2.2.1).2
  simp only [Nat.sub_zero, hc] at hHigh
  have hSmall : q 0 < 10 := by omega
  have hLow : carry q 1 = 0 := by
    simp only [carry, Nat.add_zero, Nat.div_eq_of_lt hSmall]
  have hEq := next_column_no_overflow q N 0 ha.1 ha.2.2.2.1 hc
  refine ⟨hLow, ?_⟩
  simpa only [Nat.sub_zero, hLow, hc, show carry q 0 = 0 from rfl,
    Nat.zero_add, Nat.add_zero, Nat.mul_zero] using hEq

private theorem head_one_second_le_ten (q : Nat → Nat) (N : Nat)
    (ha : Admissible N q) (hN : 2 ≤ N)
    (h0 : nextColumns q N 0 = 1) : nextColumns q N 1 ≤ 10 := by
  have hb := carry_bounded q N ha.2.2.1 N (Nat.le_refl N)
  by_cases hc : carry q N = 0
  · have hBound := no_overflow_outer_ge_two q N ha hc
    omega
  · have hc1 : carry q N = 1 := by omega
    have hCases := growing_outer_cases q N ha hc1
    have hq0 : q 0 = 10 := by omega
    have hBack := carry_bounded q N ha.2.2.1 (N - 1) (Nat.sub_le N 1)
    have hDelay := folded_delay_update q N 0 ha.1 ha.2.2.2.1
    simp only [Nat.zero_add, Nat.sub_zero, hq0] at hDelay
    have hEmission := folded_emission_overflow q N 1 (by omega) hc1
    have hMod := Nat.mod_lt (q 1 + carry q 1) (by decide : 0 < 10)
    omega

private theorem flat_odd_second (q : Nat → Nat) (N : Nat)
    (ha : Admissible N q) (hN : 2 ≤ N) (hc : carry q N = 0)
    (hLow : carry q 1 = 0) (hBack : carry q (N - 1) = 1) :
    nextColumns q N 1 + 10 * (q 1 / 10 + 1) =
      2 * q 1 + carry q (N - 2) := by
  have hLow2 : carry q 2 = q 1 / 10 := by rw [carry, hLow, Nat.add_zero]
  have hEq := next_column_no_overflow q N 1 (by omega) ha.2.2.2.1 hc
  simpa only [hLow, hLow2, hBack, Nat.add_zero,
    show N - 1 - 1 = N - 2 by omega] using hEq

private theorem inverse_three_twelve_one (q : Nat → Nat) (N : Nat)
    (ha : Admissible N q)
    (hp : Prefix (nextColumns q N) (nextWidth q N) 3 12 1) :
    carry q N = 0 ∧ q 0 = 1 ∧ q 1 = 16 := by
  have hN := input_width_ge_four q N 3 12 1 ha hp (by decide) (by decide)
  obtain ⟨hWidth, h0, h1, h2⟩ := hp
  have hBit := carry_bounded q N ha.2.2.1 N (Nat.le_refl N)
  have hb1 := carry_bounded q N ha.2.2.1 (N - 1) (Nat.sub_le N 1)
  have hb2 := carry_bounded q N ha.2.2.1 (N - 2) (Nat.sub_le N 2)
  have hx := ha.2.2.1 1 (by omega)
  by_cases hc : carry q N = 0
  · obtain ⟨hLow, hOuter⟩ := flat_outer q N ha hc
    have hq0 : q 0 = 1 := by omega
    have hBack : carry q (N - 1) = 1 := by omega
    have hEq := flat_odd_second q N ha (by omega) hc hLow hBack
    exact ⟨hc, hq0, by omega⟩
  · have hc1 : carry q N = 1 := by omega
    have hCases := growing_outer_cases q N ha hc1
    have hq0 : q 0 = 12 := by omega
    have hLow1 : carry q 1 = 1 := by simp only [carry, hq0]
    have hDelay0 := folded_delay_update q N 0 ha.1 ha.2.2.2.1
    simp only [Nat.zero_add, Nat.sub_zero, hq0] at hDelay0
    have hEmission1 := folded_emission_overflow q N 1 (by omega) hc1
    have hBackEq := (folded_carry_transition q N 1 (by omega) ha.2.2.2.1).2
    have hIndex : N - 1 - 1 = N - 2 := by omega
    rw [hIndex] at hBackEq
    have hDelayValue : extended q N (N - 1) = 2 + carry q (N - 1) := by omega
    rw [h1, hLow1, hDelayValue] at hEmission1
    have hq1 : q 1 = 18 := by omega
    have hDelay1 := folded_delay_update q N 1 (by omega) ha.2.2.2.1
    rw [hIndex] at hDelay1
    change extended q N (N - 2) = (q 1 + carry q (N - 2)) % 10 at hDelay1
    have hEmission2 := folded_emission_overflow q N 2 (by omega) hc1
    rw [hq1] at hDelay1
    omega

private theorem inverse_seven_four_four (q : Nat → Nat) (N : Nat)
    (ha : Admissible N q)
    (hp : Prefix (nextColumns q N) (nextWidth q N) 7 4 4) :
    carry q N = 0 ∧ Prefix q N 3 12 1 := by
  have hN2 : 2 ≤ N := by
    have hW := hp.1
    unfold nextWidth at hW
    split at hW <;> omega
  have hBit := carry_bounded q N ha.2.2.1 N (Nat.le_refl N)
  have hb1 := carry_bounded q N ha.2.2.1 (N - 1) (Nat.sub_le N 1)
  have h0 := hp.2.1
  have h1 := hp.2.2.1
  have h2 := hp.2.2.2
  have hc : carry q N = 0 := by
    by_cases hc0 : carry q N = 0
    · exact hc0
    · have hc1 : carry q N = 1 := by omega
      have hCases := growing_outer_cases q N ha hc1
      have hq0 : q 0 = 16 := by omega
      have hDelay := folded_delay_update q N 0 ha.1 ha.2.2.2.1
      simp only [Nat.zero_add, Nat.sub_zero, hq0] at hDelay
      have hEmission := folded_emission_overflow q N 1 (by omega) hc1
      omega
  have hN : 3 ≤ N := by simpa only [nextWidth, hc, if_true] using hp.1
  obtain ⟨hLow1, hOuter⟩ := flat_outer q N ha hc
  have hq0 : q 0 = 3 := by omega
  have hBack1 : carry q (N - 1) = 1 := by omega
  have hb2 := carry_bounded q N ha.2.2.1 (N - 2) (Nat.sub_le N 2)
  have hb3 := carry_bounded q N ha.2.2.1 (N - 3) (Nat.sub_le N 3)
  have hx := ha.2.2.1 1 (by omega)
  have hEq1 := flat_odd_second q N ha (by omega) hc hLow1 hBack1
  have hRef1 := (folded_carry_transition q N 1 (by omega) ha.2.2.2.1).2
  rw [show N - 1 - 1 = N - 2 by omega, hBack1] at hRef1
  have hq1 : q 1 = 12 := by omega
  have hBack2 : carry q (N - 2) = 0 := by omega
  have hLow2 : carry q 2 = 1 := by simp only [carry, hq0, hq1]
  have hLow3 : carry q 3 = (q 2 + 1) / 10 := by rw [carry, hLow2]
  have hBackEq := (folded_carry_transition q N 2 (by omega) ha.2.2.2.1).2
  have hIndex : N - 1 - 2 = N - 3 := by omega
  rw [hIndex, hBack2] at hBackEq
  have hEq2 := next_column_no_overflow q N 2 (by omega) ha.2.2.2.1 hc
  rw [h2, hLow3, hBack2, hLow2, hIndex] at hEq2
  exact ⟨hc, hN, hq0, hq1, by omega⟩

private theorem inverse_fourteen_eight_nine (q : Nat → Nat) (N : Nat)
    (ha : Admissible N q)
    (hp : Prefix (nextColumns q N) (nextWidth q N) 14 8 9) :
    carry q N = 0 ∧ Prefix q N 7 4 4 := by
  have hN := input_width_ge_four q N 14 8 9 ha hp (by decide) (by decide)
  have hBit := carry_bounded q N ha.2.2.1 N (Nat.le_refl N)
  have hBound := ha.2.2.1 0 ha.1
  have hc : carry q N = 0 := by
    by_cases hc0 : carry q N = 0
    · exact hc0
    · have hc1 : carry q N = 1 := by omega
      have hCases := growing_outer_cases q N ha hc1
      have h0 := hp.2.1
      omega
  have h0 := even_no_overflow_inverse q N 0 7 ha ha.1 hc rfl
    (by simpa only [Nat.sub_zero] using hc) hp.2.1
  have h1 := even_no_overflow_inverse q N 1 4 ha (by omega) hc h0.2.1
    (by simpa only [Nat.sub_zero] using h0.2.2) hp.2.2.1
  have hBack2 : carry q (N - 2) = 0 := by
    simpa only [Nat.sub_sub] using h1.2.2
  have hb3 := carry_bounded q N ha.2.2.1 (N - 3) (Nat.sub_le N 3)
  have hBackEq := (folded_carry_transition q N 2 (by omega) ha.2.2.2.1).2
  have hIndex : N - 1 - 2 = N - 3 := by omega
  rw [hIndex, hBack2] at hBackEq
  have hLow3 : carry q 3 = q 2 / 10 := by rw [carry, h1.2.1, Nat.add_zero]
  have hEq2 := next_column_no_overflow q N 2 (by omega) ha.2.2.2.1 hc
  rw [hp.2.2.2, hLow3, hBack2, h1.2.1, hIndex] at hEq2
  exact ⟨hc, by omega, h0.1, h1.1, by omega⟩

/-- No admissible full row has a fourth successor beginning[14,8,9]. -/
theorem no_four_step_prefix_fourteen_eight_nine
    (q : Nat → Nat) (N : Nat) (ha : Admissible N q) :
    ¬ Prefix (iterPairs q N 4).2 (iterPairs q N 4).1 14 8 9 := by
  intro hp
  let q1 := nextColumns q N
  let N1 := nextWidth q N
  let q2 := nextColumns q1 N1
  let N2 := nextWidth q1 N1
  let q3 := nextColumns q2 N2
  let N3 := nextWidth q2 N2
  have ha1 : Admissible N1 q1 := NormalizationBridge.admissible_next q N ha
  have ha2 : Admissible N2 q2 := NormalizationBridge.admissible_next q1 N1 ha1
  have ha3 : Admissible N3 q3 := NormalizationBridge.admissible_next q2 N2 ha2
  change Prefix (nextColumns q3 N3) (nextWidth q3 N3) 14 8 9 at hp
  have hp3 := (inverse_fourteen_eight_nine q3 N3 ha3 hp).2
  have hp2 := (inverse_seven_four_four q2 N2 ha2 hp3).2
  have hN1 := input_width_ge_four q1 N1 3 12 1 ha1 hp2 (by decide) (by decide)
  have hInverse := inverse_three_twelve_one q1 N1 ha1 hp2
  have hN : 2 ≤ N := by
    change 4 ≤ nextWidth q N at hN1
    unfold nextWidth at hN1
    split at hN1 <;> omega
  have hBound := head_one_second_le_ten q N ha hN hInverse.2.1
  have hSecond := hInverse.2.2
  change nextColumns q N 1 = 16 at hSecond
  omega

#print axioms no_four_step_prefix_fourteen_eight_nine
end P196.Direct196Nongrowth.Earlier100AntecedentObstruction
