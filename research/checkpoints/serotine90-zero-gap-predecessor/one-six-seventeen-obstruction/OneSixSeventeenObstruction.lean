import P196.Foundations.LychrelDigitSums
import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-! SOURCE_ONLY_UNCOMPILED.
This additive source reuses the existing one-six, outer-two, even-inverse,
prefix transport, and canonical-column APIs. It contains no PrefixInverse,
rank tree, finite row enumeration, or occurrence assumption. -/

namespace P196.Direct196Nongrowth.OneSixSeventeenObstruction

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open DecimalZeroGap DecimalPrefixObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem reflected_index (L i : Nat) :
    L - 1 - i = L - (i + 1) := by
  omega

private theorem back_step (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) :
    backCarry q L i = (q i + backCarry q L (i + 1)) / 10 := by
  simpa only [backCarry, reflected_index] using
    (folded_carry_transition q L i hi ha.2.2.2.1).2

private theorem nongrowing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hc : carry q L = 0) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L i) =
      2 * q i + carry q i + backCarry q L (i + 1) := by
  simpa only [backCarry, reflected_index] using
    next_column_no_overflow q L i hi ha.2.2.2.1 hc

private theorem nonzero_bit (b : Nat) (hb : b ≤ 1) (hn : b ≠ 0) :
    b = 1 := by
  omega

private theorem delayed_digit_le_six (a b : Nat)
    (hb : b ≤ 1) (ha : a = 5 ∨ a = 14) : (a + b) % 10 ≤ 6 := by
  rcases ha with ha | ha <;> subst a <;> omega

private theorem thirteen_column (a c b : Nat)
    (hb : b ≤ 1) (hBack : 0 = (a + b) / 10)
    (hEq : 13 + 10 * c = 2 * a + b) :
    a = 6 ∧ c = 0 ∧ b = 1 := by
  omega

private theorem fifteen_column (a c b : Nat)
    (ha : a ≤ 18) (hb : b ≤ 1) (hLow : c = a / 10)
    (hEq : 15 + 10 * (c + 1) = 2 * a + b) :
    a = 17 ∧ c = 1 ∧ b = 1 := by
  omega

private theorem overflow_one_six_third_upper
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 3 ≤ L)
    (hc : carry q L = 1)
    (h0 : nextColumns q L 0 = 1) (h1 : nextColumns q L 1 = 6) :
    nextColumns q L 2 ≤ 15 := by
  have hOne : 1 < L := Nat.lt_of_lt_of_le (by decide : 1 < 3) hL
  have hTwo : 2 < L := Nat.lt_of_lt_of_le (by decide : 2 < 3) hL
  have hCases := (overflow_one_six_forces_large_delay q L ha hL hc h0 h1).2.1
  have hBack := carry_bounded q L ha.2.2.1 (L - 2) (Nat.sub_le L 2)
  have hDelay : extended q L (L - 2) =
      (q 1 + carry q (L - 2)) % 10 := by
    simpa only [Nat.sub_sub] using
      folded_delay_update q L 1 hOne ha.2.2.2.1
  have hDelayBound : extended q L (L - 2) ≤ 6 := by
    rw [hDelay]
    exact delayed_digit_le_six (q 1) (carry q (L - 2)) hBack hCases
  have hEmission : nextColumns q L 2 =
      output q 2 + extended q L (L - 2) := by
    simpa only [output] using folded_emission_overflow q L 2 hTwo hc
  calc
    nextColumns q L 2 = output q 2 + extended q L (L - 2) := hEmission
    _ ≤ 9 + 6 := Nat.add_le_add (output_bounded q 2) hDelayBound
    _ = 15 := rfl

theorem no_output_prefix_one_six_seventeen
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) :
    ¬ Prefix (nextColumns q L) (nextWidth q L) 1 6 17 := by
  intro hp
  have hL := input_width_ge_four q L 1 6 17 ha hp (by decide) (by decide)
  have hBound := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  by_cases hZero : carry q L = 0
  · have hOuter := no_overflow_outer_ge_two q L ha hZero
    rw [hp.2.1] at hOuter
    exact (by decide : ¬ (2 ≤ (1 : Nat))) hOuter
  · have hGrow := nonzero_bit (carry q L) hBound hZero
    have hUpper := overflow_one_six_third_upper q L ha
      (Nat.le_trans (by decide : 3 ≤ 4) hL) hGrow hp.2.1 hp.2.2.1
    rw [hp.2.2.2] at hUpper
    exact (by decide : ¬ (17 ≤ (15 : Nat))) hUpper

theorem prefix_two_thirteen_fifteen_inverse
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (hp : Prefix (nextColumns q L) (nextWidth q L) 2 13 15) :
    carry q L = 0 ∧ Prefix q L 1 6 17 := by
  have hL := input_width_ge_four q L 2 13 15 ha hp (by decide) (by decide)
  have hOne : 1 < L := Nat.lt_of_lt_of_le (by decide : 1 < 4) hL
  have hTwo : 2 < L := Nat.lt_of_lt_of_le (by decide : 2 < 4) hL
  have hBound := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  have hZero : carry q L = 0 := by
    by_cases hz : carry q L = 0
    · exact hz
    · have hGrow := nonzero_bit (carry q L) hBound hz
      have hUpper := overflow_outer_two_second_le_eleven q L ha
        (Nat.le_trans (by decide : 2 ≤ 4) hL) hGrow hp.2.1
      rw [hp.2.2.1] at hUpper
      exact False.elim ((by decide : ¬ (13 ≤ (11 : Nat))) hUpper)
  have hFirst := even_no_overflow_inverse q L 0 1 ha ha.1 hZero rfl
    (by simpa only [Nat.sub_zero] using hZero) hp.2.1
  have hLow1 : carry q 1 = 0 := hFirst.2.1
  have hBack1 : backCarry q L 1 = 0 := by
    simpa only [backCarry, Nat.sub_zero] using hFirst.2.2
  have hBackStep1 : 0 = (q 1 + backCarry q L 2) / 10 := by
    simpa only [hBack1] using back_step q L 1 ha hOne
  have hEq1 : 13 + 10 * carry q 2 =
      2 * q 1 + backCarry q L 2 := by
    simpa only [hp.2.2.1, hLow1, hBack1, Nat.add_zero] using
      nongrowing_balance q L 1 ha hOne hZero
  have hMiddle := thirteen_column (q 1) (carry q 2) (backCarry q L 2)
    (backCarry_bounded q L 2 ha.2.2.1) hBackStep1 hEq1
  have hLow2 : carry q 2 = 0 := hMiddle.2.1
  have hBack2 : backCarry q L 2 = 1 := hMiddle.2.2
  have hLowStep2 : carry q 3 = q 2 / 10 := by
    simpa only [hLow2, Nat.add_zero] using
      (folded_carry_transition q L 2 hTwo ha.2.2.2.1).1
  have hEq2 : 15 + 10 * (carry q 3 + 1) =
      2 * q 2 + backCarry q L 3 := by
    simpa only [hp.2.2.2, hLow2, hBack2, Nat.add_zero] using
      nongrowing_balance q L 2 ha hTwo hZero
  have hThird := fifteen_column (q 2) (carry q 3) (backCarry q L 3)
    (ha.2.2.1 2 hTwo) (backCarry_bounded q L 3 ha.2.2.1) hLowStep2 hEq2
  exact ⟨hZero, Nat.le_trans (by decide : 3 ≤ 4) hL,
    hFirst.1, hMiddle.1, hThird.1⟩

private theorem actual_clocks (t : Nat) (ht : 2 ≤ t) :
    t - 1 + 1 = t ∧ t - 2 + 1 = t - 1 := by
  omega

private theorem canonical_next_map
    (n s : Nat) (b d : Nat → Nat) (K L : Nat)
    (hb : Canonical (orbit n s) b K)
    (hd : Canonical (orbit n (s + 1)) d L) :
    nextWidth (columnSum b K) K = L ∧
      ∀ i, i < L → nextColumns (columnSum b K) K i = columnSum d L i := by
  let q : Nat → Nat := columnSum b K
  obtain ⟨f,hf,hrep⟩ := representation_next (orbit n s) b q K hb
    (fun _ _ => rfl)
  have hdStep : Canonical (step (orbit n s)) d L := hd
  obtain ⟨hw,hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step (orbit n s)) f d (nextWidth q K) L hf hdStep
  refine ⟨hw,?_⟩
  intro i hi
  exact (hrep i (by rw [hw]; exact hi)).symm.trans
    (hcols i (by rw [hw]; exact hi))

theorem numeric_no_prefix_two_thirteen_fifteen
    (n t : Nat) (hn : 0 < n) (ht : 2 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hp : Prefix (columnSum d L) L 2 13 15) : False := by
  obtain ⟨hBStep,hCStep⟩ := actual_clocks t ht
  obtain ⟨b,K,hb⟩ := canonical_exists (orbit n (t - 1))
    (orbit_positive n hn (t - 1))
  have hdNext : Canonical (orbit n ((t - 1) + 1)) d L := by
    rw [hBStep]
    exact hd
  obtain ⟨hWidthB,hMapB⟩ := canonical_next_map n (t - 1) b d K L hb hdNext
  have hbA : Admissible K (columnSum b K) :=
    NormalizationBridge.canonical_admissible (orbit n (t - 1)) b K hb
  have hBoundedB : ∀ i, i < nextWidth (columnSum b K) K →
      nextColumns (columnSum b K) K i = columnSum d L i := by
    intro i hi
    exact hMapB i (by simpa only [hWidthB] using hi)
  have hOutputB := (prefix_transport (nextColumns (columnSum b K) K)
    (columnSum d L) (nextWidth (columnSum b K) K) L 2 13 15
    hWidthB hBoundedB).mpr hp
  have hParent := (prefix_two_thirteen_fifteen_inverse
    (columnSum b K) K hbA hOutputB).2
  obtain ⟨c,M,hc⟩ := canonical_exists (orbit n (t - 2))
    (orbit_positive n hn (t - 2))
  have hbNext : Canonical (orbit n ((t - 2) + 1)) b K := by
    rw [hCStep]
    exact hb
  obtain ⟨hWidthC,hMapC⟩ := canonical_next_map n (t - 2) c b M K hc hbNext
  have hcA : Admissible M (columnSum c M) :=
    NormalizationBridge.canonical_admissible (orbit n (t - 2)) c M hc
  have hBoundedC : ∀ i, i < nextWidth (columnSum c M) M →
      nextColumns (columnSum c M) M i = columnSum b K i := by
    intro i hi
    exact hMapC i (by simpa only [hWidthC] using hi)
  have hOutputC := (prefix_transport (nextColumns (columnSum c M) M)
    (columnSum b K) (nextWidth (columnSum c M) M) K 1 6 17
    hWidthC hBoundedC).mpr hParent
  exact no_output_prefix_one_six_seventeen (columnSum c M) M hcA hOutputC

#print axioms no_output_prefix_one_six_seventeen
#print axioms prefix_two_thirteen_fifteen_inverse
#print axioms numeric_no_prefix_two_thirteen_fifteen

end P196.Direct196Nongrowth.OneSixSeventeenObstruction
