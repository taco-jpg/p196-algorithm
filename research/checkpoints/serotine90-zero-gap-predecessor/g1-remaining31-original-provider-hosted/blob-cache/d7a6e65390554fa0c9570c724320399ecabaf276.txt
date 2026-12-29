import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-!
SOURCE_ONLY_UNCOMPILED.
Exact physical inverse of the folded prefix[10,14,9].
The output head10 alone can have a growing predecessor with outer9.
The second output14 is essential: that growing case emits a second
coefficient at most9. The remaining nongrowing equations force[5,7,4].
No positive-age, canonical196, fixed-center or tail-shape premise is used.
-/
namespace P196.Direct196Nongrowth.Earlier000TenFourteenNineIncoming

open DecimalDigits FoldedDecimal NormalizationBridge
open OverflowCarryNormalization

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000

private theorem one_lt (L : Nat) (hL : 3 ≤ L) : 1 < L := by omega
private theorem two_lt (L : Nat) (hL : 3 ≤ L) : 2 < L := by omega
private theorem one_sub (L : Nat) : L - 1 - 1 = L - 2 := by omega
private theorem two_sub (L : Nat) : L - 1 - 2 = L - 3 := by omega
private theorem low_zero (q : Nat → Nat) : carry q 0 = 0 := rfl
private theorem binary_nonzero (c : Nat) (hc : c ≤ 1) (hn : c ≠ 0) :
    c = 1 := by omega
private theorem growing_ten_outer (a c : Nat) (ha : a ≤ 18)
    (hc : c = a / 10) (h : 10 + 10 * c = a + 1) :
    a = 9 ∧ c = 0 := by
  constructor <;> omega
private theorem growing_ten_back (b : Nat) (hb : b ≤ 1)
    (h : 1 = (9 + b) / 10) : b = 1 := by omega
private theorem ordinary_digit_not_fourteen (a : Nat)
    (h : 14 = a % 10) : False := by omega
private theorem flat_even (a b c k : Nat) (hb : b ≤ 1)
    (hIn : 0 = (a + b) / 10) (hLow : c = a / 10)
    (hEmission : 2 * k + 10 * c = 2 * a + b) :
    a = k ∧ b = 0 ∧ c = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> omega
private theorem flat_odd (a b c k : Nat) (hb : b ≤ 1)
    (hIn : 0 = (a + b) / 10) (hLow : c = a / 10)
    (hEmission : 2 * k + 1 + 10 * c = 2 * a + b) :
    a = k ∧ b = 1 ∧ c = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> omega

private theorem growing_ten_fourteen_impossible
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 3 ≤ L)
    (hc : carry q L = 1)
    (h0 : nextColumns q L 0 = 10)
    (h1 : nextColumns q L 1 = 14) : False := by
  have hOuter := next_column_overflow_outer q L ha.1 hc
  rw [h0] at hOuter
  have hLow1 : carry q 1 = q 0 / 10 := rfl
  obtain ⟨hQ0, hC1⟩ := growing_ten_outer (q 0) (carry q 1)
    (ha.2.2.1 0 ha.1) hLow1 hOuter
  have hB1Bound := carry_bounded q L ha.2.2.1 (L - 1) (Nat.sub_le L 1)
  have hFold0 := (folded_carry_transition q L 0 ha.1 ha.2.2.2.1).2
  have hBackEquation : 1 = (9 + carry q (L - 1)) / 10 := by
    simpa only [Nat.sub_zero, hc, hQ0] using hFold0
  have hB1 : carry q (L - 1) = 1 :=
    growing_ten_back (carry q (L - 1)) hB1Bound hBackEquation
  have hDelay0 := folded_delay_update q L 0 ha.1 ha.2.2.2.1
  have hDelayed : extended q L (L - 1) = 0 := by
    simpa only [Nat.zero_add, Nat.sub_zero, hQ0, hB1] using hDelay0
  have hEmission := folded_emission_overflow q L 1 (one_lt L hL) hc
  have hDigit : 14 = q 1 % 10 := by
    simpa only [h1, hC1, hDelayed, Nat.add_zero] using hEmission
  exact ordinary_digit_not_fourteen (q 1) hDigit

theorem ten_fourteen_nine_predecessor
    (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L)
    (h0 : nextColumns q L 0 = 10)
    (h1 : nextColumns q L 1 = 14)
    (h2 : nextColumns q L 2 = 9) :
    carry q L = 0 ∧ nextWidth q L = L ∧
    q 0 = 5 ∧ q 1 = 7 ∧ q 2 = 4 ∧
    carry q 1 = 0 ∧ carry q 2 = 0 ∧ carry q 3 = 0 ∧
    carry q (L - 1) = 0 ∧ carry q (L - 2) = 0 ∧
    carry q (L - 3) = 1 := by
  have hCarryBound := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  have hc : carry q L = 0 := by
    by_cases hz : carry q L = 0
    · exact hz
    · exact False.elim (growing_ten_fourteen_impossible q L ha hL
        (binary_nonzero (carry q L) hCarryBound hz) h0 h1)
  have hB1Bound := carry_bounded q L ha.2.2.1 (L - 1) (Nat.sub_le L 1)
  have hB2Bound := carry_bounded q L ha.2.2.1 (L - 2) (Nat.sub_le L 2)
  have hB3Bound := carry_bounded q L ha.2.2.1 (L - 3) (Nat.sub_le L 3)
  have hLow1 : carry q 1 = q 0 / 10 := rfl
  have hFold0 := (folded_carry_transition q L 0 ha.1 ha.2.2.2.1).2
  have hIn0 : 0 = (q 0 + carry q (L - 1)) / 10 := by
    simpa only [Nat.sub_zero, hc] using hFold0
  have hEmission0 := next_column_no_overflow q L 0 ha.1 ha.2.2.2.1 hc
  have hBalance0 : 10 + 10 * carry q 1 = 2 * q 0 + carry q (L - 1) := by
    simpa only [h0, Nat.sub_zero, Nat.zero_add, low_zero, hc, Nat.add_zero]
      using hEmission0
  obtain ⟨hQ0, hB1, hC1⟩ :=
    flat_even (q 0) (carry q (L - 1)) (carry q 1) 5
      hB1Bound hIn0 hLow1 hBalance0
  have hLow2 : carry q 2 = q 1 / 10 := by
    rw [carry, hC1, Nat.add_zero]
  have hFold1 := (folded_carry_transition q L 1 (one_lt L hL) ha.2.2.2.1).2
  have hIn1 : 0 = (q 1 + carry q (L - 2)) / 10 := by
    simpa only [one_sub L, hB1] using hFold1
  have hEmission1 := next_column_no_overflow q L 1 (one_lt L hL) ha.2.2.2.1 hc
  have hBalance1 : 14 + 10 * carry q 2 = 2 * q 1 + carry q (L - 2) := by
    simpa only [h1, one_sub L, hC1, hB1, Nat.add_zero] using hEmission1
  obtain ⟨hQ1, hB2, hC2⟩ :=
    flat_even (q 1) (carry q (L - 2)) (carry q 2) 7
      hB2Bound hIn1 hLow2 hBalance1
  have hLow3 : carry q 3 = q 2 / 10 := by
    rw [carry, hC2, Nat.add_zero]
  have hFold2 := (folded_carry_transition q L 2 (two_lt L hL) ha.2.2.2.1).2
  have hIn2 : 0 = (q 2 + carry q (L - 3)) / 10 := by
    simpa only [two_sub L, hB2] using hFold2
  have hEmission2 := next_column_no_overflow q L 2 (two_lt L hL) ha.2.2.2.1 hc
  have hBalance2 : 9 + 10 * carry q 3 = 2 * q 2 + carry q (L - 3) := by
    simpa only [h2, two_sub L, hC2, hB2, Nat.add_zero] using hEmission2
  obtain ⟨hQ2, hB3, hC3⟩ :=
    flat_odd (q 2) (carry q (L - 3)) (carry q 3) 4
      hB3Bound hIn2 hLow3 hBalance2
  have hWidth : nextWidth q L = L := by
    simp only [nextWidth, hc, if_true]
  exact ⟨hc, hWidth, hQ0, hQ1, hQ2, hC1, hC2, hC3, hB1, hB2, hB3⟩

#print axioms ten_fourteen_nine_predecessor

end P196.Direct196Nongrowth.Earlier000TenFourteenNineIncoming
