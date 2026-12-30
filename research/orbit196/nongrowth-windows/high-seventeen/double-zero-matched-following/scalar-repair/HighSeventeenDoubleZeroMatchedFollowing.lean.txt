import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED. The SAME adjacent columns join the older M=6/15 phase with current F=0 and following F=9or18. The result forces following F=9 and two exact correlated branches; all original maps, widths, carries and both older phases are explicit. Local data only guided the statement; the Lean proof uses symbolic carry equations and omega.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.HighSeventeenDoubleZeroMatchedFollowing

/-!
SOURCE_ONLY_REPAIR408_UNCOMPILED. The two public theorem statements and imported audit
are unchanged. Each omega proof is confined to scalar Nat variables: one column's
binary ports, a predecessor-pair identity, or index arithmetic. Finite transition
lemmas compose the adjacent columns explicitly; no carry function is unfolded by
an arithmetic solver in either public proof. This is a source-level repair, not a
claim of measured execution improvement or native acceptance.
-/

-- Each arithmetic solver below sees scalar naturals only.
private def ScalarColumn (x l u r s : Nat) : Prop :=
  x ≤ 18 ∧ l ≤ 1 ∧ u ≤ 1 ∧ r ≤ 1 ∧ s ≤ 1 ∧
  10 * u ≤ x + l ∧ x + l ≤ 10 * u + 9 ∧
  10 * r ≤ x + s ∧ x + s ≤ 10 * r + 9

private def ScalarStep (x l u r s y : Nat) : Prop :=
  ScalarColumn x l u r s ∧ y + 10 * (u + r) = 2 * x + l + s

private theorem scalar_column_of_equations (x l u r s o p : Nat)
    (hx : x ≤ 18) (hl : l ≤ 1) (hu : u ≤ 1)
    (hr : r ≤ 1) (hs : s ≤ 1) (ho : o ≤ 9) (hp : p ≤ 9)
    (hLow : o + 10 * u = x + l) (hBack : p + 10 * r = x + s) :
    ScalarColumn x l u r s := by
  refine ⟨hx, hl, hu, hr, hs, ?_, ?_, ?_, ?_⟩ <;> omega

private theorem scalar_paired_column_sum
    (a p lp l rp r : Nat) (ha0 : 0 < a) (ha8 : a ≤ 8)
    (h : ScalarColumn p lp l rp r) (hPair : p = a ∨ p = a + 9) :
    p + l = a + 10 * rp := by
  rcases h with ⟨hp, hlp, hl, hrp, hr, hL0, hL1, hR0, hR1⟩
  rcases hPair with hPair | hPair <;> omega

private theorem scalar_cancel_growing
    (a p x l u rp r k : Nat)
    (hPair : p + l = a + 10 * rp)
    (he : k + 10 * (u + rp) = x + p + l + r) :
    k + 10 * u = x + a + r := by
  omega

private theorem scalar_growth_bounds
    (a k x l u r s : Nat) (h : ScalarColumn x l u r s)
    (he : k + 10 * u = x + a + r) :
    a ≤ k + 1 ∧ k ≤ a + 10 := by
  rcases h with ⟨hx, hl, hu, hr, hs, hL0, hL1, hR0, hR1⟩
  have huc : u = 0 ∨ u = 1 := by omega
  have hrc : r = 0 ∨ r = 1 := by omega
  rcases huc with hu0 | hu1 <;> rcases hrc with hr0 | hr1 <;> omega

private theorem scalar_growth_values
    (a d x l u r s : Nat) (hd0 : 0 < d) (hd8 : d ≤ 8)
    (h : ScalarColumn x l u r s)
    (he : a + d + 10 * u = x + a + r) :
    x = d ∨ x = d + 9 := by
  rcases h with ⟨hx, hl, hu, hr, hs, hL0, hL1, hR0, hR1⟩
  have huc : u = 0 ∨ u = 1 := by omega
  have hrc : r = 0 ∨ r = 1 := by omega
  rcases huc with hu0 | hu1 <;> rcases hrc with hr0 | hr1 <;> omega

private theorem paired_growing_values
    {p x lp l u rp r s k a d : Nat}
    (hp : ScalarColumn p lp l rp r) (hx : ScalarColumn x l u r s)
    (hPair : p = a ∨ p = a + 9) (ha0 : 0 < a) (ha8 : a ≤ 8)
    (he : k + 10 * (u + rp) = x + p + l + r)
    (hOut : k = a + d) (hd0 : 0 < d) (hd8 : d ≤ 8) :
    x = d ∨ x = d + 9 := by
  have hSum := scalar_paired_column_sum a p lp l rp r ha0 ha8 hp hPair
  have hReduced := scalar_cancel_growing a p x l u rp r k hSum he
  rw [hOut] at hReduced
  exact scalar_growth_values a d x l u r s hd0 hd8 hx hReduced

private theorem paired_growing_bounds
    {p x lp l u rp r s k a : Nat}
    (hp : ScalarColumn p lp l rp r) (hx : ScalarColumn x l u r s)
    (hPair : p = a ∨ p = a + 9) (ha0 : 0 < a) (ha8 : a ≤ 8)
    (he : k + 10 * (u + rp) = x + p + l + r) :
    a ≤ k + 1 ∧ k ≤ a + 10 := by
  have hSum := scalar_paired_column_sum a p lp l rp r ha0 ha8 hp hPair
  have hReduced := scalar_cancel_growing a p x l u rp r k hSum he
  exact scalar_growth_bounds a k x l u r s hx hReduced

private theorem scalar_low_small (x l u r s : Nat)
    (h : ScalarColumn x l u r s) (hx : x ≤ 8) : u = 0 := by
  rcases h with ⟨h18, hl, hu, hr, hs, hL0, hL1, hR0, hR1⟩
  omega

private theorem scalar_low_large (x l u r s : Nat)
    (h : ScalarColumn x l u r s) (hx : 10 ≤ x) : u = 1 := by
  rcases h with ⟨h18, hl, hu, hr, hs, hL0, hL1, hR0, hR1⟩
  omega

private theorem scalar_two_indices (N i : Nat)
    (hi : 0 < i) (hRoom : i + 1 < N) :
    i - 1 < N ∧ i < N ∧ i < N + 1 ∧ i + 1 < N + 1 ∧
    i - 1 + 1 = i ∧ (i + 1) - 1 = i ∧ 0 < i + 1 := by
  omega

private theorem scalar_three_indices (N i : Nat)
    (hi : 0 < i) (hRoom : i + 2 < N) :
    i + 1 < N ∧ i + 2 < N + 1 ∧
    (i + 2) - 1 = i + 1 ∧ 0 < i + 2 := by
  omega

private theorem scalar_growing_index (L i : Nat)
    (hi0 : 0 < i) (hi : i < L) :
    L - i + 1 = L - (i - 1) := by
  omega

private theorem scalar_nongrowing_index (L i : Nat) :
    L - 1 - i = L - (i + 1) := by
  omega

private theorem back_bit (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) : backCarry q L i ≤ 1 :=
  carry_bounded q L ha.2.2.1 (L - i) (Nat.sub_le _ _)

private theorem growing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi0 : 0 < i) (hi : i < L)
    (hGrow : carry q L = 1) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q L i := by
  have he := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hGrow
  have hind := scalar_growing_index L i hi0 hi
  rw [hind] at he
  exact he

private theorem nongrowing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hGrow : carry q L = 0) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L i) =
      2 * q i + carry q i + backCarry q L (i + 1) := by
  have he := next_column_no_overflow q L i hi ha.2.2.2.1 hGrow
  have hind := scalar_nongrowing_index L i
  rw [hind] at he
  exact he

private theorem column_constraints (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i<L) :
    q i≤18 ∧ carry q i≤1 ∧ carry q (i+1)≤1 ∧
    backCarry q L i≤1 ∧ backCarry q L (i+1)≤1 ∧
    10*carry q (i+1)≤q i+carry q i ∧
    q i+carry q i≤10*carry q (i+1)+9 ∧
    10*backCarry q L i≤q i+backCarry q L (i+1) ∧
    q i+backCarry q L (i+1)≤10*backCarry q L i+9 := by

  exact scalar_column_of_equations
    (q i) (carry q i) (carry q (i+1))
    (backCarry q L i) (backCarry q L (i+1))
    (output q i) (backOutput q L i)
    (ha.2.2.1 i hi)
    (carry_bounded q L ha.2.2.1 i (Nat.le_of_lt hi))
    (carry_bounded q L ha.2.2.1 (i+1) (Nat.succ_le_of_lt hi))
    (back_bit q L i ha) (back_bit q L (i+1) ha)
    (output_bounded q i) (output_bounded q (L-1-i))
    (column_equation q i) (back_column_equation q L i ha.2.2.2.1 hi)

private theorem scalar_step_at (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hGrow : carry q L = 0) :
    ScalarStep (q i) (carry q i) (carry q (i+1))
      (backCarry q L i) (backCarry q L (i+1)) (nextColumns q L i) := by
  exact ⟨column_constraints q L i ha hi, nongrowing_balance q L i ha hi hGrow⟩

private theorem step_inverse_1_1_0 (x u s : Nat)
    (h : ScalarStep x 1 u 1 s 0) :
    (x = 9 ∧ u = 1 ∧ s = 1) := by
  rcases h with ⟨⟨hx, hl, hu, hr, hs, hL0, hL1, hR0, hR1⟩, he⟩
  have huc : u = 0 ∨ u = 1 := by omega
  have hsc : s = 0 ∨ s = 1 := by omega
  rcases huc with hu0 | hu1 <;> rcases hsc with hs0 | hs1 <;> omega

private theorem step_inverse_0_1_9 (x u s : Nat)
    (h : ScalarStep x 0 u 1 s 9) :
    (x = 9 ∧ u = 0 ∧ s = 1) ∨ (x = 14 ∧ u = 1 ∧ s = 1) := by
  rcases h with ⟨⟨hx, hl, hu, hr, hs, hL0, hL1, hR0, hR1⟩, he⟩
  have huc : u = 0 ∨ u = 1 := by omega
  have hsc : s = 0 ∨ s = 1 := by omega
  rcases huc with hu0 | hu1 <;> rcases hsc with hs0 | hs1 <;> omega

private theorem step_inverse_1_0_9 (x u s : Nat)
    (h : ScalarStep x 1 u 0 s 9) :
    (x = 4 ∧ u = 0 ∧ s = 0) ∨ (x = 9 ∧ u = 1 ∧ s = 0) := by
  rcases h with ⟨⟨hx, hl, hu, hr, hs, hL0, hL1, hR0, hR1⟩, he⟩
  have huc : u = 0 ∨ u = 1 := by omega
  have hsc : s = 0 ∨ s = 1 := by omega
  rcases huc with hu0 | hu1 <;> rcases hsc with hs0 | hs1 <;> omega

private theorem step_inverse_0_1_4 (x u s : Nat)
    (h : ScalarStep x 0 u 1 s 4) :
    (x = 12 ∧ u = 1 ∧ s = 0) := by
  rcases h with ⟨⟨hx, hl, hu, hr, hs, hL0, hL1, hR0, hR1⟩, he⟩
  have huc : u = 0 ∨ u = 1 := by omega
  have hsc : s = 0 ∨ s = 1 := by omega
  rcases huc with hu0 | hu1 <;> rcases hsc with hs0 | hs1 <;> omega

private theorem step_inverse_1_0_14 (x u s : Nat)
    (h : ScalarStep x 1 u 0 s 14) :
    (x = 6 ∧ u = 0 ∧ s = 1) := by
  rcases h with ⟨⟨hx, hl, hu, hr, hs, hL0, hL1, hR0, hR1⟩, he⟩
  have huc : u = 0 ∨ u = 1 := by omega
  have hsc : s = 0 ∨ s = 1 := by omega
  rcases huc with hu0 | hu1 <;> rcases hsc with hs0 | hs1 <;> omega

private theorem step_inverse_0_1_6 (x u s : Nat)
    (h : ScalarStep x 0 u 1 s 6) :
    (x = 13 ∧ u = 1 ∧ s = 0) := by
  rcases h with ⟨⟨hx, hl, hu, hr, hs, hL0, hL1, hR0, hR1⟩, he⟩
  have huc : u = 0 ∨ u = 1 := by omega
  have hsc : s = 0 ∨ s = 1 := by omega
  rcases huc with hu0 | hu1 <;> rcases hsc with hs0 | hs1 <;> omega

private theorem step_inverse_1_1_9 (x u s : Nat)
    (h : ScalarStep x 1 u 1 s 9) :
    (x = 14 ∧ u = 1 ∧ s = 0) := by
  rcases h with ⟨⟨hx, hl, hu, hr, hs, hL0, hL1, hR0, hR1⟩, he⟩
  have huc : u = 0 ∨ u = 1 := by omega
  have hsc : s = 0 ∨ s = 1 := by omega
  rcases huc with hu0 | hu1 <;> rcases hsc with hs0 | hs1 <;> omega

private theorem step_inverse_0_1_14 (x u s : Nat)
    (h : ScalarStep x 0 u 1 s 14) :
    (x = 17 ∧ u = 1 ∧ s = 0) := by
  rcases h with ⟨⟨hx, hl, hu, hr, hs, hL0, hL1, hR0, hR1⟩, he⟩
  have huc : u = 0 ∨ u = 1 := by omega
  have hsc : s = 0 ∨ s = 1 := by omega
  rcases huc with hu0 | hu1 <;> rcases hsc with hs0 | hs1 <;> omega

private theorem step_inverse_0_0_17 (x u s : Nat)
    (h : ScalarStep x 0 u 0 s 17) :
    (x = 8 ∧ u = 0 ∧ s = 1) := by
  rcases h with ⟨⟨hx, hl, hu, hr, hs, hL0, hL1, hR0, hR1⟩, he⟩
  have huc : u = 0 ∨ u = 1 := by omega
  have hsc : s = 0 ∨ s = 1 := by omega
  rcases huc with hu0 | hu1 <;> rcases hsc with hs0 | hs1 <;> omega

private theorem step_inverse_1_0_8 (x u s : Nat)
    (h : ScalarStep x 1 u 0 s 8) :
    (x = 3 ∧ u = 0 ∧ s = 1) := by
  rcases h with ⟨⟨hx, hl, hu, hr, hs, hL0, hL1, hR0, hR1⟩, he⟩
  have huc : u = 0 ∨ u = 1 := by omega
  have hsc : s = 0 ∨ s = 1 := by omega
  rcases huc with hu0 | hu1 <;> rcases hsc with hs0 | hs1 <;> omega

private theorem step_inverse_1_1_18 (x u s : Nat)
    (h : ScalarStep x 1 u 1 s 18) :
    (x = 18 ∧ u = 1 ∧ s = 1) := by
  rcases h with ⟨⟨hx, hl, hu, hr, hs, hL0, hL1, hR0, hR1⟩, he⟩
  have huc : u = 0 ∨ u = 1 := by omega
  have hsc : s = 0 ∨ s = 1 := by omega
  rcases huc with hu0 | hu1 <;> rcases hsc with hs0 | hs1 <;> omega

private theorem step_inverse_0_1_18 (x u s : Nat)
    (h : ScalarStep x 0 u 1 s 18) :
    False := by
  rcases h with ⟨⟨hx, hl, hu, hr, hs, hL0, hL1, hR0, hR1⟩, he⟩
  have huc : u = 0 ∨ u = 1 := by omega
  have hsc : s = 0 ∨ s = 1 := by omega
  rcases huc with hu0 | hu1 <;> rcases hsc with hs0 | hs1 <;> omega

private theorem step_inverse_1_0_17 (x u s : Nat)
    (h : ScalarStep x 1 u 0 s 17) :
    (x = 8 ∧ u = 0 ∧ s = 0) := by
  rcases h with ⟨⟨hx, hl, hu, hr, hs, hL0, hL1, hR0, hR1⟩, he⟩
  have huc : u = 0 ∨ u = 1 := by omega
  have hsc : s = 0 ∨ s = 1 := by omega
  rcases huc with hu0 | hu1 <;> rcases hsc with hs0 | hs1 <;> omega

private theorem step_inverse_0_1_8 (x u s : Nat)
    (h : ScalarStep x 0 u 1 s 8) :
    (x = 14 ∧ u = 1 ∧ s = 0) := by
  rcases h with ⟨⟨hx, hl, hu, hr, hs, hL0, hL1, hR0, hR1⟩, he⟩
  have huc : u = 0 ∨ u = 1 := by omega
  have hsc : s = 0 ∨ s = 1 := by omega
  rcases huc with hu0 | hu1 <;> rcases hsc with hs0 | hs1 <;> omega

private theorem step_inverse_1_1_8 (x u s : Nat)
    (h : ScalarStep x 1 u 1 s 8) :
    (x = 13 ∧ u = 1 ∧ s = 1) := by
  rcases h with ⟨⟨hx, hl, hu, hr, hs, hL0, hL1, hR0, hR1⟩, he⟩
  have huc : u = 0 ∨ u = 1 := by omega
  have hsc : s = 0 ∨ s = 1 := by omega
  rcases huc with hu0 | hu1 <;> rcases hsc with hs0 | hs1 <;> omega

private theorem step_inverse_1_1_14 (x u s : Nat)
    (h : ScalarStep x 1 u 1 s 14) :
    (x = 16 ∧ u = 1 ∧ s = 1) := by
  rcases h with ⟨⟨hx, hl, hu, hr, hs, hL0, hL1, hR0, hR1⟩, he⟩
  have huc : u = 0 ∨ u = 1 := by omega
  have hsc : s = 0 ∨ s = 1 := by omega
  rcases huc with hu0 | hu1 <;> rcases hsc with hs0 | hs1 <;> omega

private theorem step_inverse_0_1_16 (x u s : Nat)
    (h : ScalarStep x 0 u 1 s 16) :
    (x = 18 ∧ u = 1 ∧ s = 0) := by
  rcases h with ⟨⟨hx, hl, hu, hr, hs, hL0, hL1, hR0, hR1⟩, he⟩
  have huc : u = 0 ∨ u = 1 := by omega
  have hsc : s = 0 ∨ s = 1 := by omega
  rcases huc with hu0 | hu1 <;> rcases hsc with hs0 | hs1 <;> omega

private theorem step_inverse_1_0_18 (x u s : Nat)
    (h : ScalarStep x 1 u 0 s 18) :
    (x = 8 ∧ u = 0 ∧ s = 1) := by
  rcases h with ⟨⟨hx, hl, hu, hr, hs, hL0, hL1, hR0, hR1⟩, he⟩
  have huc : u = 0 ∨ u = 1 := by omega
  have hsc : s = 0 ∨ s = 1 := by omega
  rcases huc with hu0 | hu1 <;> rcases hsc with hs0 | hs1 <;> omega

private theorem step_inverse_1_0_0 (x u s : Nat)
    (h : ScalarStep x 1 u 0 s 0) :
    False := by
  rcases h with ⟨⟨hx, hl, hu, hr, hs, hL0, hL1, hR0, hR1⟩, he⟩
  have huc : u = 0 ∨ u = 1 := by omega
  have hsc : s = 0 ∨ s = 1 := by omega
  rcases huc with hu0 | hu1 <;> rcases hsc with hs0 | hs1 <;> omega

private theorem step_inverse_1_0_1 (x u s : Nat)
    (h : ScalarStep x 1 u 0 s 1) :
    (x = 0 ∧ u = 0 ∧ s = 0) := by
  rcases h with ⟨⟨hx, hl, hu, hr, hs, hL0, hL1, hR0, hR1⟩, he⟩
  have huc : u = 0 ∨ u = 1 := by omega
  have hsc : s = 0 ∨ s = 1 := by omega
  rcases huc with hu0 | hu1 <;> rcases hsc with hs0 | hs1 <;> omega

private theorem step_inverse_1_1_4 (x u s : Nat)
    (h : ScalarStep x 1 u 1 s 4) :
    (x = 11 ∧ u = 1 ∧ s = 1) := by
  rcases h with ⟨⟨hx, hl, hu, hr, hs, hL0, hL1, hR0, hR1⟩, he⟩
  have huc : u = 0 ∨ u = 1 := by omega
  have hsc : s = 0 ∨ s = 1 := by omega
  rcases huc with hu0 | hu1 <;> rcases hsc with hs0 | hs1 <;> omega

private theorem step_inverse_1_0_11 (x u s : Nat)
    (h : ScalarStep x 1 u 0 s 11) :
    (x = 5 ∧ u = 0 ∧ s = 0) := by
  rcases h with ⟨⟨hx, hl, hu, hr, hs, hL0, hL1, hR0, hR1⟩, he⟩
  have huc : u = 0 ∨ u = 1 := by omega
  have hsc : s = 0 ∨ s = 1 := by omega
  rcases huc with hu0 | hu1 <;> rcases hsc with hs0 | hs1 <;> omega

private theorem step_inverse_0_1_5 (x u s : Nat)
    (h : ScalarStep x 0 u 1 s 5) :
    (x = 12 ∧ u = 1 ∧ s = 1) := by
  rcases h with ⟨⟨hx, hl, hu, hr, hs, hL0, hL1, hR0, hR1⟩, he⟩
  have huc : u = 0 ∨ u = 1 := by omega
  have hsc : s = 0 ∨ s = 1 := by omega
  rcases huc with hu0 | hu1 <;> rcases hsc with hs0 | hs1 <;> omega

private theorem step_inverse_1_0_4 (x u s : Nat)
    (h : ScalarStep x 1 u 0 s 4) :
    (x = 1 ∧ u = 0 ∧ s = 1) := by
  rcases h with ⟨⟨hx, hl, hu, hr, hs, hL0, hL1, hR0, hR1⟩, he⟩
  have huc : u = 0 ∨ u = 1 := by omega
  have hsc : s = 0 ∨ s = 1 := by omega
  rcases huc with hu0 | hu1 <;> rcases hsc with hs0 | hs1 <;> omega

private theorem step_inverse_0_0_1 (x u s : Nat)
    (h : ScalarStep x 0 u 0 s 1) :
    (x = 0 ∧ u = 0 ∧ s = 1) := by
  rcases h with ⟨⟨hx, hl, hu, hr, hs, hL0, hL1, hR0, hR1⟩, he⟩
  have huc : u = 0 ∨ u = 1 := by omega
  have hsc : s = 0 ∨ s = 1 := by omega
  rcases huc with hu0 | hu1 <;> rcases hsc with hs0 | hs1 <;> omega

private theorem step_inverse_0_0_4 (x u s : Nat)
    (h : ScalarStep x 0 u 0 s 4) :
    (x = 2 ∧ u = 0 ∧ s = 0) := by
  rcases h with ⟨⟨hx, hl, hu, hr, hs, hL0, hL1, hR0, hR1⟩, he⟩
  have huc : u = 0 ∨ u = 1 := by omega
  have hsc : s = 0 ∨ s = 1 := by omega
  rcases huc with hu0 | hu1 <;> rcases hsc with hs0 | hs1 <;> omega

private theorem step_inverse_1_1_2 (x u s : Nat)
    (h : ScalarStep x 1 u 1 s 2) :
    (x = 10 ∧ u = 1 ∧ s = 1) := by
  rcases h with ⟨⟨hx, hl, hu, hr, hs, hL0, hL1, hR0, hR1⟩, he⟩
  have huc : u = 0 ∨ u = 1 := by omega
  have hsc : s = 0 ∨ s = 1 := by omega
  rcases huc with hu0 | hu1 <;> rcases hsc with hs0 | hs1 <;> omega

private theorem step_inverse_0_0_9 (x u s : Nat)
    (h : ScalarStep x 0 u 0 s 9) :
    (x = 4 ∧ u = 0 ∧ s = 1) := by
  rcases h with ⟨⟨hx, hl, hu, hr, hs, hL0, hL1, hR0, hR1⟩, he⟩
  have huc : u = 0 ∨ u = 1 := by omega
  have hsc : s = 0 ∨ s = 1 := by omega
  rcases huc with hu0 | hu1 <;> rcases hsc with hs0 | hs1 <;> omega

private theorem chain_first
    (k j c b uk uj uc ub sk sj sc sb y : Nat)
    (hK : ScalarStep k 0 uk 1 sk j)
    (hJ : ScalarStep j 1 uj 0 sj c)
    (hC : ScalarStep c 0 uc 1 sc b)
    (hB : ScalarStep b 1 ub 1 sb y)
    (hy : y = 0) :
    (y = 0 ∧ k = 12 ∧ j = 4 ∧ c = 9 ∧ b = 9 ∧ uk = 1 ∧ uj = 0 ∧ uc = 0 ∧ ub = 1 ∧ sk = 0 ∧ sj = 0 ∧ sc = 1 ∧ sb = 1) ∨
    (y = 0 ∧ k = 9 ∧ j = 9 ∧ c = 9 ∧ b = 9 ∧ uk = 0 ∧ uj = 1 ∧ uc = 0 ∧ ub = 1 ∧ sk = 1 ∧ sj = 0 ∧ sc = 1 ∧ sb = 1) ∨
    (y = 0 ∧ k = 14 ∧ j = 9 ∧ c = 9 ∧ b = 9 ∧ uk = 1 ∧ uj = 1 ∧ uc = 0 ∧ ub = 1 ∧ sk = 1 ∧ sj = 0 ∧ sc = 1 ∧ sb = 1) ∨
    (y = 0 ∧ k = 13 ∧ j = 6 ∧ c = 14 ∧ b = 9 ∧ uk = 1 ∧ uj = 0 ∧ uc = 1 ∧ ub = 1 ∧ sk = 0 ∧ sj = 1 ∧ sc = 1 ∧ sb = 1) := by
  have hY := hy
  rcases step_inverse_1_1_0 b ub sb (by simpa only [hY] using hB) with ⟨hBV, hBU, hBS⟩
  rcases step_inverse_0_1_9 c uc sc (by simpa only [hBV] using hC) with hrow | hrow
  · rcases hrow with ⟨hCV, hCU, hCS⟩
    rcases step_inverse_1_0_9 j uj sj (by simpa only [hCV] using hJ) with hrow | hrow
    · rcases hrow with ⟨hJV, hJU, hJS⟩
      rcases step_inverse_0_1_4 k uk sk (by simpa only [hJV] using hK) with ⟨hKV, hKU, hKS⟩
      exact Or.inl ⟨hY, hKV, hJV, hCV, hBV, hKU, hJU, hCU, hBU, hKS, hJS, hCS, hBS⟩
    · rcases hrow with ⟨hJV, hJU, hJS⟩
      rcases step_inverse_0_1_9 k uk sk (by simpa only [hJV] using hK) with hrow | hrow
      · rcases hrow with ⟨hKV, hKU, hKS⟩
        exact Or.inr (Or.inl ⟨hY, hKV, hJV, hCV, hBV, hKU, hJU, hCU, hBU, hKS, hJS, hCS, hBS⟩)
      · rcases hrow with ⟨hKV, hKU, hKS⟩
        exact Or.inr (Or.inr (Or.inl ⟨hY, hKV, hJV, hCV, hBV, hKU, hJU, hCU, hBU, hKS, hJS, hCS, hBS⟩))
  · rcases hrow with ⟨hCV, hCU, hCS⟩
    rcases step_inverse_1_0_14 j uj sj (by simpa only [hCV] using hJ) with ⟨hJV, hJU, hJS⟩
    rcases step_inverse_0_1_6 k uk sk (by simpa only [hJV] using hK) with ⟨hKV, hKU, hKS⟩
    exact Or.inr (Or.inr (Or.inr (⟨hY, hKV, hJV, hCV, hBV, hKU, hJU, hCU, hBU, hKS, hJS, hCS, hBS⟩)))

private theorem chain_next_12
    (k j c b uk uj uc ub sk sj sc sb y : Nat)
    (hK : ScalarStep k 1 uk 0 sk j)
    (hJ : ScalarStep j 0 uj 0 sj c)
    (hC : ScalarStep c 0 uc 1 sc b)
    (hB : ScalarStep b 1 ub 1 sb y)
    (hy : y = 9 ∨ y = 18) :
    (y = 9 ∧ k = 3 ∧ j = 8 ∧ c = 17 ∧ b = 14 ∧ uk = 0 ∧ uj = 0 ∧ uc = 1 ∧ ub = 1 ∧ sk = 1 ∧ sj = 1 ∧ sc = 0 ∧ sb = 0) := by
  rcases hy with hY | hY
  · rcases step_inverse_1_1_9 b ub sb (by simpa only [hY] using hB) with ⟨hBV, hBU, hBS⟩
    rcases step_inverse_0_1_14 c uc sc (by simpa only [hBV] using hC) with ⟨hCV, hCU, hCS⟩
    rcases step_inverse_0_0_17 j uj sj (by simpa only [hCV] using hJ) with ⟨hJV, hJU, hJS⟩
    rcases step_inverse_1_0_8 k uk sk (by simpa only [hJV] using hK) with ⟨hKV, hKU, hKS⟩
    exact ⟨hY, hKV, hJV, hCV, hBV, hKU, hJU, hCU, hBU, hKS, hJS, hCS, hBS⟩
  · rcases step_inverse_1_1_18 b ub sb (by simpa only [hY] using hB) with ⟨hBV, hBU, hBS⟩
    exact False.elim (step_inverse_0_1_18 c uc sc (by simpa only [hBV] using hC))

private theorem chain_next_9
    (k j c b uk uj uc ub sk sj sc sb y : Nat)
    (hK : ScalarStep k 0 uk 1 sk j)
    (hJ : ScalarStep j 1 uj 0 sj c)
    (hC : ScalarStep c 0 uc 1 sc b)
    (hB : ScalarStep b 1 ub 1 sb y)
    (hy : y = 9 ∨ y = 18) :
    (y = 9 ∧ k = 14 ∧ j = 8 ∧ c = 17 ∧ b = 14 ∧ uk = 1 ∧ uj = 0 ∧ uc = 1 ∧ ub = 1 ∧ sk = 0 ∧ sj = 0 ∧ sc = 0 ∧ sb = 0) := by
  rcases hy with hY | hY
  · rcases step_inverse_1_1_9 b ub sb (by simpa only [hY] using hB) with ⟨hBV, hBU, hBS⟩
    rcases step_inverse_0_1_14 c uc sc (by simpa only [hBV] using hC) with ⟨hCV, hCU, hCS⟩
    rcases step_inverse_1_0_17 j uj sj (by simpa only [hCV] using hJ) with ⟨hJV, hJU, hJS⟩
    rcases step_inverse_0_1_8 k uk sk (by simpa only [hJV] using hK) with ⟨hKV, hKU, hKS⟩
    exact ⟨hY, hKV, hJV, hCV, hBV, hKU, hJU, hCU, hBU, hKS, hJS, hCS, hBS⟩
  · rcases step_inverse_1_1_18 b ub sb (by simpa only [hY] using hB) with ⟨hBV, hBU, hBS⟩
    exact False.elim (step_inverse_0_1_18 c uc sc (by simpa only [hBV] using hC))

private theorem chain_next_14
    (k j c b uk uj uc ub sk sj sc sb y : Nat)
    (hK : ScalarStep k 1 uk 1 sk j)
    (hJ : ScalarStep j 1 uj 0 sj c)
    (hC : ScalarStep c 0 uc 1 sc b)
    (hB : ScalarStep b 1 ub 1 sb y)
    (hy : y = 9 ∨ y = 18) :
    (y = 9 ∧ k = 13 ∧ j = 8 ∧ c = 17 ∧ b = 14 ∧ uk = 1 ∧ uj = 0 ∧ uc = 1 ∧ ub = 1 ∧ sk = 1 ∧ sj = 0 ∧ sc = 0 ∧ sb = 0) := by
  rcases hy with hY | hY
  · rcases step_inverse_1_1_9 b ub sb (by simpa only [hY] using hB) with ⟨hBV, hBU, hBS⟩
    rcases step_inverse_0_1_14 c uc sc (by simpa only [hBV] using hC) with ⟨hCV, hCU, hCS⟩
    rcases step_inverse_1_0_17 j uj sj (by simpa only [hCV] using hJ) with ⟨hJV, hJU, hJS⟩
    rcases step_inverse_1_1_8 k uk sk (by simpa only [hJV] using hK) with ⟨hKV, hKU, hKS⟩
    exact ⟨hY, hKV, hJV, hCV, hBV, hKU, hJU, hCU, hBU, hKS, hJS, hCS, hBS⟩
  · rcases step_inverse_1_1_18 b ub sb (by simpa only [hY] using hB) with ⟨hBV, hBU, hBS⟩
    exact False.elim (step_inverse_0_1_18 c uc sc (by simpa only [hBV] using hC))

private theorem chain_next_13
    (k j c b uk uj uc ub sk sj sc sb y : Nat)
    (hK : ScalarStep k 1 uk 0 sk j)
    (hJ : ScalarStep j 0 uj 1 sj c)
    (hC : ScalarStep c 1 uc 1 sc b)
    (hB : ScalarStep b 1 ub 1 sb y)
    (hy : y = 9 ∨ y = 18) :
    (y = 9 ∧ k = 8 ∧ j = 18 ∧ c = 16 ∧ b = 14 ∧ uk = 0 ∧ uj = 1 ∧ uc = 1 ∧ ub = 1 ∧ sk = 1 ∧ sj = 0 ∧ sc = 1 ∧ sb = 0) := by
  rcases hy with hY | hY
  · rcases step_inverse_1_1_9 b ub sb (by simpa only [hY] using hB) with ⟨hBV, hBU, hBS⟩
    rcases step_inverse_1_1_14 c uc sc (by simpa only [hBV] using hC) with ⟨hCV, hCU, hCS⟩
    rcases step_inverse_0_1_16 j uj sj (by simpa only [hCV] using hJ) with ⟨hJV, hJU, hJS⟩
    rcases step_inverse_1_0_18 k uk sk (by simpa only [hJV] using hK) with ⟨hKV, hKU, hKS⟩
    exact ⟨hY, hKV, hJV, hCV, hBV, hKU, hJU, hCU, hBU, hKS, hJS, hCS, hBS⟩
  · rcases step_inverse_1_1_18 b ub sb (by simpa only [hY] using hB) with ⟨hBV, hBU, hBS⟩
    rcases step_inverse_1_1_18 c uc sc (by simpa only [hBV] using hC) with ⟨hCV, hCU, hCS⟩
    exact False.elim (step_inverse_0_1_18 j uj sj (by simpa only [hCV] using hJ))

private theorem chain_third_13
    (k j c b uk uj uc ub sk sj sc sb y : Nat)
    (hK : ScalarStep k 0 uk 1 sk j)
    (hJ : ScalarStep j 1 uj 0 sj c)
    (hC : ScalarStep c 1 uc 1 sc b)
    (hB : ScalarStep b 1 ub 0 sb y)
    (hy : y = 0 ∨ y = 1 ∨ y = 9)
    (hmax : k ≤ 11) :
    (y = 1 ∧ k = 9 ∧ j = 9 ∧ c = 9 ∧ b = 0 ∧ uk = 0 ∧ uj = 1 ∧ uc = 1 ∧ ub = 0 ∧ sk = 1 ∧ sj = 0 ∧ sc = 1 ∧ sb = 0) := by
  rcases hy with hY | hY | hY
  · exact False.elim (step_inverse_1_0_0 b ub sb (by simpa only [hY] using hB))
  · rcases step_inverse_1_0_1 b ub sb (by simpa only [hY] using hB) with ⟨hBV, hBU, hBS⟩
    rcases step_inverse_1_1_0 c uc sc (by simpa only [hBV] using hC) with ⟨hCV, hCU, hCS⟩
    rcases step_inverse_1_0_9 j uj sj (by simpa only [hCV] using hJ) with hrow | hrow
    · rcases hrow with ⟨hJV, hJU, hJS⟩
      rcases step_inverse_0_1_4 k uk sk (by simpa only [hJV] using hK) with ⟨hKV, hKU, hKS⟩
      have hbad : (12 : Nat) ≤ 11 := by simpa only [hKV] using hmax
      exact False.elim ((by decide : ¬ ((12 : Nat) ≤ 11)) hbad)
    · rcases hrow with ⟨hJV, hJU, hJS⟩
      rcases step_inverse_0_1_9 k uk sk (by simpa only [hJV] using hK) with hrow | hrow
      · rcases hrow with ⟨hKV, hKU, hKS⟩
        exact ⟨hY, hKV, hJV, hCV, hBV, hKU, hJU, hCU, hBU, hKS, hJS, hCS, hBS⟩
      · rcases hrow with ⟨hKV, hKU, hKS⟩
        have hbad : (14 : Nat) ≤ 11 := by simpa only [hKV] using hmax
        exact False.elim ((by decide : ¬ ((14 : Nat) ≤ 11)) hbad)
  · rcases step_inverse_1_0_9 b ub sb (by simpa only [hY] using hB) with hrow | hrow
    · rcases hrow with ⟨hBV, hBU, hBS⟩
      rcases step_inverse_1_1_4 c uc sc (by simpa only [hBV] using hC) with ⟨hCV, hCU, hCS⟩
      rcases step_inverse_1_0_11 j uj sj (by simpa only [hCV] using hJ) with ⟨hJV, hJU, hJS⟩
      rcases step_inverse_0_1_5 k uk sk (by simpa only [hJV] using hK) with ⟨hKV, hKU, hKS⟩
      have hbad : (12 : Nat) ≤ 11 := by simpa only [hKV] using hmax
      exact False.elim ((by decide : ¬ ((12 : Nat) ≤ 11)) hbad)
    · rcases hrow with ⟨hBV, hBU, hBS⟩
      rcases step_inverse_1_1_9 c uc sc (by simpa only [hBV] using hC) with ⟨hCV, hCU, hCS⟩
      rcases step_inverse_1_0_14 j uj sj (by simpa only [hCV] using hJ) with ⟨hJV, hJU, hJS⟩
      rcases step_inverse_0_1_6 k uk sk (by simpa only [hJV] using hK) with ⟨hKV, hKU, hKS⟩
      have hbad : (13 : Nat) ≤ 11 := by simpa only [hKV] using hmax
      exact False.elim ((by decide : ¬ ((13 : Nat) ≤ 11)) hbad)

private theorem chain_third_14
    (k j c b uk uj uc ub sk sj sc sb y : Nat)
    (hK : ScalarStep k 1 uk 1 sk j)
    (hJ : ScalarStep j 0 uj 0 sj c)
    (hC : ScalarStep c 1 uc 0 sc b)
    (hB : ScalarStep b 1 ub 0 sb y)
    (hy : y = 0 ∨ y = 1 ∨ y = 9) :
    (y = 9 ∧ k = 9 ∧ j = 0 ∧ c = 1 ∧ b = 4 ∧ uk = 1 ∧ uj = 0 ∧ uc = 0 ∧ ub = 0 ∧ sk = 1 ∧ sj = 1 ∧ sc = 1 ∧ sb = 0) ∨
    (y = 9 ∧ k = 10 ∧ j = 2 ∧ c = 4 ∧ b = 9 ∧ uk = 1 ∧ uj = 0 ∧ uc = 0 ∧ ub = 1 ∧ sk = 1 ∧ sj = 0 ∧ sc = 0 ∧ sb = 0) ∨
    (y = 9 ∧ k = 11 ∧ j = 4 ∧ c = 9 ∧ b = 9 ∧ uk = 1 ∧ uj = 0 ∧ uc = 1 ∧ ub = 1 ∧ sk = 1 ∧ sj = 1 ∧ sc = 0 ∧ sb = 0) := by
  rcases hy with hY | hY | hY
  · exact False.elim (step_inverse_1_0_0 b ub sb (by simpa only [hY] using hB))
  · rcases step_inverse_1_0_1 b ub sb (by simpa only [hY] using hB) with ⟨hBV, hBU, hBS⟩
    exact False.elim (step_inverse_1_0_0 c uc sc (by simpa only [hBV] using hC))
  · rcases step_inverse_1_0_9 b ub sb (by simpa only [hY] using hB) with hrow | hrow
    · rcases hrow with ⟨hBV, hBU, hBS⟩
      rcases step_inverse_1_0_4 c uc sc (by simpa only [hBV] using hC) with ⟨hCV, hCU, hCS⟩
      rcases step_inverse_0_0_1 j uj sj (by simpa only [hCV] using hJ) with ⟨hJV, hJU, hJS⟩
      rcases step_inverse_1_1_0 k uk sk (by simpa only [hJV] using hK) with ⟨hKV, hKU, hKS⟩
      exact Or.inl ⟨hY, hKV, hJV, hCV, hBV, hKU, hJU, hCU, hBU, hKS, hJS, hCS, hBS⟩
    · rcases hrow with ⟨hBV, hBU, hBS⟩
      rcases step_inverse_1_0_9 c uc sc (by simpa only [hBV] using hC) with hrow | hrow
      · rcases hrow with ⟨hCV, hCU, hCS⟩
        rcases step_inverse_0_0_4 j uj sj (by simpa only [hCV] using hJ) with ⟨hJV, hJU, hJS⟩
        rcases step_inverse_1_1_2 k uk sk (by simpa only [hJV] using hK) with ⟨hKV, hKU, hKS⟩
        exact Or.inr (Or.inl ⟨hY, hKV, hJV, hCV, hBV, hKU, hJU, hCU, hBU, hKS, hJS, hCS, hBS⟩)
      · rcases hrow with ⟨hCV, hCU, hCS⟩
        rcases step_inverse_0_0_9 j uj sj (by simpa only [hCV] using hJ) with ⟨hJV, hJU, hJS⟩
        rcases step_inverse_1_1_4 k uk sk (by simpa only [hJV] using hK) with ⟨hKV, hKU, hKS⟩
        exact Or.inr (Or.inr (⟨hY, hKV, hJV, hCV, hBV, hKU, hJU, hCU, hBU, hKS, hJS, hCS, hBS⟩))

theorem high_seventeen_double_zero_matched_two_column
    (m k j c b f : Nat → Nat) (N i : Nat)
    (hm : Admissible N m) (hk : Admissible (N+1) k)
    (hj : Admissible (N+1) j) (hc : Admissible (N+1) c)
    (hb : Admissible (N+1) b) (hi : 0<i) (hRoom : i+1<N)
    (hMG : carry m N=1)
    (hKNG : carry k (N+1)=0) (hJNG : carry j (N+1)=0)
    (hCNG : carry c (N+1)=0) (hBNG : carry b (N+1)=0)
    (hMK : ∀ r, r<N → nextColumns m N r=k r)
    (hKJ : ∀ r, r<N+1 → nextColumns k (N+1) r=j r)
    (hJC : ∀ r, r<N+1 → nextColumns j (N+1) r=c r)
    (hCB : ∀ r, r<N+1 → nextColumns c (N+1) r=b r)
    (hBF : ∀ r, r<N+1 → nextColumns b (N+1) r=f r)
    (hMPrev : m (i-1)=6 ∨ m (i-1)=15)
    (hLow : carry k i=0 ∧ carry j i=1 ∧ carry c i=0 ∧ carry b i=1)
    (hBack : backCarry k (N+1) i=1 ∧ backCarry j (N+1) i=0 ∧
      backCarry c (N+1) i=1 ∧ backCarry b (N+1) i=1)
    (hF : f i=0) (hNext : f (i+1)=9 ∨ f (i+1)=18) :
    f (i+1)=9 ∧ b i=9 ∧ b (i+1)=14 ∧ backCarry b (N+1) (i+2)=0 ∧
    ((k i=13 ∧ j i=6 ∧ c i=14 ∧ (m i=7 ∨ m i=16) ∧
      k (i+1)=8 ∧ j (i+1)=18 ∧ c (i+1)=16 ∧
      (m (i+1)=1 ∨ m (i+1)=10) ∧
      carry k (i+1)=1 ∧ carry j (i+1)=0 ∧ carry c (i+1)=1 ∧ carry b (i+1)=1 ∧
      backCarry k (N+1) (i+1)=0 ∧ backCarry j (N+1) (i+1)=1 ∧
      backCarry c (N+1) (i+1)=1 ∧ backCarry b (N+1) (i+1)=1 ∧
      backCarry k (N+1) (i+2)=1 ∧ backCarry j (N+1) (i+2)=0 ∧
      backCarry c (N+1) (i+2)=1) ∨
     (k i=14 ∧ j i=9 ∧ c i=9 ∧ (m i=8 ∨ m i=17) ∧
      k (i+1)=13 ∧ j (i+1)=8 ∧ c (i+1)=17 ∧
      (m (i+1)=5 ∨ m (i+1)=14) ∧
      carry k (i+1)=1 ∧ carry j (i+1)=1 ∧ carry c (i+1)=0 ∧ carry b (i+1)=1 ∧
      backCarry k (N+1) (i+1)=1 ∧ backCarry j (N+1) (i+1)=0 ∧
      backCarry c (N+1) (i+1)=1 ∧ backCarry b (N+1) (i+1)=1 ∧
      backCarry k (N+1) (i+2)=1 ∧ backCarry j (N+1) (i+2)=0 ∧
      backCarry c (N+1) (i+2)=0)) := by

  rcases scalar_two_indices N i hi hRoom with
    ⟨hPrevN, hIN, hIS, hNextS, hPred, hSuccPred, hSuccPos⟩
  have hMPrevCol := column_constraints m N (i-1) hm hPrevN
  rw [hPred] at hMPrevCol
  have hM0Col := column_constraints m N i hm hIN
  have hM1Col := column_constraints m N (i+1) hm hRoom
  have hM0Map := growing_balance m N i hm hi hIN hMG
  rw [hMK i hIN] at hM0Map
  have hM1Map := growing_balance m N (i+1) hm hSuccPos hRoom hMG
  rw [hMK (i+1) hRoom, hSuccPred] at hM1Map
  rcases hLow with ⟨hLK, hLJ, hLC, hLB⟩
  rcases hBack with ⟨hRK, hRJ, hRC, hRB⟩
  have hStepK0 := scalar_step_at k (N+1) i hk hIS hKNG
  rw [hKJ i hIS, hLK, hRK] at hStepK0
  have hStepK1 := scalar_step_at k (N+1) (i+1) hk hNextS hKNG
  rw [hKJ (i+1) hNextS] at hStepK1
  have hStepJ0 := scalar_step_at j (N+1) i hj hIS hJNG
  rw [hJC i hIS, hLJ, hRJ] at hStepJ0
  have hStepJ1 := scalar_step_at j (N+1) (i+1) hj hNextS hJNG
  rw [hJC (i+1) hNextS] at hStepJ1
  have hStepC0 := scalar_step_at c (N+1) i hc hIS hCNG
  rw [hCB i hIS, hLC, hRC] at hStepC0
  have hStepC1 := scalar_step_at c (N+1) (i+1) hc hNextS hCNG
  rw [hCB (i+1) hNextS] at hStepC1
  have hStepB0 := scalar_step_at b (N+1) i hb hIS hBNG
  rw [hBF i hIS, hLB, hRB] at hStepB0
  have hStepB1 := scalar_step_at b (N+1) (i+1) hb hNextS hBNG
  rw [hBF (i+1) hNextS] at hStepB1
  have hFirst := chain_first (k i) (j i) (c i) (b i) (carry k (i+1)) (carry j (i+1)) (carry c (i+1)) (carry b (i+1)) (backCarry k (N+1) (i+1)) (backCarry j (N+1) (i+1)) (backCarry c (N+1) (i+1)) (backCarry b (N+1) (i+1)) (f i)
    hStepK0 hStepJ0 hStepC0 hStepB0 hF
  rcases hFirst with hFirst | hFirst | hFirst | hFirst
  · rcases hFirst with ⟨hF0, hK0, hJ0, hC0, hB0, hUK0, hUJ0, hUC0, hUB0, hSK0, hSJ0, hSC0, hSB0⟩
    have hNextRow := chain_next_12 (k (i+1)) (j (i+1)) (c (i+1)) (b (i+1)) (carry k (i+2)) (carry j (i+2)) (carry c (i+2)) (carry b (i+2)) (backCarry k (N+1) (i+2)) (backCarry j (N+1) (i+2)) (backCarry c (N+1) (i+2)) (backCarry b (N+1) (i+2)) (f (i+1))
      (by simpa only [hUK0, hSK0] using hStepK1)
      (by simpa only [hUJ0, hSJ0] using hStepJ1)
      (by simpa only [hUC0, hSC0] using hStepC1)
      (by simpa only [hUB0, hSB0] using hStepB1)
      hNext
    rcases hNextRow with ⟨hF1, hK1, hJ1, hC1, hB1, hUK1, hUJ1, hUC1, hUB1, hSK1, hSJ1, hSC1, hSB1⟩
    have hM0 : m i = 6 ∨ m i = 15 :=
      paired_growing_values (a := 6) (d := 6) hMPrevCol hM0Col hMPrev
        (by decide) (by decide) hM0Map hK0 (by decide) (by decide)
    have hRange := paired_growing_bounds (a := 6) hM0Col hM1Col hM0
      (by decide) (by decide) hM1Map
    have hbad : (6 : Nat) ≤ 4 := by simpa only [hK1] using hRange.1
    exact False.elim ((by decide : ¬ ((6 : Nat) ≤ 4)) hbad)
  · rcases hFirst with ⟨hF0, hK0, hJ0, hC0, hB0, hUK0, hUJ0, hUC0, hUB0, hSK0, hSJ0, hSC0, hSB0⟩
    have hNextRow := chain_next_9 (k (i+1)) (j (i+1)) (c (i+1)) (b (i+1)) (carry k (i+2)) (carry j (i+2)) (carry c (i+2)) (carry b (i+2)) (backCarry k (N+1) (i+2)) (backCarry j (N+1) (i+2)) (backCarry c (N+1) (i+2)) (backCarry b (N+1) (i+2)) (f (i+1))
      (by simpa only [hUK0, hSK0] using hStepK1)
      (by simpa only [hUJ0, hSJ0] using hStepJ1)
      (by simpa only [hUC0, hSC0] using hStepC1)
      (by simpa only [hUB0, hSB0] using hStepB1)
      hNext
    rcases hNextRow with ⟨hF1, hK1, hJ1, hC1, hB1, hUK1, hUJ1, hUC1, hUB1, hSK1, hSJ1, hSC1, hSB1⟩
    have hM0 : m i = 3 ∨ m i = 12 :=
      paired_growing_values (a := 6) (d := 3) hMPrevCol hM0Col hMPrev
        (by decide) (by decide) hM0Map hK0 (by decide) (by decide)
    have hRange := paired_growing_bounds (a := 3) hM0Col hM1Col hM0
      (by decide) (by decide) hM1Map
    have hbad : (14 : Nat) ≤ 13 := by simpa only [hK1] using hRange.2
    exact False.elim ((by decide : ¬ ((14 : Nat) ≤ 13)) hbad)
  · rcases hFirst with ⟨hF0, hK0, hJ0, hC0, hB0, hUK0, hUJ0, hUC0, hUB0, hSK0, hSJ0, hSC0, hSB0⟩
    have hNextRow := chain_next_14 (k (i+1)) (j (i+1)) (c (i+1)) (b (i+1)) (carry k (i+2)) (carry j (i+2)) (carry c (i+2)) (carry b (i+2)) (backCarry k (N+1) (i+2)) (backCarry j (N+1) (i+2)) (backCarry c (N+1) (i+2)) (backCarry b (N+1) (i+2)) (f (i+1))
      (by simpa only [hUK0, hSK0] using hStepK1)
      (by simpa only [hUJ0, hSJ0] using hStepJ1)
      (by simpa only [hUC0, hSC0] using hStepC1)
      (by simpa only [hUB0, hSB0] using hStepB1)
      hNext
    rcases hNextRow with ⟨hF1, hK1, hJ1, hC1, hB1, hUK1, hUJ1, hUC1, hUB1, hSK1, hSJ1, hSC1, hSB1⟩
    have hM0 : m i = 8 ∨ m i = 17 :=
      paired_growing_values (a := 6) (d := 8) hMPrevCol hM0Col hMPrev
        (by decide) (by decide) hM0Map hK0 (by decide) (by decide)
    have hM1 : m (i+1) = 5 ∨ m (i+1) = 14 :=
      paired_growing_values (a := 8) (d := 5) hM0Col hM1Col hM0
        (by decide) (by decide) hM1Map hK1 (by decide) (by decide)
    exact ⟨hF1, hB0, hB1, hSB1, Or.inr ⟨hK0, hJ0, hC0, hM0, hK1, hJ1, hC1, hM1, hUK0, hUJ0, hUC0, hUB0, hSK0, hSJ0, hSC0, hSB0, hSK1, hSJ1, hSC1⟩⟩
  · rcases hFirst with ⟨hF0, hK0, hJ0, hC0, hB0, hUK0, hUJ0, hUC0, hUB0, hSK0, hSJ0, hSC0, hSB0⟩
    have hNextRow := chain_next_13 (k (i+1)) (j (i+1)) (c (i+1)) (b (i+1)) (carry k (i+2)) (carry j (i+2)) (carry c (i+2)) (carry b (i+2)) (backCarry k (N+1) (i+2)) (backCarry j (N+1) (i+2)) (backCarry c (N+1) (i+2)) (backCarry b (N+1) (i+2)) (f (i+1))
      (by simpa only [hUK0, hSK0] using hStepK1)
      (by simpa only [hUJ0, hSJ0] using hStepJ1)
      (by simpa only [hUC0, hSC0] using hStepC1)
      (by simpa only [hUB0, hSB0] using hStepB1)
      hNext
    rcases hNextRow with ⟨hF1, hK1, hJ1, hC1, hB1, hUK1, hUJ1, hUC1, hUB1, hSK1, hSJ1, hSC1, hSB1⟩
    have hM0 : m i = 7 ∨ m i = 16 :=
      paired_growing_values (a := 6) (d := 7) hMPrevCol hM0Col hMPrev
        (by decide) (by decide) hM0Map hK0 (by decide) (by decide)
    have hM1 : m (i+1) = 1 ∨ m (i+1) = 10 :=
      paired_growing_values (a := 7) (d := 1) hM0Col hM1Col hM0
        (by decide) (by decide) hM1Map hK1 (by decide) (by decide)
    exact ⟨hF1, hB0, hB1, hSB1, Or.inl ⟨hK0, hJ0, hC0, hM0, hK1, hJ1, hC1, hM1, hUK0, hUJ0, hUC0, hUB0, hSK0, hSJ0, hSC0, hSB0, hSK1, hSJ1, hSC1⟩⟩

#print axioms high_seventeen_double_zero_matched_two_column

theorem high_seventeen_double_zero_matched_third_column
    (m k j c b f : Nat → Nat) (N i : Nat)
    (hm : Admissible N m) (hk : Admissible (N+1) k)
    (hj : Admissible (N+1) j) (hc : Admissible (N+1) c)
    (hb : Admissible (N+1) b) (hi : 0<i) (hRoom : i+2<N)
    (hMG : carry m N=1)
    (hKNG : carry k (N+1)=0) (hJNG : carry j (N+1)=0)
    (hCNG : carry c (N+1)=0) (hBNG : carry b (N+1)=0)
    (hMK : ∀ r, r<N → nextColumns m N r=k r)
    (hKJ : ∀ r, r<N+1 → nextColumns k (N+1) r=j r)
    (hJC : ∀ r, r<N+1 → nextColumns j (N+1) r=c r)
    (hCB : ∀ r, r<N+1 → nextColumns c (N+1) r=b r)
    (hBF : ∀ r, r<N+1 → nextColumns b (N+1) r=f r)
    (hMPrev : m (i-1)=6 ∨ m (i-1)=15)
    (hLow : carry k i=0 ∧ carry j i=1 ∧ carry c i=0 ∧ carry b i=1)
    (hBack : backCarry k (N+1) i=1 ∧ backCarry j (N+1) i=0 ∧
      backCarry c (N+1) i=1 ∧ backCarry b (N+1) i=1)
    (hF : f i=0) (hNext : f (i+1)=9 ∨ f (i+1)=18) 
    (hThird : f (i+2)=0 ∨ f (i+2)=1 ∨ f (i+2)=9) :
    f (i+1)=9 ∧ (f (i+2)=1 ∨ f (i+2)=9) ∧
    ((k i=13 ∧ f (i+2)=1 ∧
      k (i+2)=9 ∧ j (i+2)=9 ∧ c (i+2)=9 ∧ b (i+2)=0 ∧
      (m (i+2)=8 ∨ m (i+2)=17) ∧
      carry k (i+2)=0 ∧ carry j (i+2)=1 ∧ carry c (i+2)=1 ∧ carry b (i+2)=1 ∧
      backCarry k (N+1) (i+3)=1 ∧ backCarry j (N+1) (i+3)=0 ∧
      backCarry c (N+1) (i+3)=1 ∧ backCarry b (N+1) (i+3)=0) ∨
     (k i=14 ∧ f (i+2)=9 ∧
      carry k (i+2)=1 ∧ carry j (i+2)=0 ∧ carry c (i+2)=1 ∧ carry b (i+2)=1 ∧
      ((k (i+2)=9 ∧ j (i+2)=0 ∧ c (i+2)=1 ∧ b (i+2)=4 ∧
        (m (i+2)=4 ∨ m (i+2)=13) ∧
        backCarry k (N+1) (i+3)=1 ∧ backCarry j (N+1) (i+3)=1 ∧
        backCarry c (N+1) (i+3)=1 ∧ backCarry b (N+1) (i+3)=0) ∨
       (k (i+2)=10 ∧ j (i+2)=2 ∧ c (i+2)=4 ∧ b (i+2)=9 ∧
        (m (i+2)=5 ∨ m (i+2)=14) ∧
        backCarry k (N+1) (i+3)=1 ∧ backCarry j (N+1) (i+3)=0 ∧
        backCarry c (N+1) (i+3)=0 ∧ backCarry b (N+1) (i+3)=0) ∨
       (k (i+2)=11 ∧ j (i+2)=4 ∧ c (i+2)=9 ∧ b (i+2)=9 ∧
        (m (i+2)=6 ∨ m (i+2)=15) ∧
        backCarry k (N+1) (i+3)=1 ∧ backCarry j (N+1) (i+3)=1 ∧
        backCarry c (N+1) (i+3)=0 ∧ backCarry b (N+1) (i+3)=0)))) := by

  rcases scalar_three_indices N i hi hRoom with
    ⟨hNextN, hThirdS, hThirdPred, hThirdPos⟩
  rcases scalar_two_indices N i hi hNextN with
    ⟨hPrevN, hIN, hIS, hNextS, hPred, hSuccPred, hSuccPos⟩
  have hPrior := high_seventeen_double_zero_matched_two_column
    m k j c b f N i hm hk hj hc hb hi hNextN hMG hKNG hJNG hCNG hBNG
    hMK hKJ hJC hCB hBF hMPrev hLow hBack hF hNext
  rcases hPrior with ⟨hFNine, hBI, hBNext, hBBack, hBranches⟩
  have hM1Col := column_constraints m N (i+1) hm hNextN
  have hM2Col := column_constraints m N (i+2) hm hRoom
  have hM2Map := growing_balance m N (i+2) hm hThirdPos hRoom hMG
  rw [hMK (i+2) hRoom, hThirdPred] at hM2Map
  have hK1Col := column_constraints k (N+1) (i+1) hk hNextS
  have hStepK2 := scalar_step_at k (N+1) (i+2) hk hThirdS hKNG
  rw [hKJ (i+2) hThirdS] at hStepK2
  have hJ1Col := column_constraints j (N+1) (i+1) hj hNextS
  have hStepJ2 := scalar_step_at j (N+1) (i+2) hj hThirdS hJNG
  rw [hJC (i+2) hThirdS] at hStepJ2
  have hC1Col := column_constraints c (N+1) (i+1) hc hNextS
  have hStepC2 := scalar_step_at c (N+1) (i+2) hc hThirdS hCNG
  rw [hCB (i+2) hThirdS] at hStepC2
  have hB1Col := column_constraints b (N+1) (i+1) hb hNextS
  have hStepB2 := scalar_step_at b (N+1) (i+2) hb hThirdS hBNG
  rw [hBF (i+2) hThirdS] at hStepB2
  rcases hBranches with hBranch | hBranch
  · rcases hBranch with ⟨hK0, hJ0, hC0, hM0, hK1, hJ1, hC1, hM1, hUK0, hUJ0, hUC0, hUB0, hSK0, hSJ0, hSC0, hSB0, hSK1, hSJ1, hSC1⟩
    have hLK2 : carry k (i+2) = 0 :=
      scalar_low_small (k (i+1)) (carry k (i+1)) (carry k (i+2))
        (backCarry k (N+1) (i+1)) (backCarry k (N+1) (i+2))
        hK1Col (by rw [hK1]; decide)
    have hLJ2 : carry j (i+2) = 1 :=
      scalar_low_large (j (i+1)) (carry j (i+1)) (carry j (i+2))
        (backCarry j (N+1) (i+1)) (backCarry j (N+1) (i+2))
        hJ1Col (by rw [hJ1]; decide)
    have hLC2 : carry c (i+2) = 1 :=
      scalar_low_large (c (i+1)) (carry c (i+1)) (carry c (i+2))
        (backCarry c (N+1) (i+1)) (backCarry c (N+1) (i+2))
        hC1Col (by rw [hC1]; decide)
    have hLB2 : carry b (i+2) = 1 :=
      scalar_low_large (b (i+1)) (carry b (i+1)) (carry b (i+2))
        (backCarry b (N+1) (i+1)) (backCarry b (N+1) (i+2))
        hB1Col (by rw [hBNext]; decide)
    have hRange := paired_growing_bounds (a := 1) hM1Col hM2Col hM1
      (by decide) (by decide) hM2Map
    have hThirdRow := chain_third_13 (k (i+2)) (j (i+2)) (c (i+2)) (b (i+2)) (carry k (i+3)) (carry j (i+3)) (carry c (i+3)) (carry b (i+3)) (backCarry k (N+1) (i+3)) (backCarry j (N+1) (i+3)) (backCarry c (N+1) (i+3)) (backCarry b (N+1) (i+3)) (f (i+2))
      (by simpa only [hLK2, hSK1] using hStepK2)
      (by simpa only [hLJ2, hSJ1] using hStepJ2)
      (by simpa only [hLC2, hSC1] using hStepC2)
      (by simpa only [hLB2, hBBack] using hStepB2)
      hThird hRange.2
    rcases hThirdRow with ⟨hF2, hK2, hJ2, hC2, hB2, hUK2, hUJ2, hUC2, hUB2, hSK2, hSJ2, hSC2, hSB2⟩
    have hM2 : m (i+2) = 8 ∨ m (i+2) = 17 :=
      paired_growing_values (a := 1) (d := 8) hM1Col hM2Col hM1
        (by decide) (by decide) hM2Map hK2 (by decide) (by decide)
    exact ⟨hFNine, Or.inl hF2, Or.inl ⟨hK0, hF2, hK2, hJ2, hC2, hB2, hM2, hLK2, hLJ2, hLC2, hLB2, hSK2, hSJ2, hSC2, hSB2⟩⟩
  · rcases hBranch with ⟨hK0, hJ0, hC0, hM0, hK1, hJ1, hC1, hM1, hUK0, hUJ0, hUC0, hUB0, hSK0, hSJ0, hSC0, hSB0, hSK1, hSJ1, hSC1⟩
    have hLK2 : carry k (i+2) = 1 :=
      scalar_low_large (k (i+1)) (carry k (i+1)) (carry k (i+2))
        (backCarry k (N+1) (i+1)) (backCarry k (N+1) (i+2))
        hK1Col (by rw [hK1]; decide)
    have hLJ2 : carry j (i+2) = 0 :=
      scalar_low_small (j (i+1)) (carry j (i+1)) (carry j (i+2))
        (backCarry j (N+1) (i+1)) (backCarry j (N+1) (i+2))
        hJ1Col (by rw [hJ1]; decide)
    have hLC2 : carry c (i+2) = 1 :=
      scalar_low_large (c (i+1)) (carry c (i+1)) (carry c (i+2))
        (backCarry c (N+1) (i+1)) (backCarry c (N+1) (i+2))
        hC1Col (by rw [hC1]; decide)
    have hLB2 : carry b (i+2) = 1 :=
      scalar_low_large (b (i+1)) (carry b (i+1)) (carry b (i+2))
        (backCarry b (N+1) (i+1)) (backCarry b (N+1) (i+2))
        hB1Col (by rw [hBNext]; decide)
    have hThirdRow := chain_third_14 (k (i+2)) (j (i+2)) (c (i+2)) (b (i+2)) (carry k (i+3)) (carry j (i+3)) (carry c (i+3)) (carry b (i+3)) (backCarry k (N+1) (i+3)) (backCarry j (N+1) (i+3)) (backCarry c (N+1) (i+3)) (backCarry b (N+1) (i+3)) (f (i+2))
      (by simpa only [hLK2, hSK1] using hStepK2)
      (by simpa only [hLJ2, hSJ1] using hStepJ2)
      (by simpa only [hLC2, hSC1] using hStepC2)
      (by simpa only [hLB2, hBBack] using hStepB2)
      hThird
    rcases hThirdRow with hThirdRow | hThirdRow | hThirdRow
    · rcases hThirdRow with ⟨hF2, hK2, hJ2, hC2, hB2, hUK2, hUJ2, hUC2, hUB2, hSK2, hSJ2, hSC2, hSB2⟩
      have hM2 : m (i+2) = 4 ∨ m (i+2) = 13 :=
        paired_growing_values (a := 5) (d := 4) hM1Col hM2Col hM1
          (by decide) (by decide) hM2Map hK2 (by decide) (by decide)
      exact ⟨hFNine, Or.inr hF2, Or.inr ⟨hK0, hF2, hLK2, hLJ2, hLC2, hLB2, Or.inl ⟨hK2, hJ2, hC2, hB2, hM2, hSK2, hSJ2, hSC2, hSB2⟩⟩⟩
    · rcases hThirdRow with ⟨hF2, hK2, hJ2, hC2, hB2, hUK2, hUJ2, hUC2, hUB2, hSK2, hSJ2, hSC2, hSB2⟩
      have hM2 : m (i+2) = 5 ∨ m (i+2) = 14 :=
        paired_growing_values (a := 5) (d := 5) hM1Col hM2Col hM1
          (by decide) (by decide) hM2Map hK2 (by decide) (by decide)
      exact ⟨hFNine, Or.inr hF2, Or.inr ⟨hK0, hF2, hLK2, hLJ2, hLC2, hLB2, Or.inr (Or.inl ⟨hK2, hJ2, hC2, hB2, hM2, hSK2, hSJ2, hSC2, hSB2⟩)⟩⟩
    · rcases hThirdRow with ⟨hF2, hK2, hJ2, hC2, hB2, hUK2, hUJ2, hUC2, hUB2, hSK2, hSJ2, hSC2, hSB2⟩
      have hM2 : m (i+2) = 6 ∨ m (i+2) = 15 :=
        paired_growing_values (a := 5) (d := 6) hM1Col hM2Col hM1
          (by decide) (by decide) hM2Map hK2 (by decide) (by decide)
      exact ⟨hFNine, Or.inr hF2, Or.inr ⟨hK0, hF2, hLK2, hLJ2, hLC2, hLB2, Or.inr (Or.inr ⟨hK2, hJ2, hC2, hB2, hM2, hSK2, hSJ2, hSC2, hSB2⟩)⟩⟩

#print axioms high_seventeen_double_zero_matched_third_column

end P196.Direct196Nongrowth.HighSeventeenDoubleZeroMatchedFollowing
