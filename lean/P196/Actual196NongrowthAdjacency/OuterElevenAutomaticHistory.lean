import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-! Automatic same-history width preservation before an outer-eleven state.
The three actual predecessors are retained. Every short-width case is included.
No fourth predecessor or positive-successor restriction is assumed here. -/
namespace P196.Actual196NongrowthAdjacency.OuterElevenAutomaticHistory
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem input_width_of_distinct_head (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hN : 2 ≤ nextWidth q L)
    (hne : nextColumns q L 0 ≠ nextColumns q L 1) : 2 ≤ L := by
  have hnext := NormalizationBridge.admissible_next q L ha
  have hN3 : 3 ≤ nextWidth q L := by
    by_cases h : 3 ≤ nextWidth q L
    · exact h
    · have hw : nextWidth q L = 2 := by omega
      have hs := hnext.2.2.2.1 0 hnext.1
      rw [hw] at hs
      exact False.elim (hne hs)
  unfold nextWidth at hN3
  split at hN3 <;> omega

/-- An overflowing output with outer pair coefficient five has second at most
fourteen. The input width-two case is included. -/
theorem overflow_outer_five_second_le_fourteen (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 2 ≤ L) (hg : carry q L = 1)
    (h0 : nextColumns q L 0 = 5) : nextColumns q L 1 ≤ 14 := by
  have houter := next_column_overflow_outer q L ha.1 hg
  have hq0 := ha.2.2.1 0 ha.1
  have hc1 := carry_bounded q L ha.2.2.1 1 (by omega)
  have hb1 := carry_bounded q L ha.2.2.1 (L-1) (by omega)
  have ht0 := (folded_carry_transition q L 0 ha.1 ha.2.2.2.1).2
  simp only [Nat.sub_zero] at ht0
  rw [hg] at ht0
  have hq0eq : q 0 = 14 := by omega
  have hd0 := folded_delay_update q L 0 ha.1 ha.2.2.2.1
  simp only [Nat.zero_add, Nat.sub_zero, hq0eq] at hd0
  have hdelay : extended q L (L-1) ≤ 5 := by omega
  have he1 := folded_emission_overflow q L 1 (by omega) hg
  omega

/-- The last of the three actual transitions is forced to preserve width.
Its same predecessor begins with five and a coefficient between15 and17. -/
theorem outer_eleven_high_second_inverse (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hN : 2 ≤ nextWidth q L)
    (h0 : nextColumns q L 0 = 11)
    (h1lo : 11 ≤ nextColumns q L 1) (h1hi : nextColumns q L 1 ≤ 14) :
    carry q L = 0 ∧ 2 ≤ L ∧ q 0 = 5 ∧ 15 ≤ q 1 ∧ q 1 ≤ 17 := by
  have hc : carry q L = 0 := by
    have hb := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
    by_cases hz : carry q L = 0
    · exact hz
    · have hg : carry q L = 1 := by omega
      have ho := next_column_overflow_outer q L ha.1 hg
      have hlow : carry q 1 = q 0 / 10 := by simp [carry]
      omega
  have hL : 2 ≤ L := by simpa only [nextWidth, hc, if_true] using hN
  have hq0 := ha.2.2.1 0 ha.1
  have hb1 := carry_bounded q L ha.2.2.1 (L-1) (by omega)
  have ht0 := folded_carry_transition q L 0 ha.1 ha.2.2.2.1
  have he0 := folded_emission_no_overflow q L 0 ha.1 ha.2.2.2.1 hc
  have hz : carry q 0 = 0 := rfl
  simp only [Nat.sub_zero, Nat.zero_add, hz] at ht0 he0
  rw [hc] at ht0
  rw [h0] at he0
  have hh0 : q 0 = 5 ∧ carry q 1 = 0 ∧ carry q (L-1) = 1 := by omega
  have hq1 := ha.2.2.1 1 (by omega)
  have hb2 := carry_bounded q L ha.2.2.1 (L-2) (by omega)
  have ht1 := folded_carry_transition q L 1 (by omega) ha.2.2.2.1
  have he1 := folded_emission_no_overflow q L 1 (by omega) ha.2.2.2.1 hc
  rw [show L-1-1 = L-2 by omega] at ht1 he1
  rw [hh0.2.1, hh0.2.2] at ht1
  rw [hh0.2.1] at he1
  have hq1ge10 : 10 ≤ q 1 := by
    by_cases h : 10 ≤ q 1
    · exact h
    · have hq1eq : q 1 = 9 := by omega
      have hb2eq : carry q (L-2) = 1 := by omega
      rw [hq1eq, hb2eq] at he1
      omega
  exact ⟨hc, hL, hh0.1, by omega, by omega⟩

/-- The middle transition is forced to preserve width, with its same
predecessor beginning with two and a coefficient between17 and18. -/
theorem outer_five_large_second_inverse (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hN : 2 ≤ nextWidth q L)
    (h0 : nextColumns q L 0 = 5)
    (h1lo : 15 ≤ nextColumns q L 1) (h1hi : nextColumns q L 1 ≤ 17) :
    carry q L = 0 ∧ 2 ≤ L ∧ q 0 = 2 ∧ 17 ≤ q 1 ∧ q 1 ≤ 18 := by
  have hL : 2 ≤ L := input_width_of_distinct_head q L ha hN (by omega)
  have hc : carry q L = 0 := by
    have hb := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
    by_cases hz : carry q L = 0
    · exact hz
    · have hg : carry q L = 1 := by omega
      have hbound := overflow_outer_five_second_le_fourteen q L ha hL hg h0
      omega
  have hq0 := ha.2.2.1 0 ha.1
  have hb1 := carry_bounded q L ha.2.2.1 (L-1) (by omega)
  have ht0 := folded_carry_transition q L 0 ha.1 ha.2.2.2.1
  have he0 := folded_emission_no_overflow q L 0 ha.1 ha.2.2.2.1 hc
  have hz : carry q 0 = 0 := rfl
  simp only [Nat.sub_zero, Nat.zero_add, hz] at ht0 he0
  rw [hc] at ht0
  rw [h0] at he0
  have hh0 : q 0 = 2 ∧ carry q 1 = 0 ∧ carry q (L-1) = 1 := by omega
  have hq1 := ha.2.2.1 1 (by omega)
  have hb2 := carry_bounded q L ha.2.2.1 (L-2) (by omega)
  have ht1 := folded_carry_transition q L 1 (by omega) ha.2.2.2.1
  have he1 := folded_emission_no_overflow q L 1 (by omega) ha.2.2.2.1 hc
  rw [show L-1-1 = L-2 by omega] at ht1 he1
  rw [hh0.2.1, hh0.2.2] at ht1
  rw [hh0.2.1] at he1
  have hq1ge10 : 10 ≤ q 1 := by
    by_cases h : 10 ≤ q 1
    · exact h
    · have hq1eq : q 1 = 9 := by omega
      have hb2eq : carry q (L-2) = 1 := by omega
      rw [hq1eq, hb2eq] at he1
      omega
  exact ⟨hc, hL, hh0.1, by omega, hq1⟩

/-- The earliest transition is forced to preserve width. This reuses the
original accepted outer-two growth bound, without reproving it. -/
theorem outer_two_large_second_nongrowth (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hN : 2 ≤ nextWidth q L)
    (h0 : nextColumns q L 0 = 2) (h1 : 17 ≤ nextColumns q L 1) :
    carry q L = 0 := by
  have hL : 2 ≤ L := input_width_of_distinct_head q L ha hN (by omega)
  have hb := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  by_cases hz : carry q L = 0
  · exact hz
  · have hg : carry q L = 1 := by omega
    have hbound := overflow_outer_two_second_le_eleven q L ha hL hg h0
    omega

/-- All three carries belong to the very same iterated pair history.
No independent inverses or fixed-width assumptions enter the statement. -/
theorem three_step_automatic_nongrowth (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hN : 2 ≤ (iterPairs q L 3).1)
    (h0 : (iterPairs q L 3).2 0 = 11)
    (h1lo : 11 ≤ (iterPairs q L 3).2 1)
    (h1hi : (iterPairs q L 3).2 1 ≤ 14) :
    carry q L = 0 ∧
    carry (iterPairs q L 1).2 (iterPairs q L 1).1 = 0 ∧
    carry (iterPairs q L 2).2 (iterPairs q L 2).1 = 0 := by
  have h2 := outer_eleven_high_second_inverse
    (iterPairs q L 2).2 (iterPairs q L 2).1
    (iterPairs_admissible q L 2 ha) hN h0 h1lo h1hi
  have h1 := outer_five_large_second_inverse
    (iterPairs q L 1).2 (iterPairs q L 1).1
    (iterPairs_admissible q L 1 ha)
    h2.2.1 h2.2.2.1 h2.2.2.2.1 h2.2.2.2.2
  have hz := outer_two_large_second_nongrowth q L ha
    h1.2.1 h1.2.2.1 h1.2.2.2.1
  exact ⟨hz, h1.1, h2.1⟩

/-- The target representation is tied to the SAME ordinary three-step orbit
by canonical uniqueness, only on its physical columns. -/
theorem canonical_three_step_automatic_nongrowth
    (n : Nat) (d e : Nat → Nat) (L N : Nat)
    (hd : Canonical n d L) (he : Canonical (orbit n 3) e N)
    (hN : 2 ≤ N) (h0 : columnSum e N 0 = 11)
    (h1lo : 11 ≤ columnSum e N 1) (h1hi : columnSum e N 1 ≤ 14) :
    carry (columnSum d L) L = 0 ∧
    carry (iterPairs (columnSum d L) L 1).2
      (iterPairs (columnSum d L) L 1).1 = 0 ∧
    carry (iterPairs (columnSum d L) L 2).2
      (iterPairs (columnSum d L) L 2).1 = 0 := by
  let q := columnSum d L
  have ha : Admissible L q := NormalizationBridge.canonical_admissible n d L hd
  obtain ⟨f, hf, hrep⟩ := iterPairs_representation n d q L 3 hd (fun _ _ => rfl)
  obtain ⟨hw, hcols⟩ := canonical_columns_agree (orbit n 3)
    f e (iterPairs q L 3).1 N hf he
  have hagree (i : Nat) (hi : i < N) :
      (iterPairs q L 3).2 i = columnSum e N i :=
    (hrep i (by omega)).symm.trans (hcols i (by omega))
  apply three_step_automatic_nongrowth q L ha (by omega)
  · rw [hagree 0 (by omega), h0]
  · rw [hagree 1 (by omega)]
    exact h1lo
  · rw [hagree 1 (by omega)]
    exact h1hi

#print axioms overflow_outer_five_second_le_fourteen
#print axioms outer_eleven_high_second_inverse
#print axioms outer_five_large_second_inverse
#print axioms outer_two_large_second_nongrowth
#print axioms three_step_automatic_nongrowth
#print axioms canonical_three_step_automatic_nongrowth
end P196.Actual196NongrowthAdjacency.OuterElevenAutomaticHistory
