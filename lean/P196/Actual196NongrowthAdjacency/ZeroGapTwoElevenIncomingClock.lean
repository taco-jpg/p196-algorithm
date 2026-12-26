import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_NATIVE_PENDING.
Two genuine SAME incoming edges into a width-four-or-larger2/11 prefix
force the nearest clock to be nongrowing and the older clock to be growing.
The intermediate width is at least five, derived from its actual carry cuts.
The11/18 exclusion covers both source clocks. No occurrence or P196 claim.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def TwoElevenIncomingClockProfile (v q : Nat → Nat) (V Q : Nat) : Prop :=
  4 ≤ V ∧ 5 ≤ Q ∧ V+1 = Q ∧
  carry v V = 1 ∧ carry q Q = 0 ∧
  q 0 = 1 ∧ q 1 = 5 ∧ carry q 1 = 0 ∧ carry q 2 = 0 ∧
  carry q (Q-1) = 0 ∧ carry q (Q-2) = 1 ∧
  v 0 = 10 ∧ carry v 1 = 1 ∧
  ((v 1 = 4 ∧ carry v 2 = 0 ∧ carry v (V-1) = 0) ∨
   (v 1 = 13 ∧ carry v 2 = 1 ∧ carry v (V-1) = 1))

private theorem actual_column_bounds
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L) :
    q i ≤ 18 ∧ carry q (L-1-i) ≤ 1 ∧
      (q i + carry q (L-1-i)) / 10 = carry q (L-i) := by
  refine ⟨hq.2.2.1 i hi, ?_, ?_⟩
  · exact carry_bounded q L hq.2.2.1 (L-1-i) (by omega)
  · exact (folded_carry_transition q L i hi hq.2.2.2.1).2.symm
private theorem actual_nongrowing_cell
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L)
    (hNG : carry q L = 0) :
    q i ≤ 18 ∧ carry q (L-1-i) ≤ 1 ∧
    (q i + carry q (L-1-i)) / 10 = carry q (L-i) ∧
    (q i + carry q i) % 10 + (q i + carry q (L-1-i)) % 10 =
      nextColumns q L i := by
  obtain ⟨hb, hh, ht⟩ := actual_column_bounds q L i hq hi
  exact ⟨hb, hh, ht, (folded_emission_no_overflow q L i hi
    hq.2.2.2.1 hNG).symm⟩
private theorem growing_successor_emission
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i+1 < L)
    (hG : carry q L = 1) :
    nextColumns q L (i+1) =
      (q (i+1) + carry q (i+1)) % 10 +
        (q i + carry q (L-(i+1))) % 10 := by
  have hd := folded_delay_update q L i (by omega) hq.2.2.2.1
  have hindex : L-1-i = L-(i+1) := by omega
  rw [hindex] at hd
  have he := folded_emission_overflow q L (i+1) hi hG
  rw [hd] at he
  exact he
private theorem nongrowing_outer_one_impossible
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q)
    (hNG : carry q L = 0)
    (h0 : nextColumns q L 0 = 1) : False := by
  have hl0 : carry q 0 = 0 := rfl
  have hpos := hq.2.1
  obtain ⟨hb0, hh1, ht0, he0⟩ :=
    actual_nongrowing_cell q L 0 hq hq.1 hNG
  simp only [Nat.sub_zero] at hh1 ht0 he0
  rw [hNG] at ht0
  rw [hl0, Nat.add_zero, h0] at he0
  omega


/-- Paired11/18 is excluded for every actual incoming clock. -/
theorem all_clock_eleven_eighteen_impossible
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q)
    (hW : 2 ≤ nextWidth q L)
    (h0 : nextColumns q L 0 = 11)
    (h1 : nextColumns q L 1 = 18) : False := by
  have hc := carry_bounded q L hq.2.2.1 L (Nat.le_refl L)
  have hclock : carry q L = 0 ∨ carry q L = 1 := by omega
  rcases hclock with hNG | hG
  · have hL : 2 ≤ L := by simpa only [nextWidth, hNG, if_true] using hW
    have hl0 : carry q 0 = 0 := rfl
    obtain ⟨hb0, hr1, ht0, he0⟩ :=
      actual_nongrowing_cell q L 0 hq (by omega) hNG
    simp only [Nat.sub_zero] at hr1 ht0 he0
    rw [hNG] at ht0
    rw [hl0, Nat.add_zero, h0] at he0
    have hq0 : q 0 = 5 := by omega
    have hh1 : carry q (L-1) = 1 := by omega
    have hl1 : carry q 1 = 0 := by
      change (q 0 + 0) / 10 = 0
      rw [hq0]
      decide
    obtain ⟨hb1, hr2, ht1, he1⟩ :=
      actual_nongrowing_cell q L 1 hq (by omega) hNG
    have ix : L-1-1 = L-2 := by omega
    simp only [ix] at hr2 ht1 he1
    rw [hh1] at ht1
    rw [hl1, Nat.add_zero, h1] at he1
    have hrCases : carry q (L-2) = 0 ∨ carry q (L-2) = 1 := by omega
    rcases hrCases with hr0 | hr1
    · rw [hr0] at ht1 he1
      omega
    · rw [hr1] at ht1 he1
      omega
  · have he := next_column_overflow_outer q L hq.1 hG
    rw [h0] at he
    have hb0 := hq.2.2.1 0 hq.1
    have hl1b := carry_bounded q L hq.2.2.1 1 (by omega)
    have hl1eq : carry q 1 = q 0 / 10 := by simp only [carry, Nat.add_zero]
    omega

private theorem growing_two_eleven_head
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 2 ≤ L)
    (hG : carry q L = 1)
    (h0 : nextColumns q L 0 = 2)
    (h1 : nextColumns q L 1 = 11) :
    q 0 = 11 ∧ q 1 = 18 := by
  have he0 := next_column_overflow_outer q L hq.1 hG
  rw [h0] at he0
  obtain ⟨hb0, hr1, ht0⟩ := actual_column_bounds q L 0 hq (by omega)
  simp only [Nat.sub_zero] at hr1 ht0
  rw [hG] at ht0
  have hl1b := carry_bounded q L hq.2.2.1 1 (by omega)
  have hq0 : q 0 = 11 := by omega
  have hl1 : carry q 1 = 1 := by
    change (q 0 + 0) / 10 = 1
    rw [hq0]
    decide
  obtain ⟨hb1, hr2, ht1⟩ := actual_column_bounds q L 1 hq (by omega)
  have ix : L-1-1 = L-2 := by omega
  simp only [ix] at hr2 ht1
  have he1 := growing_successor_emission q L 0 hq (by omega) hG
  change nextColumns q L 1 =
    (q 1 + carry q 1) % 10 + (q 0 + carry q (L-1)) % 10 at he1
  rw [h1, hq0, hl1] at he1
  have hh1 : carry q (L-1) = 1 := by omega
  rw [hh1] at ht1 he1
  have hq1 : q 1 = 18 := by omega
  exact ⟨hq0, hq1⟩

private theorem nongrowing_two_eleven_head
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 2 ≤ L)
    (hNG : carry q L = 0)
    (h0 : nextColumns q L 0 = 2)
    (h1 : nextColumns q L 1 = 11) :
    q 0 = 1 ∧ q 1 = 5 ∧ carry q 1 = 0 ∧ carry q 2 = 0 ∧
    carry q (L-1) = 0 ∧ carry q (L-2) = 1 := by
  have hl0 : carry q 0 = 0 := rfl
  obtain ⟨hb0, hr1, ht0, he0⟩ :=
    actual_nongrowing_cell q L 0 hq (by omega) hNG
  simp only [Nat.sub_zero] at hr1 ht0 he0
  rw [hNG] at ht0
  rw [hl0, Nat.add_zero, h0] at he0
  have hq0 : q 0 = 1 := by omega
  have hh1 : carry q (L-1) = 0 := by omega
  have hl1 : carry q 1 = 0 := by
    change (q 0 + 0) / 10 = 0
    rw [hq0]
    decide
  obtain ⟨hb1, hr2, ht1, he1⟩ :=
    actual_nongrowing_cell q L 1 hq (by omega) hNG
  have ix : L-1-1 = L-2 := by omega
  simp only [ix] at hr2 ht1 he1
  rw [hh1] at ht1
  rw [hl1, Nat.add_zero, h1] at he1
  have hq1 : q 1 = 5 := by omega
  have hh2 : carry q (L-2) = 1 := by omega
  have hl2 : carry q 2 = 0 := by
    change (q 1 + carry q 1) / 10 = 0
    rw [hq1, hl1]
    decide
  exact ⟨hq0, hq1, hl1, hl2, hh1, hh2⟩

private theorem growing_one_five_head
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 2 ≤ L)
    (hG : carry q L = 1)
    (h0 : nextColumns q L 0 = 1)
    (h1 : nextColumns q L 1 = 5) :
    q 0 = 10 ∧ carry q 1 = 1 ∧
    ((q 1 = 4 ∧ carry q 2 = 0 ∧ carry q (L-1) = 0) ∨
     (q 1 = 13 ∧ carry q 2 = 1 ∧ carry q (L-1) = 1)) := by
  have he0 := next_column_overflow_outer q L hq.1 hG
  rw [h0] at he0
  obtain ⟨hb0, hr1, ht0⟩ := actual_column_bounds q L 0 hq (by omega)
  simp only [Nat.sub_zero] at hr1 ht0
  rw [hG] at ht0
  have hl1b := carry_bounded q L hq.2.2.1 1 (by omega)
  have hq0 : q 0 = 10 := by omega
  have hl1 : carry q 1 = 1 := by
    change (q 0 + 0) / 10 = 1
    rw [hq0]
    decide
  obtain ⟨hb1, hr2, ht1⟩ := actual_column_bounds q L 1 hq (by omega)
  have ix : L-1-1 = L-2 := by omega
  simp only [ix] at hr2 ht1
  have he1 := growing_successor_emission q L 0 hq (by omega) hG
  change nextColumns q L 1 =
    (q 1 + carry q 1) % 10 + (q 0 + carry q (L-1)) % 10 at he1
  rw [h1, hq0, hl1] at he1
  have hrCases : carry q (L-1) = 0 ∨ carry q (L-1) = 1 := by omega
  refine ⟨hq0, hl1, ?_⟩
  rcases hrCases with hr0 | hr1eq
  · rw [hr0] at ht1 he1
    have hq1 : q 1 = 4 := by omega
    have hl2 : carry q 2 = 0 := by
      change (q 1 + carry q 1) / 10 = 0
      rw [hq1, hl1]
      decide
    exact Or.inl ⟨hq1, hl2, hr0⟩
  · rw [hr1eq] at ht1 he1
    have hq1 : q 1 = 13 := by omega
    have hl2 : carry q 2 = 1 := by
      change (q 1 + carry q 1) / 10 = 1
      rw [hq1, hl1]
      decide
    exact Or.inr ⟨hq1, hl2, hr1eq⟩

/-- Both clocks and the minimum widths follow from the same two edges. -/
theorem two_incoming_two_eleven_clock
    (v q : Nat → Nat) (V Q : Nat)
    (hv : Admissible V v) (hq : Admissible Q q)
    (hVQ : nextWidth v V = Q)
    (hvq : ∀ i, i < Q → nextColumns v V i = q i)
    (hW : 4 ≤ nextWidth q Q)
    (h0 : nextColumns q Q 0 = 2)
    (h1 : nextColumns q Q 1 = 11) :
    TwoElevenIncomingClockProfile v q V Q := by
  have hqClock := carry_bounded q Q hq.2.2.1 Q (Nat.le_refl Q)
  have hqNG : carry q Q = 0 := by
    apply Classical.byContradiction
    intro hnot
    have hqG : carry q Q = 1 := by omega
    have hQ : 3 ≤ Q := by
      have h := hW
      simp only [nextWidth, hqG, Nat.one_ne_zero, if_false] at h
      omega
    obtain ⟨q0, q1⟩ := growing_two_eleven_head q Q hq (by omega) hqG h0 h1
    have hv0 : nextColumns v V 0 = 11 := (hvq 0 (by omega)).trans q0
    have hv1 : nextColumns v V 1 = 18 := (hvq 1 (by omega)).trans q1
    have hVW : 2 ≤ nextWidth v V := by rw [hVQ]; omega
    exact all_clock_eleven_eighteen_impossible v V hv hVW hv0 hv1
  have hQ : 4 ≤ Q := by simpa only [nextWidth, hqNG, if_true] using hW
  obtain ⟨q0, q1, ql1, ql2, qr1, qr2⟩ :=
    nongrowing_two_eleven_head q Q hq (by omega) hqNG h0 h1
  have hQ5 : 5 ≤ Q := by
    by_cases heq : Q = 4
    · have hi : Q-2 = 2 := by omega
      rw [hi] at qr2
      omega
    · omega
  have hv0 : nextColumns v V 0 = 1 := (hvq 0 (by omega)).trans q0
  have hv1 : nextColumns v V 1 = 5 := (hvq 1 (by omega)).trans q1
  have hvG : carry v V = 1 := by
    have hb := carry_bounded v V hv.2.2.1 V (Nat.le_refl V)
    apply Classical.byContradiction
    intro hnot
    have hvNG : carry v V = 0 := by omega
    exact nongrowing_outer_one_impossible v V hv hvNG hv0
  have hVQeq : V+1 = Q := by
    simpa only [nextWidth, hvG, Nat.one_ne_zero, if_false] using hVQ
  have hV : 4 ≤ V := by omega
  obtain ⟨v0, vl1, vc⟩ := growing_one_five_head v V hv (by omega) hvG hv0 hv1
  exact ⟨hV, hQ5, hVQeq, hvG, hqNG, q0, q1, ql1, ql2, qr1, qr2, v0, vl1, vc⟩

#print axioms all_clock_eleven_eighteen_impossible
#print axioms two_incoming_two_eleven_clock

end P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock
