import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_NATIVE_PENDING.

Two genuine SAME incoming edges restrict the fourth paired coefficient after2/11/4.
The target width lower bound is four. The growing source-width-three boundary is
excluded by the actual middle-pair symmetry of its four-column successor.
No predecessor existence, orbit occurrence or stronger width premise is assumed.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenFourIncomingFourth

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def TwoElevenFourNongrowthProfile (q : Nat → Nat) (L : Nat) : Prop :=
  q 0 = 1 ∧ q 1 = 5 ∧ q 2 = 12 ∧
  carry q 1 = 0 ∧ carry q 2 = 0 ∧ carry q 3 = 1 ∧
  carry q (L-1) = 0 ∧ carry q (L-2) = 1 ∧ carry q (L-3) = 0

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
private theorem growing_two_eleven_four_impossible
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 3 ≤ L)
    (hG : carry q L = 1)
    (h0 : nextColumns q L 0 = 2)
    (h1 : nextColumns q L 1 = 11)
    (h2 : nextColumns q L 2 = 4) : False := by
  have hl0 : carry q 0 = 0 := rfl
  have he0 := next_column_overflow_outer q L hq.1 hG
  rw [h0] at he0
  obtain ⟨hb0, hh1, ht0⟩ := actual_column_bounds q L 0 hq (by omega)
  simp only [Nat.sub_zero] at hh1 ht0
  rw [hG] at ht0
  have hl1eq : carry q 1 = (q 0 + carry q 0) / 10 := rfl
  have hq0 : q 0 = 11 := by omega
  have hl1 : carry q 1 = 1 := by omega
  have ix1 : L-1-1 = L-2 := by omega
  obtain ⟨hb1, hh2, ht1⟩ := actual_column_bounds q L 1 hq (by omega)
  simp only [ix1] at hh2 ht1
  have ge1 := growing_successor_emission q L 0 hq (by omega) hG
  change nextColumns q L 1 =
    (q 1 + carry q 1) % 10 + (q 0 + carry q (L-1)) % 10 at ge1
  rw [h1] at ge1
  have hh1eq : carry q (L-1) = 1 := by omega
  have hq1 : q 1 = 18 := by omega
  have ge2 := growing_successor_emission q L 1 hq (by omega) hG
  change nextColumns q L 2 =
    (q 2 + carry q 2) % 10 + (q 1 + carry q (L-2)) % 10 at ge2
  rw [h2, hq1] at ge2
  omega
private theorem nongrowing_two_eleven_four_profile
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 3 ≤ L)
    (hNG : carry q L = 0)
    (h0 : nextColumns q L 0 = 2)
    (h1 : nextColumns q L 1 = 11)
    (h2 : nextColumns q L 2 = 4) :
    TwoElevenFourNongrowthProfile q L := by
  have hl0 : carry q 0 = 0 := rfl
  have ix1 : L-1-1 = L-2 := by omega
  have ix2 : L-1-2 = L-3 := by omega
  obtain ⟨hb0, hh1, ht0, he0⟩ := actual_nongrowing_cell q L 0 hq (by omega) hNG
  obtain ⟨hb1, hh2, ht1, he1⟩ := actual_nongrowing_cell q L 1 hq (by omega) hNG
  obtain ⟨hb2, hh3, ht2, he2⟩ := actual_nongrowing_cell q L 2 hq (by omega) hNG
  simp only [Nat.sub_zero] at hh1 ht0 he0
  simp only [ix1] at hh2 ht1 he1
  simp only [ix2] at hh3 ht2 he2
  rw [hNG] at ht0
  rw [hl0, Nat.add_zero, h0] at he0
  rw [h1] at he1
  rw [h2] at he2
  have hl1eq : carry q 1 = (q 0 + carry q 0) / 10 := rfl
  have hl2eq : carry q 2 = (q 1 + carry q 1) / 10 := rfl
  have hl3eq : carry q 3 = (q 2 + carry q 2) / 10 := rfl
  have hq0 : q 0 = 1 := by omega
  have hh1eq : carry q (L-1) = 0 := by omega
  have hl1 : carry q 1 = 0 := by omega
  have hq1 : q 1 = 5 := by omega
  have hh2eq : carry q (L-2) = 1 := by omega
  have hl2 : carry q 2 = 0 := by omega
  have hq2 : q 2 = 12 := by omega
  have hh3eq : carry q (L-3) = 0 := by omega
  have hl3 : carry q 3 = 1 := by omega
  exact ⟨hq0, hq1, hq2, hl1, hl2, hl3, hh1eq, hh2eq, hh3eq⟩

private theorem growing_one_five_twelve_fourth_lower
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 4 ≤ L)
    (hG : carry q L = 1)
    (h0 : nextColumns q L 0 = 1)
    (h1 : nextColumns q L 1 = 5)
    (h2 : nextColumns q L 2 = 12) :
    7 ≤ nextColumns q L 3 := by
  have hl0 : carry q 0 = 0 := rfl
  have he0 := next_column_overflow_outer q L hq.1 hG
  rw [h0] at he0
  obtain ⟨hb0, hh1, ht0⟩ := actual_column_bounds q L 0 hq (by omega)
  simp only [Nat.sub_zero] at hh1 ht0
  rw [hG] at ht0
  have hl1eq : carry q 1 = (q 0 + carry q 0) / 10 := rfl
  have hq0 : q 0 = 10 := by omega
  have hl1 : carry q 1 = 1 := by omega
  have ix1 : L-1-1 = L-2 := by omega
  obtain ⟨hb1, hh2, ht1⟩ := actual_column_bounds q L 1 hq (by omega)
  simp only [ix1] at hh2 ht1
  have ge1 := growing_successor_emission q L 0 hq (by omega) hG
  change nextColumns q L 1 =
    (q 1 + carry q 1) % 10 + (q 0 + carry q (L-1)) % 10 at ge1
  rw [h1] at ge1
  have hl2eq : carry q 2 = (q 1 + carry q 1) / 10 := rfl
  have hhead1 :
      (q 1 = 4 ∧ carry q 2 = 0 ∧ carry q (L-1) = 0) ∨
      (q 1 = 13 ∧ carry q 2 = 1 ∧ carry q (L-1) = 1) := by
    have hc : carry q (L-1) = 0 ∨ carry q (L-1) = 1 := by omega
    rcases hc with hzero | hone
    · have hq1 : q 1 = 4 := by omega
      have hl2 : carry q 2 = 0 := by omega
      exact Or.inl ⟨hq1, hl2, hzero⟩
    · have hq1 : q 1 = 13 := by omega
      have hl2 : carry q 2 = 1 := by omega
      exact Or.inr ⟨hq1, hl2, hone⟩
  have ix2 : L-1-2 = L-3 := by omega
  obtain ⟨hb2, hh3, ht2⟩ := actual_column_bounds q L 2 hq (by omega)
  simp only [ix2] at hh3 ht2
  have ge2 := growing_successor_emission q L 1 hq (by omega) hG
  change nextColumns q L 2 =
    (q 2 + carry q 2) % 10 + (q 1 + carry q (L-2)) % 10 at ge2
  rw [h2] at ge2
  have hq2 : q 2 = 8 ∨ q 2 = 17 := by
    have hc : carry q (L-2) = 0 ∨ carry q (L-2) = 1 := by omega
    rcases hhead1 with ⟨hq1, hl2, hr1⟩ | ⟨hq1, hl2, hr1⟩
    · rcases hc with hzero | hone <;> omega
    · rcases hc with hzero | hone <;> omega
  have ge3 := growing_successor_emission q L 2 hq (by omega) hG
  change nextColumns q L 3 =
    (q 3 + carry q 3) % 10 + (q 2 + carry q (L-3)) % 10 at ge3
  rcases hq2 with height | hseventeen
  · rw [height] at ge3
    omega
  · rw [hseventeen] at ge3
    omega

private theorem growing_width_three_middle_mirror
    (q : Nat → Nat) (L : Nat) (hL : L = 3)
    (hG : carry q L = 1) :
    nextColumns q L 1 = nextColumns q L 2 := by
  have hindex : L+1-1-1 = 2 := by omega
  have h := columnSum_symmetric (extended q L) (L+1) 1 (by omega)
  simpa only [nextColumns, hG, Nat.one_ne_zero, if_false, hindex] using h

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

private theorem two_eleven_four_all_clock_profile
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q)
    (hW : 4 ≤ nextWidth q L)
    (h0 : nextColumns q L 0 = 2)
    (h1 : nextColumns q L 1 = 11)
    (h2 : nextColumns q L 2 = 4) :
    carry q L = 0 ∧ TwoElevenFourNongrowthProfile q L := by
  have hb := carry_bounded q L hq.2.2.1 L (Nat.le_refl L)
  have hc : carry q L = 0 ∨ carry q L = 1 := by omega
  rcases hc with hNG | hG
  · have hL : 4 ≤ L := by simpa [nextWidth, hNG] using hW
    exact ⟨hNG, nongrowing_two_eleven_four_profile q L hq (by omega) hNG h0 h1 h2⟩
  · have hWL : 4 ≤ L+1 := by
      simpa only [nextWidth, hG, Nat.one_ne_zero, if_false] using hW
    exact False.elim (growing_two_eleven_four_impossible q L hq (by omega) hG h0 h1 h2)

private theorem terminal_fourth_cases
    (x u y : Nat) (hlo : 7 ≤ x) (hbound : x ≤ 18) (hu : u ≤ 1)
    (hc : (x+u)/10 = 0)
    (he : (x+1)%10+(x+u)%10 = y) :
    y = 9 ∨ y = 15 ∨ y = 16 ∨ y = 17 ∨ y = 18 := by
  have hx : x = 7 ∨ x = 8 ∨ x = 9 := by omega
  have huc : u = 0 ∨ u = 1 := by omega
  rcases hx with h7 | h8 | h9 <;>
    rcases huc with hu0 | hu1 <;> omega

/-- Two SAME incoming rows into2/11/4 force one of five fourth coefficients.
Only the actual target width is bounded below. -/
theorem two_incoming_two_eleven_four_fourth_cases
    (v q : Nat → Nat) (V Q : Nat)
    (hv : Admissible V v) (hq : Admissible Q q)
    (hVQ : nextWidth v V = Q)
    (hvq : ∀ i, i < Q → nextColumns v V i = q i)
    (hW : 4 ≤ nextWidth q Q)
    (h0 : nextColumns q Q 0 = 2)
    (h1 : nextColumns q Q 1 = 11)
    (h2 : nextColumns q Q 2 = 4) :
    nextColumns q Q 3 = 9 ∨ nextColumns q Q 3 = 15 ∨
      nextColumns q Q 3 = 16 ∨ nextColumns q Q 3 = 17 ∨
      nextColumns q Q 3 = 18 := by
  obtain ⟨hqNG, hp⟩ := two_eleven_four_all_clock_profile q Q hq hW h0 h1 h2
  have hQ : 4 ≤ Q := by simpa [nextWidth, hqNG] using hW
  rcases hp with ⟨q0, q1, q2, ql1, ql2, ql3, qh1, qh2, qh3⟩
  have hv0 : nextColumns v V 0 = 1 := (hvq 0 (by omega)).trans q0
  have hv1 : nextColumns v V 1 = 5 := (hvq 1 (by omega)).trans q1
  have hv2 : nextColumns v V 2 = 12 := (hvq 2 (by omega)).trans q2
  have hvG : carry v V = 1 := by
    have hb := carry_bounded v V hv.2.2.1 V (Nat.le_refl V)
    have hc : carry v V = 0 ∨ carry v V = 1 := by omega
    rcases hc with hNG | hG
    · exact False.elim (nongrowing_outer_one_impossible v V hv hNG hv0)
    · exact hG
  have hVQeq : V+1 = Q := by
    simpa only [nextWidth, hvG, Nat.one_ne_zero, if_false] using hVQ
  have hV : 4 ≤ V := by
    by_cases hwide : 4 ≤ V
    · exact hwide
    · have hV3 : V = 3 := by omega
      have hm := growing_width_three_middle_mirror v V hV3 hvG
      rw [hv1, hv2] at hm
      omega
  have hq3lower : 7 ≤ q 3 := by
    have h := growing_one_five_twelve_fourth_lower v V hv hV hvG hv0 hv1 hv2
    have hv3 : nextColumns v V 3 = q 3 := hvq 3 (by omega)
    simpa only [hv3] using h
  obtain ⟨hb3, hh4, ht3, he3⟩ := actual_nongrowing_cell q Q 3 hq (by omega) hqNG
  have ix3 : Q-1-3 = Q-4 := by omega
  simp only [ix3] at hh4 ht3 he3
  rw [qh3] at ht3
  rw [ql3] at he3
  exact terminal_fourth_cases (q 3) (carry q (Q-4)) (nextColumns q Q 3)
    hq3lower hb3 hh4 ht3 he3

#print axioms two_incoming_two_eleven_four_fourth_cases

end P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenFourIncomingFourth
