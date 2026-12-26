import P196.Actual196NongrowthAdjacency.ZeroGapOuterTenIncomingPrefixes

/-!
SOURCE_ONLY_NATIVE_PENDING.
Four actual incoming transitions into paired10/14/9/9 force the
second-nearest transition to grow and the nearest transition not to grow.
The first fourth coefficient14 is eliminated by the fourth incoming edge.
The surviving growing source has a correlated14/(2or11)/(2or11)/(7or16)
profile. This is a necessary return, not an exclusion or occurrence claim.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapTenFourteenNineNineIncomingReturn

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapOuterTenIncomingPrefixes

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- Both actual fourth-coefficient alternatives before older edges. -/
def FirstAlternatives (q : Nat → Nat) (L : Nat) : Prop :=
  q 0 = 5 ∧ q 1 = 7 ∧ q 2 = 4 ∧
  carry q 1 = 0 ∧ carry q 2 = 0 ∧ carry q 3 = 0 ∧
  carry q (L-1) = 0 ∧ carry q (L-2) = 0 ∧
  carry q (L-3) = 1 ∧ carry q (L-4) = 1 ∧
  ((q 3 = 9 ∧ carry q 4 = 0) ∨ (q 3 = 14 ∧ carry q 4 = 1))

/-- Exact low and reflected correlations of the surviving growing row. -/
def GrowingProfile (q : Nat → Nat) (L : Nat) : Prop :=
  4 ≤ L ∧ q 0 = 14 ∧ carry q 1 = 1 ∧
  ((q 1 = 2 ∧ carry q 2 = 0 ∧ carry q (L-1) = 0) ∨
   (q 1 = 11 ∧ carry q 2 = 1 ∧ carry q (L-1) = 1)) ∧
  ((q 2 = 2 ∧ carry q 3 = 0 ∧ carry q (L-2) = 0) ∨
   (q 2 = 11 ∧ carry q 3 = 1 ∧ carry q (L-2) = 1)) ∧
  ((q 3 = 7 ∧ carry q 4 = 0 ∧ carry q (L-3) = 0) ∨
   (q 3 = 16 ∧ carry q 4 = 1 ∧ carry q (L-3) = 1))

/-- Necessary properties of the SAME two nearest supplied rows.
The generic theorem requires all four rows and complete joins. -/
def FourIncomingReturn (b a : Nat → Nat) (B A : Nat) : Prop :=
  carry a A = 0 ∧ carry b B = 1 ∧ B+1 = A ∧
  FirstAlternatives a A ∧ a 3 = 9 ∧ GrowingProfile b B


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

private theorem growing_width_three_mirror
    (q : Nat → Nat) (L : Nat) (hL : L = 3)
    (hG : carry q L = 1) :
    nextColumns q L 0 = nextColumns q L 3 := by
  have hindex : L+1-1-0 = 3 := by omega
  have h := columnSum_symmetric (extended q L) (L+1) 0 (by omega)
  simpa only [nextColumns, hG, Nat.one_ne_zero, if_false, hindex] using h

private theorem first_nongrowing_profile
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 4 ≤ L)
    (hNG : carry q L = 0)
    (h0 : nextColumns q L 0 = 10) (h1 : nextColumns q L 1 = 14)
    (h2 : nextColumns q L 2 = 9) (h3 : nextColumns q L 3 = 9) :
    FirstAlternatives q L := by
  have hl0 : carry q 0 = 0 := rfl
  have hLow1Bound : carry q 1 ≤ 1 :=
    carry_bounded q L hq.2.2.1 1 (by omega)
  have hLow2Bound : carry q 2 ≤ 1 :=
    carry_bounded q L hq.2.2.1 2 (by omega)
  have hLow3Bound : carry q 3 ≤ 1 :=
    carry_bounded q L hq.2.2.1 3 (by omega)
  have hLow4Bound : carry q 4 ≤ 1 :=
    carry_bounded q L hq.2.2.1 4 (by omega)
  have ix1 : L-1-1 = L-2 := by omega
  have ix2 : L-1-2 = L-3 := by omega
  have ix3 : L-1-3 = L-4 := by omega
  obtain ⟨hb0, hh1, ht0, he0⟩ := actual_nongrowing_cell q L 0 hq (by omega) hNG
  obtain ⟨hb1, hh2, ht1, he1⟩ := actual_nongrowing_cell q L 1 hq (by omega) hNG
  obtain ⟨hb2, hh3, ht2, he2⟩ := actual_nongrowing_cell q L 2 hq (by omega) hNG
  obtain ⟨hb3, hh4, ht3, he3⟩ := actual_nongrowing_cell q L 3 hq (by omega) hNG
  simp only [Nat.sub_zero] at hh1 ht0 he0
  simp only [ix1] at hh2 ht1 he1
  simp only [ix2] at hh3 ht2 he2
  simp only [ix3] at hh4 ht3 he3
  rw [hNG] at ht0
  rw [hl0, Nat.add_zero, h0] at he0
  rw [h1] at he1
  rw [h2] at he2
  have hl1eq : carry q 1 = (q 0 + carry q 0) / 10 := rfl
  have hl2eq : carry q 2 = (q 1 + carry q 1) / 10 := rfl
  have hl3eq : carry q 3 = (q 2 + carry q 2) / 10 := rfl
  have hl4eq : carry q 4 = (q 3 + carry q 3) / 10 := rfl
  rw [h3] at he3
  have hq0 : q 0 = 5 := by omega
  have hh1eq : carry q (L-1) = 0 := by omega
  have hl1 : carry q 1 = 0 := by omega
  rw [hl1] at he1 hl2eq
  have hq1 : q 1 = 7 := by omega
  have hh2eq : carry q (L-2) = 0 := by omega
  have hl2 : carry q 2 = 0 := by omega
  rw [hl2] at he2 hl3eq
  have hq2 : q 2 = 4 := by omega
  have hh3eq : carry q (L-3) = 1 := by omega
  have hl3 : carry q 3 = 0 := by omega
  rw [hl3] at he3 hl4eq
  have hh4eq : carry q (L-4) = 1 := by omega
  have hq3 : q 3 = 9 ∨ q 3 = 14 := by omega
  have htail : (q 3 = 9 ∧ carry q 4 = 0) ∨
      (q 3 = 14 ∧ carry q 4 = 1) := by
    rcases hq3 with hnine | hfourteen
    · exact Or.inl ⟨hnine, by omega⟩
    · exact Or.inr ⟨hfourteen, by omega⟩
  exact ⟨hq0, hq1, hq2, hl1, hl2, hl3, hh1eq, hh2eq, hh3eq, hh4eq, htail⟩

private theorem first_all_clock_profile
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q)
    (hW : 4 ≤ nextWidth q L)
    (h0 : nextColumns q L 0 = 10) (h1 : nextColumns q L 1 = 14)
    (h2 : nextColumns q L 2 = 9) (h3 : nextColumns q L 3 = 9) :
    carry q L = 0 ∧ FirstAlternatives q L := by
  have hb := carry_bounded q L hq.2.2.1 L (Nat.le_refl L)
  have hc : carry q L = 0 ∨ carry q L = 1 := by omega
  rcases hc with hNG | hG
  · have hL : 4 ≤ L := by simpa [nextWidth, hNG] using hW
    exact ⟨hNG, first_nongrowing_profile q L hq hL hNG h0 h1 h2 h3⟩
  · have hWL : 4 ≤ L+1 := by
      simpa only [nextWidth, hG, Nat.one_ne_zero, if_false] using hW
    by_cases hL : 4 ≤ L
    · have h := growing_outer_ten_eight_prefix_restriction
        q L hq hL hG h0 (Or.inr h1) (Or.inr h2) (Or.inl h3)
      have hfirst := h.1
      omega
    · have hL3 : L = 3 := by omega
      have hm := growing_width_three_mirror q L hL3 hG
      omega


private theorem second_nongrowing_profile
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 4 ≤ L)
    (hNG : carry q L = 0)
    (h0 : nextColumns q L 0 = 5) (h1 : nextColumns q L 1 = 7)
    (h2 : nextColumns q L 2 = 4)
    (h3 : nextColumns q L 3 = 9 ∨ nextColumns q L 3 = 14) :
    q 0 = 2 ∧ q 1 = 13 ∧ q 2 = 11 ∧ (q 3 = 14 ∨ q 3 = 16) := by
  have hl0 : carry q 0 = 0 := rfl
  have hLow1Bound : carry q 1 ≤ 1 :=
    carry_bounded q L hq.2.2.1 1 (by omega)
  have hLow2Bound : carry q 2 ≤ 1 :=
    carry_bounded q L hq.2.2.1 2 (by omega)
  have hLow3Bound : carry q 3 ≤ 1 :=
    carry_bounded q L hq.2.2.1 3 (by omega)
  have hLow4Bound : carry q 4 ≤ 1 :=
    carry_bounded q L hq.2.2.1 4 (by omega)
  have ix1 : L-1-1 = L-2 := by omega
  have ix2 : L-1-2 = L-3 := by omega
  have ix3 : L-1-3 = L-4 := by omega
  obtain ⟨hb0, hh1, ht0, he0⟩ := actual_nongrowing_cell q L 0 hq (by omega) hNG
  obtain ⟨hb1, hh2, ht1, he1⟩ := actual_nongrowing_cell q L 1 hq (by omega) hNG
  obtain ⟨hb2, hh3, ht2, he2⟩ := actual_nongrowing_cell q L 2 hq (by omega) hNG
  obtain ⟨hb3, hh4, ht3, he3⟩ := actual_nongrowing_cell q L 3 hq (by omega) hNG
  simp only [Nat.sub_zero] at hh1 ht0 he0
  simp only [ix1] at hh2 ht1 he1
  simp only [ix2] at hh3 ht2 he2
  simp only [ix3] at hh4 ht3 he3
  rw [hNG] at ht0
  rw [hl0, Nat.add_zero, h0] at he0
  rw [h1] at he1
  rw [h2] at he2
  have hl1eq : carry q 1 = (q 0 + carry q 0) / 10 := rfl
  have hl2eq : carry q 2 = (q 1 + carry q 1) / 10 := rfl
  have hl3eq : carry q 3 = (q 2 + carry q 2) / 10 := rfl
  have hl4eq : carry q 4 = (q 3 + carry q 3) / 10 := rfl
  have hq0 : q 0 = 2 := by omega
  have hh1eq : carry q (L-1) = 1 := by omega
  have hl1 : carry q 1 = 0 := by omega
  rw [hl1] at he1 hl2eq
  have hq1 : q 1 = 13 := by omega
  have hh2eq : carry q (L-2) = 1 := by omega
  have hl2 : carry q 2 = 1 := by omega
  rw [hl2] at he2 hl3eq
  have hq2 : q 2 = 11 := by omega
  have hh3eq : carry q (L-3) = 1 := by omega
  have hl3 : carry q 3 = 1 := by omega
  rw [hl3] at he3 hl4eq
  have hq3 : q 3 = 14 ∨ q 3 = 16 := by
    rcases h3 with hnine | hfourteen
    · left
      omega
    · right
      omega
  exact ⟨hq0, hq1, hq2, hq3⟩

private theorem third_nongrowing_profile
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 4 ≤ L)
    (hNG : carry q L = 0)
    (h0 : nextColumns q L 0 = 2) (h1 : nextColumns q L 1 = 13)
    (h2 : nextColumns q L 2 = 11)
    (h3 : nextColumns q L 3 = 14 ∨ nextColumns q L 3 = 16) :
    q 0 = 1 ∧ q 1 = 6 ∧ q 2 = 15 ∧ (q 3 = 16 ∨ q 3 = 17) := by
  have hl0 : carry q 0 = 0 := rfl
  have hLow1Bound : carry q 1 ≤ 1 :=
    carry_bounded q L hq.2.2.1 1 (by omega)
  have hLow2Bound : carry q 2 ≤ 1 :=
    carry_bounded q L hq.2.2.1 2 (by omega)
  have hLow3Bound : carry q 3 ≤ 1 :=
    carry_bounded q L hq.2.2.1 3 (by omega)
  have hLow4Bound : carry q 4 ≤ 1 :=
    carry_bounded q L hq.2.2.1 4 (by omega)
  have ix1 : L-1-1 = L-2 := by omega
  have ix2 : L-1-2 = L-3 := by omega
  have ix3 : L-1-3 = L-4 := by omega
  obtain ⟨hb0, hh1, ht0, he0⟩ := actual_nongrowing_cell q L 0 hq (by omega) hNG
  obtain ⟨hb1, hh2, ht1, he1⟩ := actual_nongrowing_cell q L 1 hq (by omega) hNG
  obtain ⟨hb2, hh3, ht2, he2⟩ := actual_nongrowing_cell q L 2 hq (by omega) hNG
  obtain ⟨hb3, hh4, ht3, he3⟩ := actual_nongrowing_cell q L 3 hq (by omega) hNG
  simp only [Nat.sub_zero] at hh1 ht0 he0
  simp only [ix1] at hh2 ht1 he1
  simp only [ix2] at hh3 ht2 he2
  simp only [ix3] at hh4 ht3 he3
  rw [hNG] at ht0
  rw [hl0, Nat.add_zero, h0] at he0
  rw [h1] at he1
  rw [h2] at he2
  have hl1eq : carry q 1 = (q 0 + carry q 0) / 10 := rfl
  have hl2eq : carry q 2 = (q 1 + carry q 1) / 10 := rfl
  have hl3eq : carry q 3 = (q 2 + carry q 2) / 10 := rfl
  have hl4eq : carry q 4 = (q 3 + carry q 3) / 10 := rfl
  have hq0 : q 0 = 1 := by omega
  have hh1eq : carry q (L-1) = 0 := by omega
  have hl1 : carry q 1 = 0 := by omega
  rw [hl1] at he1 hl2eq
  have hq1 : q 1 = 6 := by omega
  have hh2eq : carry q (L-2) = 1 := by omega
  have hl2 : carry q 2 = 0 := by omega
  rw [hl2] at he2 hl3eq
  have hq2 : q 2 = 15 := by omega
  have hh3eq : carry q (L-3) = 1 := by omega
  have hl3 : carry q 3 = 1 := by omega
  rw [hl3] at he3 hl4eq
  have hq3 : q 3 = 16 ∨ q 3 = 17 := by
    rcases h3 with hfourteen | hsixteen
    · left
      omega
    · right
      omega
  exact ⟨hq0, hq1, hq2, hq3⟩


private theorem growing_two_thirteen_impossible
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 2 ≤ L)
    (hG : carry q L = 1)
    (h0 : nextColumns q L 0 = 2)
    (h1 : nextColumns q L 1 = 13) : False := by
  have hl0 : carry q 0 = 0 := rfl
  have hLow1Bound : carry q 1 ≤ 1 :=
    carry_bounded q L hq.2.2.1 1 (by omega)
  have hLow2Bound : carry q 2 ≤ 1 :=
    carry_bounded q L hq.2.2.1 2 (by omega)
  have hh0 := carry_bounded q L hq.2.2.1 1 (by omega)
  have he0 := next_column_overflow_outer q L hq.1 hG
  rw [h0] at he0
  obtain ⟨hb0, hh1, ht0⟩ := actual_column_bounds q L 0 hq (by omega)
  simp only [Nat.sub_zero] at hh1 ht0
  rw [hG] at ht0
  have hl1eq : carry q 1 = (q 0 + carry q 0) / 10 := rfl
  have ix1 : L-1-1 = L-2 := by omega
  obtain ⟨hb1, hh2, ht1⟩ := actual_column_bounds q L 1 hq (by omega)
  simp only [ix1] at hh2 ht1
  have ge1 := growing_successor_emission q L 0 hq (by omega) hG
  change nextColumns q L 1 =
    (q 1 + carry q 1) % 10 + (q 0 + carry q (L-1)) % 10 at ge1
  have hl2eq : carry q 2 = (q 1 + carry q 1) / 10 := rfl
  rw [h1] at ge1
  have hq0 : q 0 = 11 := by omega
  rw [hq0] at ge1
  omega

private theorem third_all_clock_profile
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q)
    (hW : 4 ≤ nextWidth q L)
    (h0 : nextColumns q L 0 = 2) (h1 : nextColumns q L 1 = 13)
    (h2 : nextColumns q L 2 = 11)
    (h3 : nextColumns q L 3 = 14 ∨ nextColumns q L 3 = 16) :
    carry q L = 0 ∧ q 0 = 1 ∧ q 1 = 6 ∧ q 2 = 15 ∧
      (q 3 = 16 ∨ q 3 = 17) := by
  have hb := carry_bounded q L hq.2.2.1 L (Nat.le_refl L)
  have hc : carry q L = 0 ∨ carry q L = 1 := by omega
  rcases hc with hNG | hG
  · have hL : 4 ≤ L := by simpa [nextWidth, hNG] using hW
    exact ⟨hNG, third_nongrowing_profile q L hq hL hNG h0 h1 h2 h3⟩
  · have hWL : 4 ≤ L+1 := by
      simpa only [nextWidth, hG, Nat.one_ne_zero, if_false] using hW
    exact False.elim (growing_two_thirteen_impossible q L hq (by omega) hG h0 h1)

private theorem growing_one_six_fifteen_large_fourth_impossible
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 4 ≤ L)
    (hG : carry q L = 1)
    (h0 : nextColumns q L 0 = 1) (h1 : nextColumns q L 1 = 6)
    (h2 : nextColumns q L 2 = 15) (h3 : 16 ≤ nextColumns q L 3) :
    False := by
  have hl0 : carry q 0 = 0 := rfl
  have hLow1Bound : carry q 1 ≤ 1 :=
    carry_bounded q L hq.2.2.1 1 (by omega)
  have hLow2Bound : carry q 2 ≤ 1 :=
    carry_bounded q L hq.2.2.1 2 (by omega)
  have hLow3Bound : carry q 3 ≤ 1 :=
    carry_bounded q L hq.2.2.1 3 (by omega)
  have hLow4Bound : carry q 4 ≤ 1 :=
    carry_bounded q L hq.2.2.1 4 (by omega)
  have he0 := next_column_overflow_outer q L hq.1 hG
  rw [h0] at he0
  obtain ⟨hb0, hh1, ht0⟩ := actual_column_bounds q L 0 hq (by omega)
  simp only [Nat.sub_zero] at hh1 ht0
  rw [hG] at ht0
  have hl1eq : carry q 1 = (q 0 + carry q 0) / 10 := rfl
  have ix1 : L-1-1 = L-2 := by omega
  obtain ⟨hb1, hh2, ht1⟩ := actual_column_bounds q L 1 hq (by omega)
  simp only [ix1] at hh2 ht1
  have ge1 := growing_successor_emission q L 0 hq (by omega) hG
  change nextColumns q L 1 =
    (q 1 + carry q 1) % 10 + (q 0 + carry q (L-1)) % 10 at ge1
  have hl2eq : carry q 2 = (q 1 + carry q 1) / 10 := rfl
  have ix2 : L-1-2 = L-3 := by omega
  obtain ⟨hb2, hh3, ht2⟩ := actual_column_bounds q L 2 hq (by omega)
  simp only [ix2] at hh3 ht2
  have ge2 := growing_successor_emission q L 1 hq (by omega) hG
  change nextColumns q L 2 =
    (q 2 + carry q 2) % 10 + (q 1 + carry q (L-2)) % 10 at ge2
  have hl3eq : carry q 3 = (q 2 + carry q 2) / 10 := rfl
  have ix3 : L-1-3 = L-4 := by omega
  obtain ⟨hb3, hh4, ht3⟩ := actual_column_bounds q L 3 hq (by omega)
  simp only [ix3] at hh4 ht3
  have ge3 := growing_successor_emission q L 2 hq (by omega) hG
  change nextColumns q L 3 =
    (q 3 + carry q 3) % 10 + (q 2 + carry q (L-3)) % 10 at ge3
  have hl4eq : carry q 4 = (q 3 + carry q 3) / 10 := rfl
  rw [h1] at ge1
  rw [h2] at ge2
  have hq0 : q 0 = 10 := by omega
  have hl1 : carry q 1 = 1 := by omega
  simp only [hq0, hl1] at ge1 hl2eq
  have hq1 : q 1 = 5 ∨ q 1 = 14 := by
    have hcut : carry q (L-1) = 0 ∨ carry q (L-1) = 1 := by omega
    rcases hcut with hcut | hcut <;>
      simp only [hcut] at ge1 ht1 <;> omega
  rcases hq1 with hfive | hfourteen
  · have hh1eq : carry q (L-1) = 0 := by omega
    have hl2 : carry q 2 = 0 := by omega
    simp only [hfive, hl2] at ge2 hl3eq
    have hq2 : q 2 = 9 := by omega
    have hh2eq : carry q (L-2) = 1 := by omega
    have hh3eq : carry q (L-3) = 1 := by omega
    have hl3 : carry q 3 = 0 := by omega
    simp only [hq2, hl3] at ge3 hl4eq
    omega
  · have hl2 : carry q 2 = 1 := by omega
    simp only [hfourteen, hl2] at ge2 hl3eq
    omega

private theorem fourth_all_clock_impossible
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q)
    (hW : 4 ≤ nextWidth q L)
    (h0 : nextColumns q L 0 = 1) (h1 : nextColumns q L 1 = 6)
    (h2 : nextColumns q L 2 = 15)
    (h3 : nextColumns q L 3 = 16 ∨ nextColumns q L 3 = 17) :
    False := by
  have hb := carry_bounded q L hq.2.2.1 L (Nat.le_refl L)
  have hc : carry q L = 0 ∨ carry q L = 1 := by omega
  rcases hc with hNG | hG
  · have hl0 : carry q 0 = 0 := rfl
    have hpos := hq.2.1
    obtain ⟨hb0, hh1, ht0, he0⟩ :=
      actual_nongrowing_cell q L 0 hq hq.1 hNG
    simp only [Nat.sub_zero] at hh1 ht0 he0
    rw [hNG] at ht0
    rw [hl0, Nat.add_zero, h0] at he0
    omega
  · have hWL : 4 ≤ L+1 := by
      simpa only [nextWidth, hG, Nat.one_ne_zero, if_false] using hW
    have hlast : 16 ≤ nextColumns q L 3 := by rcases h3 with h16 | h17 <;> omega
    by_cases hL : 4 ≤ L
    · exact growing_one_six_fifteen_large_fourth_impossible
        q L hq hL hG h0 h1 h2 hlast
    · have hL3 : L = 3 := by omega
      have hm := growing_width_three_mirror q L hL3 hG
      omega


private theorem second_growing_profile
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 4 ≤ L)
    (hG : carry q L = 1)
    (h0 : nextColumns q L 0 = 5) (h1 : nextColumns q L 1 = 7)
    (h2 : nextColumns q L 2 = 4)
    (h3 : nextColumns q L 3 = 9 ∨ nextColumns q L 3 = 14) :
    nextColumns q L 3 = 9 ∧ GrowingProfile q L := by
  have hl0 : carry q 0 = 0 := rfl
  have hLow1Bound : carry q 1 ≤ 1 :=
    carry_bounded q L hq.2.2.1 1 (by omega)
  have hLow2Bound : carry q 2 ≤ 1 :=
    carry_bounded q L hq.2.2.1 2 (by omega)
  have hLow3Bound : carry q 3 ≤ 1 :=
    carry_bounded q L hq.2.2.1 3 (by omega)
  have hLow4Bound : carry q 4 ≤ 1 :=
    carry_bounded q L hq.2.2.1 4 (by omega)
  have he0 := next_column_overflow_outer q L hq.1 hG
  rw [h0] at he0
  obtain ⟨hb0, hh1, ht0⟩ := actual_column_bounds q L 0 hq (by omega)
  simp only [Nat.sub_zero] at hh1 ht0
  rw [hG] at ht0
  have hl1eq : carry q 1 = (q 0 + carry q 0) / 10 := rfl
  have ix1 : L-1-1 = L-2 := by omega
  obtain ⟨hb1, hh2, ht1⟩ := actual_column_bounds q L 1 hq (by omega)
  simp only [ix1] at hh2 ht1
  have ge1 := growing_successor_emission q L 0 hq (by omega) hG
  change nextColumns q L 1 =
    (q 1 + carry q 1) % 10 + (q 0 + carry q (L-1)) % 10 at ge1
  have hl2eq : carry q 2 = (q 1 + carry q 1) / 10 := rfl
  have ix2 : L-1-2 = L-3 := by omega
  obtain ⟨hb2, hh3, ht2⟩ := actual_column_bounds q L 2 hq (by omega)
  simp only [ix2] at hh3 ht2
  have ge2 := growing_successor_emission q L 1 hq (by omega) hG
  change nextColumns q L 2 =
    (q 2 + carry q 2) % 10 + (q 1 + carry q (L-2)) % 10 at ge2
  have hl3eq : carry q 3 = (q 2 + carry q 2) / 10 := rfl
  have ix3 : L-1-3 = L-4 := by omega
  obtain ⟨hb3, hh4, ht3⟩ := actual_column_bounds q L 3 hq (by omega)
  simp only [ix3] at hh4 ht3
  have ge3 := growing_successor_emission q L 2 hq (by omega) hG
  change nextColumns q L 3 =
    (q 3 + carry q 3) % 10 + (q 2 + carry q (L-3)) % 10 at ge3
  have hl4eq : carry q 4 = (q 3 + carry q 3) / 10 := rfl
  rw [h1] at ge1
  rw [h2] at ge2
  have hq0 : q 0 = 14 := by omega
  have hl1 : carry q 1 = 1 := by omega
  simp only [hq0, hl1] at ge1 hl2eq
  have hq1 : q 1 = 2 ∨ q 1 = 11 := by
    have hcut : carry q (L-1) = 0 ∨ carry q (L-1) = 1 := by omega
    rcases hcut with hcut | hcut <;>
      simp only [hcut] at ge1 ht1 <;> omega
  have hp1 :
      (q 1 = 2 ∧ carry q 2 = 0 ∧ carry q (L-1) = 0) ∨
      (q 1 = 11 ∧ carry q 2 = 1 ∧ carry q (L-1) = 1) := by
    rcases hq1 with htwo | heleven
    · exact Or.inl ⟨htwo, by omega, by omega⟩
    · exact Or.inr ⟨heleven, by omega, by omega⟩
  have hq2 : q 2 = 2 ∨ q 2 = 11 := by
    have hcut : carry q (L-2) = 0 ∨ carry q (L-2) = 1 := by omega
    rcases hp1 with ⟨hfirst, hlow, href⟩ | ⟨hfirst, hlow, href⟩ <;>
      rcases hcut with hcut | hcut <;>
      simp only [hfirst, hlow, hcut] at ge2 hl3eq ht2 <;> omega
  have hp2 :
      (q 2 = 2 ∧ carry q 3 = 0 ∧ carry q (L-2) = 0) ∨
      (q 2 = 11 ∧ carry q 3 = 1 ∧ carry q (L-2) = 1) := by
    rcases hq2 with htwo | heleven
    · exact Or.inl ⟨htwo, by rcases hp1 with ⟨hfirst, hlow, href⟩ | ⟨hfirst, hlow, href⟩ <;> simp only [htwo, hlow] at hl3eq <;> omega, by omega⟩
    · exact Or.inr ⟨heleven, by rcases hp1 with ⟨hfirst, hlow, href⟩ | ⟨hfirst, hlow, href⟩ <;> simp only [heleven, hlow] at hl3eq <;> omega, by omega⟩
  have hlastBound : nextColumns q L 3 ≤ 12 := by
    rcases hq2 with htwo | heleven <;> omega
  have hlast : nextColumns q L 3 = 9 := by
    rcases h3 with hnine | hfourteen
    · exact hnine
    · omega
  rw [hlast] at ge3
  have hq3 : q 3 = 7 ∨ q 3 = 16 := by
    have hcut : carry q (L-3) = 0 ∨ carry q (L-3) = 1 := by omega
    rcases hp2 with ⟨hfirst, hlow, href⟩ | ⟨hfirst, hlow, href⟩ <;>
      rcases hcut with hcut | hcut <;>
      simp only [hfirst, hlow, hcut] at ge3 hl4eq ht3 <;> omega
  have hp3 :
      (q 3 = 7 ∧ carry q 4 = 0 ∧ carry q (L-3) = 0) ∨
      (q 3 = 16 ∧ carry q 4 = 1 ∧ carry q (L-3) = 1) := by
    rcases hq3 with hseven | hsixteen
    · exact Or.inl ⟨hseven, by rcases hp2 with ⟨hfirst, hlow, href⟩ | ⟨hfirst, hlow, href⟩ <;> simp only [hseven, hlow] at hl4eq <;> omega, by omega⟩
    · exact Or.inr ⟨hsixteen, by rcases hp2 with ⟨hfirst, hlow, href⟩ | ⟨hfirst, hlow, href⟩ <;> simp only [hsixteen, hlow] at hl4eq <;> omega, by omega⟩
  exact ⟨hlast, hL, hq0, hl1, hp1, hp2, hp3⟩


/-- Four SAME incoming rows force a growing second-nearest edge.
The supplied widths and full finite joins are retained; no age is hidden. -/
theorem four_incoming_ten_fourteen_nine_nine_return
    (v c b a : Nat → Nat) (V C B A : Nat)
    (hv : Admissible V v) (hc : Admissible C c)
    (hb : Admissible B b) (ha : Admissible A a)
    (hVC : nextWidth v V = C)
    (hvc : ∀ i, i < C → nextColumns v V i = c i)
    (hCB : nextWidth c C = B)
    (hcb : ∀ i, i < B → nextColumns c C i = b i)
    (hBA : nextWidth b B = A)
    (hba : ∀ i, i < A → nextColumns b B i = a i)
    (hW : 4 ≤ nextWidth a A)
    (h0 : nextColumns a A 0 = 10)
    (h1 : nextColumns a A 1 = 14)
    (h2 : nextColumns a A 2 = 9)
    (h3 : nextColumns a A 3 = 9) :
    FourIncomingReturn b a B A := by
  obtain ⟨haNG, hAP⟩ := first_all_clock_profile a A ha hW h0 h1 h2 h3
  have hA : 4 ≤ A := by simpa [nextWidth, haNG] using hW
  have hAcopy := hAP
  rcases hAcopy with ⟨ha0, ha1, ha2, _, _, _, _, _, _, _, haTail⟩
  have hb3out : nextColumns b B 3 = 9 ∨ nextColumns b B 3 = 14 := by
    rw [hba 3 (by omega)]
    rcases haTail with ⟨hnine, _⟩ | ⟨hfourteen, _⟩
    · exact Or.inl hnine
    · exact Or.inr hfourteen
  have hb0out := (hba 0 (by omega)).trans ha0
  have hb1out := (hba 1 (by omega)).trans ha1
  have hb2out := (hba 2 (by omega)).trans ha2
  have hbound := carry_bounded b B hb.2.2.1 B (Nat.le_refl B)
  have hclock : carry b B = 0 ∨ carry b B = 1 := by omega
  have hbG : carry b B = 1 := by
    rcases hclock with hbNG | hbG
    · have hBwidth : B = A := by simpa [nextWidth, hbNG] using hBA
      have hB : 4 ≤ B := by omega
      obtain ⟨hb0, hb1, hb2, hb3⟩ := second_nongrowing_profile
        b B hb hB hbNG hb0out hb1out hb2out hb3out
      have hc3out : nextColumns c C 3 = 14 ∨ nextColumns c C 3 = 16 := by
        simpa only [hcb 3 (by omega)] using hb3
      obtain ⟨hcNG, hc0, hc1, hc2, hc3⟩ := third_all_clock_profile
        c C hc (by omega)
        ((hcb 0 (by omega)).trans hb0)
        ((hcb 1 (by omega)).trans hb1)
        ((hcb 2 (by omega)).trans hb2) hc3out
      have hCwidth : C = B := by simpa [nextWidth, hcNG] using hCB
      have hC : 4 ≤ C := by omega
      have hv3out : nextColumns v V 3 = 16 ∨ nextColumns v V 3 = 17 := by
        simpa only [hvc 3 (by omega)] using hc3
      exact False.elim (fourth_all_clock_impossible v V hv (by omega)
        ((hvc 0 (by omega)).trans hc0)
        ((hvc 1 (by omega)).trans hc1)
        ((hvc 2 (by omega)).trans hc2) hv3out)
    · exact hbG
  have hBwidth : B+1 = A := by
    simpa only [nextWidth, hbG, Nat.one_ne_zero, if_false] using hBA
  have hB : 4 ≤ B := by
    by_cases hlarge : 4 ≤ B
    · exact hlarge
    · have hB3 : B = 3 := by omega
      have hm := growing_width_three_mirror b B hB3 hbG
      rcases hb3out with h9 | h14 <;> omega
  obtain ⟨hbLast, hBP⟩ := second_growing_profile
    b B hb hB hbG hb0out hb1out hb2out hb3out
  have ha3 : a 3 = 9 := (hba 3 (by omega)).symm.trans hbLast
  exact ⟨haNG, hbG, hBwidth, hAP, ha3, hBP⟩

#print axioms four_incoming_ten_fourteen_nine_nine_return

end P196.Actual196NongrowthAdjacency.ZeroGapTenFourteenNineNineIncomingReturn
