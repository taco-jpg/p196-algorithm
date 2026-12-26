import P196.Actual196NongrowthAdjacency.ZeroGapOuterTenIncomingPrefixes
import P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth

/-!
SOURCE_ONLY_NATIVE_PENDING.

Four SAME incoming transitions into the paired prefix10/5/0/18 are impossible.
Every row, actual carry, width and finite join remains explicit.
The two existing growing exclusions are invoked through their public endpoints.
The last growing case preserves both reflected-cut alternatives before contradiction.
No ancestor existence, actual196 occurrence, or stronger width premise is assumed.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapTenFiveZeroEighteenFourIncoming

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapOuterTenIncomingPrefixes
open P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def FirstProfile (q : Nat → Nat) (L : Nat) : Prop :=
  q 0 = 5 ∧ q 1 = 2 ∧ q 2 = 10 ∧ q 3 = 8 ∧
  carry q 1 = 0 ∧ carry q 2 = 0 ∧ carry q 3 = 1 ∧ carry q 4 = 0 ∧
  carry q (L-1) = 0 ∧ carry q (L-2) = 1 ∧ carry q (L-3) = 0 ∧ carry q (L-4) = 1

def SecondProfile (q : Nat → Nat) (L : Nat) : Prop :=
  q 0 = 2 ∧ q 1 = 11 ∧ q 2 = 4 ∧ q 3 = 14 ∧
  carry q 1 = 0 ∧ carry q 2 = 1 ∧ carry q 3 = 0 ∧ carry q 4 = 1 ∧
  carry q (L-1) = 1 ∧ carry q (L-2) = 0 ∧ carry q (L-3) = 1 ∧ carry q (L-4) = 0

def ThirdProfile (q : Nat → Nat) (L : Nat) : Prop :=
  q 0 = 1 ∧ q 1 = 5 ∧ q 2 = 12 ∧ q 3 = 6 ∧
  carry q 1 = 0 ∧ carry q 2 = 0 ∧ carry q 3 = 1 ∧ carry q 4 = 0 ∧
  carry q (L-1) = 0 ∧ carry q (L-2) = 1 ∧ carry q (L-3) = 0 ∧ carry q (L-4) = 1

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
    (h0 : nextColumns q L 0 = 10)
    (h1 : nextColumns q L 1 = 5)
    (h2 : nextColumns q L 2 = 0)
    (h3 : nextColumns q L 3 = 18) :
    FirstProfile q L := by
  have hl0 : carry q 0 = 0 := rfl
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
  rw [h3] at he3
  have hl1eq : carry q 1 = (q 0 + carry q 0) / 10 := rfl
  have hl2eq : carry q 2 = (q 1 + carry q 1) / 10 := rfl
  have hl3eq : carry q 3 = (q 2 + carry q 2) / 10 := rfl
  have hl4eq : carry q 4 = (q 3 + carry q 3) / 10 := rfl
  have hq0 : q 0 = 5 := by omega
  have hh1eq : carry q (L-1) = 0 := by omega
  have hl1 : carry q 1 = 0 := by omega
  have hq1 : q 1 = 2 := by omega
  have hh2eq : carry q (L-2) = 1 := by omega
  have hl2 : carry q 2 = 0 := by omega
  have hq2 : q 2 = 10 := by omega
  have hh3eq : carry q (L-3) = 0 := by omega
  have hl3 : carry q 3 = 1 := by omega
  have hq3 : q 3 = 8 := by omega
  have hh4eq : carry q (L-4) = 1 := by omega
  have hl4 : carry q 4 = 0 := by omega
  exact ⟨hq0, hq1, hq2, hq3, hl1, hl2, hl3, hl4,
    hh1eq, hh2eq, hh3eq, hh4eq⟩

private theorem second_nongrowing_profile
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 4 ≤ L)
    (hNG : carry q L = 0)
    (h0 : nextColumns q L 0 = 5)
    (h1 : nextColumns q L 1 = 2)
    (h2 : nextColumns q L 2 = 10)
    (h3 : nextColumns q L 3 = 8) :
    SecondProfile q L := by
  have hl0 : carry q 0 = 0 := rfl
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
  rw [h3] at he3
  have hl1eq : carry q 1 = (q 0 + carry q 0) / 10 := rfl
  have hl2eq : carry q 2 = (q 1 + carry q 1) / 10 := rfl
  have hl3eq : carry q 3 = (q 2 + carry q 2) / 10 := rfl
  have hl4eq : carry q 4 = (q 3 + carry q 3) / 10 := rfl
  have hq0 : q 0 = 2 := by omega
  have hh1eq : carry q (L-1) = 1 := by omega
  have hl1 : carry q 1 = 0 := by omega
  have hq1 : q 1 = 11 := by omega
  have hh2eq : carry q (L-2) = 0 := by omega
  have hl2 : carry q 2 = 1 := by omega
  have hq2 : q 2 = 4 := by omega
  have hh3eq : carry q (L-3) = 1 := by omega
  have hl3 : carry q 3 = 0 := by omega
  have hq3 : q 3 = 14 := by omega
  have hh4eq : carry q (L-4) = 0 := by omega
  have hl4 : carry q 4 = 1 := by omega
  exact ⟨hq0, hq1, hq2, hq3, hl1, hl2, hl3, hl4,
    hh1eq, hh2eq, hh3eq, hh4eq⟩

private theorem third_nongrowing_profile
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 4 ≤ L)
    (hNG : carry q L = 0)
    (h0 : nextColumns q L 0 = 2)
    (h1 : nextColumns q L 1 = 11)
    (h2 : nextColumns q L 2 = 4)
    (h3 : nextColumns q L 3 = 14) :
    ThirdProfile q L := by
  have hl0 : carry q 0 = 0 := rfl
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
  rw [h3] at he3
  have hl1eq : carry q 1 = (q 0 + carry q 0) / 10 := rfl
  have hl2eq : carry q 2 = (q 1 + carry q 1) / 10 := rfl
  have hl3eq : carry q 3 = (q 2 + carry q 2) / 10 := rfl
  have hl4eq : carry q 4 = (q 3 + carry q 3) / 10 := rfl
  have hq0 : q 0 = 1 := by omega
  have hh1eq : carry q (L-1) = 0 := by omega
  have hl1 : carry q 1 = 0 := by omega
  have hq1 : q 1 = 5 := by omega
  have hh2eq : carry q (L-2) = 1 := by omega
  have hl2 : carry q 2 = 0 := by omega
  have hq2 : q 2 = 12 := by omega
  have hh3eq : carry q (L-3) = 0 := by omega
  have hl3 : carry q 3 = 1 := by omega
  have hq3 : q 3 = 6 := by omega
  have hh4eq : carry q (L-4) = 1 := by omega
  have hl4 : carry q 4 = 0 := by omega
  exact ⟨hq0, hq1, hq2, hq3, hl1, hl2, hl3, hl4,
    hh1eq, hh2eq, hh3eq, hh4eq⟩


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

private theorem growing_one_five_twelve_six_impossible
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 4 ≤ L)
    (hG : carry q L = 1)
    (h0 : nextColumns q L 0 = 1)
    (h1 : nextColumns q L 1 = 5)
    (h2 : nextColumns q L 2 = 12)
    (h3 : nextColumns q L 3 = 6) : False := by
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
  rw [h3] at ge3
  rcases hq2 with height | hseventeen
  · rw [height] at ge3
    omega
  · rw [hseventeen] at ge3
    omega

private theorem first_all_clock_profile
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q)
    (hW : 4 ≤ nextWidth q L)
    (h0 : nextColumns q L 0 = 10)
    (h1 : nextColumns q L 1 = 5)
    (h2 : nextColumns q L 2 = 0)
    (h3 : nextColumns q L 3 = 18) :
    carry q L = 0 ∧ FirstProfile q L := by
  have hb := carry_bounded q L hq.2.2.1 L (Nat.le_refl L)
  have hc : carry q L = 0 ∨ carry q L = 1 := by omega
  rcases hc with hNG | hG
  · have hL : 4 ≤ L := by simpa [nextWidth, hNG] using hW
    exact ⟨hNG, first_nongrowing_profile q L hq hL hNG h0 h1 h2 h3⟩
  · have hWL : 4 ≤ L+1 := by
      simpa only [nextWidth, hG, Nat.one_ne_zero, if_false] using hW
    exact False.elim (growing_ten_five_zero_impossible q L hq (by omega) hG h0 h1 h2)

private theorem second_all_clock_profile
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q)
    (hW : 4 ≤ nextWidth q L)
    (h0 : nextColumns q L 0 = 5)
    (h1 : nextColumns q L 1 = 2)
    (h2 : nextColumns q L 2 = 10)
    (h3 : nextColumns q L 3 = 8) :
    carry q L = 0 ∧ SecondProfile q L := by
  have hb := carry_bounded q L hq.2.2.1 L (Nat.le_refl L)
  have hc : carry q L = 0 ∨ carry q L = 1 := by omega
  rcases hc with hNG | hG
  · have hL : 4 ≤ L := by simpa [nextWidth, hNG] using hW
    exact ⟨hNG, second_nongrowing_profile q L hq hL hNG h0 h1 h2 h3⟩
  · have hWL : 4 ≤ L+1 := by
      simpa only [nextWidth, hG, Nat.one_ne_zero, if_false] using hW
    exact False.elim (growing_five_two_impossible q L hq (by omega) hG h0 h1)

private theorem third_all_clock_profile
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q)
    (hW : 4 ≤ nextWidth q L)
    (h0 : nextColumns q L 0 = 2)
    (h1 : nextColumns q L 1 = 11)
    (h2 : nextColumns q L 2 = 4)
    (h3 : nextColumns q L 3 = 14) :
    carry q L = 0 ∧ ThirdProfile q L := by
  have hb := carry_bounded q L hq.2.2.1 L (Nat.le_refl L)
  have hc : carry q L = 0 ∨ carry q L = 1 := by omega
  rcases hc with hNG | hG
  · have hL : 4 ≤ L := by simpa [nextWidth, hNG] using hW
    exact ⟨hNG, third_nongrowing_profile q L hq hL hNG h0 h1 h2 h3⟩
  · have hWL : 4 ≤ L+1 := by
      simpa only [nextWidth, hG, Nat.one_ne_zero, if_false] using hW
    exact False.elim (growing_two_eleven_four_impossible q L hq (by omega) hG h0 h1 h2)

private theorem fourth_all_clock_impossible
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q)
    (hW : 4 ≤ nextWidth q L)
    (h0 : nextColumns q L 0 = 1)
    (h1 : nextColumns q L 1 = 5)
    (h2 : nextColumns q L 2 = 12)
    (h3 : nextColumns q L 3 = 6) : False := by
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
    by_cases hL : 4 ≤ L
    · exact growing_one_five_twelve_six_impossible q L hq hL hG h0 h1 h2 h3
    · have hL3 : L = 3 := by omega
      have hm := growing_width_three_mirror q L hL3 hG
      omega

/-- Four genuine SAME incoming edges exclude the paired prefix10/5/0/18.
All clocks are derived; the target width is the sole width lower bound. -/
theorem four_incoming_ten_five_zero_eighteen_impossible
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
    (h1 : nextColumns a A 1 = 5)
    (h2 : nextColumns a A 2 = 0)
    (h3 : nextColumns a A 3 = 18) : False := by
  obtain ⟨haNG, hap⟩ := first_all_clock_profile a A ha hW h0 h1 h2 h3
  have hA : 4 ≤ A := by simpa [nextWidth, haNG] using hW
  rcases hap with ⟨a0, a1, a2, a3, al1, al2, al3, al4, ah1, ah2, ah3, ah4⟩
  have hbW : 4 ≤ nextWidth b B := by rw [hBA]; exact hA
  have hb0 : nextColumns b B 0 = 5 := (hba 0 (by omega)).trans a0
  have hb1 : nextColumns b B 1 = 2 := (hba 1 (by omega)).trans a1
  have hb2 : nextColumns b B 2 = 10 := (hba 2 (by omega)).trans a2
  have hb3 : nextColumns b B 3 = 8 := (hba 3 (by omega)).trans a3
  obtain ⟨hbNG, hbp⟩ := second_all_clock_profile b B hb hbW hb0 hb1 hb2 hb3
  have hB : 4 ≤ B := by simpa [nextWidth, hbNG] using hbW
  rcases hbp with ⟨b0, b1, b2, b3, bl1, bl2, bl3, bl4, bh1, bh2, bh3, bh4⟩
  have hcW : 4 ≤ nextWidth c C := by rw [hCB]; exact hB
  have hc0 : nextColumns c C 0 = 2 := (hcb 0 (by omega)).trans b0
  have hc1 : nextColumns c C 1 = 11 := (hcb 1 (by omega)).trans b1
  have hc2 : nextColumns c C 2 = 4 := (hcb 2 (by omega)).trans b2
  have hc3 : nextColumns c C 3 = 14 := (hcb 3 (by omega)).trans b3
  obtain ⟨hcNG, hcp⟩ := third_all_clock_profile c C hc hcW hc0 hc1 hc2 hc3
  have hC : 4 ≤ C := by simpa [nextWidth, hcNG] using hcW
  rcases hcp with ⟨c0, c1, c2, c3, cl1, cl2, cl3, cl4, ch1, ch2, ch3, ch4⟩
  have hvW : 4 ≤ nextWidth v V := by rw [hVC]; exact hC
  have hv0 : nextColumns v V 0 = 1 := (hvc 0 (by omega)).trans c0
  have hv1 : nextColumns v V 1 = 5 := (hvc 1 (by omega)).trans c1
  have hv2 : nextColumns v V 2 = 12 := (hvc 2 (by omega)).trans c2
  have hv3 : nextColumns v V 3 = 6 := (hvc 3 (by omega)).trans c3
  exact fourth_all_clock_impossible v V hv hvW hv0 hv1 hv2 hv3

#print axioms four_incoming_ten_five_zero_eighteen_impossible

end P196.Actual196NongrowthAdjacency.ZeroGapTenFiveZeroEighteenFourIncoming
