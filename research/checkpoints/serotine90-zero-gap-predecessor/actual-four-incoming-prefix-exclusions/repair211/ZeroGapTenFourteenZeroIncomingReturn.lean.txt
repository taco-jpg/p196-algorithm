import P196.Actual196NongrowthAdjacency.ZeroGapOuterTenIncomingPrefixes

/-!
SOURCE_ONLY_NATIVE_PENDING.

Exact bounded ancestry of the paired prefixes 10,14,0,9 and 10,14,0,18.
Four genuine incoming transitions force three nongrowing clocks followed
backwards by one growing clock. The oldest row has an exact correlated
return profile; no impossibility or actual occurrence is asserted.

All public physical inputs retain their admissibilities, actual widths,
and complete finite joins. The target-width-four boundary is retained.
The numeric consumer is a separate source using canonical transport.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapTenFourteenZeroIncomingReturn

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapOuterTenIncomingPrefixes

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- First nongrowing predecessor, including the correlated fourth port. -/
def FirstProfile (q : Nat → Nat) (L y : Nat) : Prop :=
  q 0 = 5 ∧ q 1 = 7 ∧ q 2 = 0 ∧
  carry q 1 = 0 ∧ carry q 2 = 0 ∧ carry q 3 = 0 ∧ carry q 4 = 0 ∧
  carry q (L-1) = 0 ∧ carry q (L-2) = 0 ∧ carry q (L-3) = 0 ∧
  ((y = 9 ∧ q 3 = 4 ∧ carry q (L-4) = 1) ∨
   (y = 18 ∧ q 3 = 9 ∧ carry q (L-4) = 0))

/-- Second nongrowing predecessor. Its fourth output is the first
predecessor's fourth coefficient, not an independently selected value. -/
def SecondProfile (q : Nat → Nat) (L y : Nat) : Prop :=
  q 0 = 2 ∧ q 1 = 13 ∧ q 2 = 9 ∧
  carry q 1 = 0 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧ carry q 4 = 1 ∧
  carry q (L-1) = 1 ∧ carry q (L-2) = 1 ∧ carry q (L-3) = 1 ∧
  ((y = 4 ∧ q 3 = 11 ∧ carry q (L-4) = 1) ∨
   (y = 9 ∧ q 3 = 14 ∧ carry q (L-4) = 0))

/-- The four local alternatives before imposing one more genuine edge.
The final theorem eliminates both alternatives with q(2)=9. -/
def ThirdProfile (q : Nat → Nat) (L y : Nat) : Prop :=
  q 0 = 1 ∧ q 1 = 6 ∧
  carry q 1 = 0 ∧ carry q 2 = 0 ∧ carry q 4 = 1 ∧
  carry q (L-1) = 0 ∧ carry q (L-2) = 1 ∧ carry q (L-3) = 1 ∧
  ((y = 11 ∧
      ((q 2 = 9 ∧ q 3 = 15 ∧ carry q 3 = 0 ∧ carry q (L-4) = 1) ∨
       (q 2 = 14 ∧ q 3 = 15 ∧ carry q 3 = 1 ∧ carry q (L-4) = 0))) ∨
   (y = 14 ∧
      ((q 2 = 9 ∧ q 3 = 17 ∧ carry q 3 = 0 ∧ carry q (L-4) = 0) ∨
       (q 2 = 14 ∧ q 3 = 16 ∧ carry q 3 = 1 ∧ carry q (L-4) = 1))))

/-- Necessary oldest-row return profile. In the q(2)=9 arm, q(1)=5
and only the lower fourth coefficient is possible. In the q(2)=18 arm,
both fourth coefficients retain their exact low/reflected carry. -/
def GrowingReturn (q : Nat → Nat) (L y : Nat) : Prop :=
  4 ≤ L ∧ q 0 = 10 ∧ carry q 1 = 1 ∧
  ((q 1 = 5 ∧ carry q 2 = 0 ∧ carry q (L-1) = 0) ∨
   (q 1 = 14 ∧ carry q 2 = 1 ∧ carry q (L-1) = 1)) ∧
  ((q 2 = 9 ∧ q 1 = 5 ∧ carry q 3 = 0 ∧ carry q (L-2) = 0 ∧
      q 3 = y-9 ∧ carry q 4 = 0 ∧ carry q (L-3) = 0) ∨
   (q 2 = 18 ∧ carry q 3 = 1 ∧ carry q (L-2) = 1 ∧
      ((q 3 = y-9 ∧ carry q 4 = 0 ∧ carry q (L-3) = 0) ∨
       (q 3 = y ∧ carry q 4 = 1 ∧ carry q (L-3) = 1))))

/-- All clocks, widths, intermediate profiles, and the correlated return
refer to the SAME supplied four rows v -> c -> b -> a. -/
def FourIncomingReturn
    (v c b a : Nat → Nat) (V C B A : Nat) : Prop :=
  carry a A = 0 ∧ carry b B = 0 ∧ carry c C = 0 ∧ carry v V = 1 ∧
  B = A ∧ C = B ∧ V+1 = C ∧
  FirstProfile a A (nextColumns a A 3) ∧
  SecondProfile b B (a 3) ∧ ThirdProfile c C (b 3) ∧
  c 2 = 14 ∧ GrowingReturn v V (c 3) ∧
  ((nextColumns a A 3 = 9 ∧ a 3 = 4 ∧ b 3 = 11 ∧ c 3 = 15) ∨
   (nextColumns a A 3 = 18 ∧ a 3 = 9 ∧ b 3 = 14 ∧ c 3 = 16))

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
    (h1 : nextColumns q L 1 = 14)
    (h2 : nextColumns q L 2 = 0)
    (h3 : nextColumns q L 3 = 9 ∨ nextColumns q L 3 = 18) :
    FirstProfile q L (nextColumns q L 3) := by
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
  have hq0 : q 0 = 5 := by omega
  have hh1eq : carry q (L-1) = 0 := by omega
  have hl1 : carry q 1 = 0 := by omega
  rw [hl1] at he1 hl2eq
  have hq1 : q 1 = 7 := by omega
  have hh2eq : carry q (L-2) = 0 := by omega
  have hl2 : carry q 2 = 0 := by omega
  rw [hl2] at he2 hl3eq
  have hq2 : q 2 = 0 := by omega
  have hh3eq : carry q (L-3) = 0 := by omega
  have hl3 : carry q 3 = 0 := by omega
  rw [hl3] at he3 hl4eq
  rcases h3 with hleft | hright
  · have hq3 : q 3 = 4 := by omega
    have hh4eq : carry q (L-4) = 1 := by omega
    have hl4 : carry q 4 = 0 := by omega
    exact ⟨hq0, hq1, hq2, hl1, hl2, hl3, hl4, hh1eq, hh2eq, hh3eq,
      Or.inl ⟨hleft, hq3, hh4eq⟩⟩
  · have hq3 : q 3 = 9 := by omega
    have hh4eq : carry q (L-4) = 0 := by omega
    have hl4 : carry q 4 = 0 := by omega
    exact ⟨hq0, hq1, hq2, hl1, hl2, hl3, hl4, hh1eq, hh2eq, hh3eq,
      Or.inr ⟨hright, hq3, hh4eq⟩⟩

private theorem second_nongrowing_profile
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 4 ≤ L)
    (hNG : carry q L = 0)
    (h0 : nextColumns q L 0 = 5)
    (h1 : nextColumns q L 1 = 7)
    (h2 : nextColumns q L 2 = 0)
    (h3 : nextColumns q L 3 = 4 ∨ nextColumns q L 3 = 9) :
    SecondProfile q L (nextColumns q L 3) := by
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
  have hq2 : q 2 = 9 := by omega
  have hh3eq : carry q (L-3) = 1 := by omega
  have hl3 : carry q 3 = 1 := by omega
  rw [hl3] at he3 hl4eq
  rcases h3 with hleft | hright
  · have hq3 : q 3 = 11 := by omega
    have hh4eq : carry q (L-4) = 1 := by omega
    have hl4 : carry q 4 = 1 := by omega
    exact ⟨hq0, hq1, hq2, hl1, hl2, hl3, hl4, hh1eq, hh2eq, hh3eq,
      Or.inl ⟨hleft, hq3, hh4eq⟩⟩
  · have hq3 : q 3 = 14 := by omega
    have hh4eq : carry q (L-4) = 0 := by omega
    have hl4 : carry q 4 = 1 := by omega
    exact ⟨hq0, hq1, hq2, hl1, hl2, hl3, hl4, hh1eq, hh2eq, hh3eq,
      Or.inr ⟨hright, hq3, hh4eq⟩⟩

private theorem third_nongrowing_profile
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 4 ≤ L)
    (hNG : carry q L = 0)
    (h0 : nextColumns q L 0 = 2)
    (h1 : nextColumns q L 1 = 13)
    (h2 : nextColumns q L 2 = 9)
    (h3 : nextColumns q L 3 = 11 ∨ nextColumns q L 3 = 14) :
    ThirdProfile q L (nextColumns q L 3) := by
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
  have hq2 : q 2 = 9 ∨ q 2 = 14 := by omega
  have hh3eq : carry q (L-3) = 1 := by omega
  rcases h3 with hleft | hright
  · rcases hq2 with h9 | h14
    · have hl3 : carry q 3 = 0 := by omega
      have hq3 : q 3 = 15 := by omega
      have hh4eq : carry q (L-4) = 1 := by omega
      have hl4 : carry q 4 = 1 := by omega
      exact ⟨hq0, hq1, hl1, hl2, hl4, hh1eq, hh2eq, hh3eq,
        Or.inl ⟨hleft, Or.inl ⟨h9, hq3, hl3, hh4eq⟩⟩⟩
    · have hl3 : carry q 3 = 1 := by omega
      have hq3 : q 3 = 15 := by omega
      have hh4eq : carry q (L-4) = 0 := by omega
      have hl4 : carry q 4 = 1 := by omega
      exact ⟨hq0, hq1, hl1, hl2, hl4, hh1eq, hh2eq, hh3eq,
        Or.inl ⟨hleft, Or.inr ⟨h14, hq3, hl3, hh4eq⟩⟩⟩
  · rcases hq2 with h9 | h14
    · have hl3 : carry q 3 = 0 := by omega
      have hq3 : q 3 = 17 := by omega
      have hh4eq : carry q (L-4) = 0 := by omega
      have hl4 : carry q 4 = 1 := by omega
      exact ⟨hq0, hq1, hl1, hl2, hl4, hh1eq, hh2eq, hh3eq,
        Or.inr ⟨hright, Or.inl ⟨h9, hq3, hl3, hh4eq⟩⟩⟩
    · have hl3 : carry q 3 = 1 := by omega
      have hq3 : q 3 = 16 := by omega
      have hh4eq : carry q (L-4) = 1 := by omega
      have hl4 : carry q 4 = 1 := by omega
      exact ⟨hq0, hq1, hl1, hl2, hl4, hh1eq, hh2eq, hh3eq,
        Or.inr ⟨hright, Or.inr ⟨h14, hq3, hl3, hh4eq⟩⟩⟩

private theorem growing_five_seven_zero_impossible
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 3 ≤ L)
    (hG : carry q L = 1)
    (h0 : nextColumns q L 0 = 5)
    (h1 : nextColumns q L 1 = 7)
    (h2 : nextColumns q L 2 = 0) : False := by
  have hl0 : carry q 0 = 0 := rfl
  have hLow1Bound : carry q 1 ≤ 1 :=
    carry_bounded q L hq.2.2.1 1 (by omega)
  have hLow2Bound : carry q 2 ≤ 1 :=
    carry_bounded q L hq.2.2.1 2 (by omega)
  have hLow3Bound : carry q 3 ≤ 1 :=
    carry_bounded q L hq.2.2.1 3 (by omega)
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
  have ix2 : L-1-2 = L-3 := by omega
  obtain ⟨hb2, hh3, ht2⟩ := actual_column_bounds q L 2 hq (by omega)
  simp only [ix2] at hh3 ht2
  have ge2 := growing_successor_emission q L 1 hq (by omega) hG
  change nextColumns q L 2 =
    (q 2 + carry q 2) % 10 + (q 1 + carry q (L-2)) % 10 at ge2
  have hl3eq : carry q 3 = (q 2 + carry q 2) / 10 := rfl
  rw [h1] at ge1
  rw [h2] at ge2
  have hq0 : q 0 = 14 := by omega
  have hl1 : carry q 1 = 1 := by omega
  simp only [hq0, hl1] at ge1 hl2eq
  have hq1 : q 1 = 2 ∨ q 1 = 11 := by
    have hcut : carry q (L-1) = 0 ∨ carry q (L-1) = 1 := by omega
    rcases hcut with hcut | hcut <;>
      simp only [hcut] at ge1 ht1 <;> omega
  rcases hq1 with htwo | heleven
  · rw [htwo] at ge2
    omega
  · rw [heleven] at ge2
    omega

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

private theorem first_all_clock_profile
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q)
    (hW : 4 ≤ nextWidth q L)
    (h0 : nextColumns q L 0 = 10)
    (h1 : nextColumns q L 1 = 14)
    (h2 : nextColumns q L 2 = 0)
    (h3 : nextColumns q L 3 = 9 ∨ nextColumns q L 3 = 18) :
    carry q L = 0 ∧ FirstProfile q L (nextColumns q L 3) := by
  have hb := carry_bounded q L hq.2.2.1 L (Nat.le_refl L)
  have hc : carry q L = 0 ∨ carry q L = 1 := by omega
  rcases hc with hNG | hG
  · have hL : 4 ≤ L := by simpa [nextWidth, hNG] using hW
    exact ⟨hNG, first_nongrowing_profile q L hq hL hNG h0 h1 h2 h3⟩
  · have hWL : 4 ≤ L+1 := by
      simpa only [nextWidth, hG, Nat.one_ne_zero, if_false] using hW
    by_cases hL : 4 ≤ L
    · have h := growing_outer_ten_eight_prefix_restriction
        q L hq hL hG h0 (Or.inr h1) (Or.inl h2) h3
      have hfirst := h.1
      omega
    · have hL3 : L = 3 := by omega
      have hm := growing_width_three_mirror q L hL3 hG
      rcases h3 with h9 | h18
      · omega
      · omega

private theorem second_all_clock_profile
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q)
    (hW : 4 ≤ nextWidth q L)
    (h0 : nextColumns q L 0 = 5)
    (h1 : nextColumns q L 1 = 7)
    (h2 : nextColumns q L 2 = 0)
    (h3 : nextColumns q L 3 = 4 ∨ nextColumns q L 3 = 9) :
    carry q L = 0 ∧ SecondProfile q L (nextColumns q L 3) := by
  have hb := carry_bounded q L hq.2.2.1 L (Nat.le_refl L)
  have hc : carry q L = 0 ∨ carry q L = 1 := by omega
  rcases hc with hNG | hG
  · have hL : 4 ≤ L := by simpa [nextWidth, hNG] using hW
    exact ⟨hNG, second_nongrowing_profile q L hq hL hNG h0 h1 h2 h3⟩
  · have hWL : 4 ≤ L+1 := by
      simpa only [nextWidth, hG, Nat.one_ne_zero, if_false] using hW
    exact False.elim (growing_five_seven_zero_impossible q L hq (by omega) hG h0 h1 h2)

private theorem third_all_clock_profile
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q)
    (hW : 4 ≤ nextWidth q L)
    (h0 : nextColumns q L 0 = 2)
    (h1 : nextColumns q L 1 = 13)
    (h2 : nextColumns q L 2 = 9)
    (h3 : nextColumns q L 3 = 11 ∨ nextColumns q L 3 = 14) :
    carry q L = 0 ∧ ThirdProfile q L (nextColumns q L 3) := by
  have hb := carry_bounded q L hq.2.2.1 L (Nat.le_refl L)
  have hc : carry q L = 0 ∨ carry q L = 1 := by omega
  rcases hc with hNG | hG
  · have hL : 4 ≤ L := by simpa [nextWidth, hNG] using hW
    exact ⟨hNG, third_nongrowing_profile q L hq hL hNG h0 h1 h2 h3⟩
  · have hWL : 4 ≤ L+1 := by
      simpa only [nextWidth, hG, Nat.one_ne_zero, if_false] using hW
    exact False.elim (growing_two_thirteen_impossible q L hq (by omega) hG h0 h1)

private theorem growing_one_six_return
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 4 ≤ L)
    (hG : carry q L = 1)
    (h0 : nextColumns q L 0 = 1)
    (h1 : nextColumns q L 1 = 6)
    (h23 :
      (nextColumns q L 2 = 9 ∧
        (nextColumns q L 3 = 15 ∨ nextColumns q L 3 = 17)) ∨
      (nextColumns q L 2 = 14 ∧
        (nextColumns q L 3 = 15 ∨ nextColumns q L 3 = 16))) :
    nextColumns q L 2 = 14 ∧ GrowingReturn q L (nextColumns q L 3) := by
  have hl0 : carry q 0 = 0 := rfl
  have hLow1Bound : carry q 1 ≤ 1 :=
    carry_bounded q L hq.2.2.1 1 (by omega)
  have hLow2Bound : carry q 2 ≤ 1 :=
    carry_bounded q L hq.2.2.1 2 (by omega)
  have hLow3Bound : carry q 3 ≤ 1 :=
    carry_bounded q L hq.2.2.1 3 (by omega)
  have hLow4Bound : carry q 4 ≤ 1 :=
    carry_bounded q L hq.2.2.1 4 (by omega)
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
  have hpos := hq.2.1
  rw [h1] at ge1
  have hq0 : q 0 = 10 := by omega
  have hl1 : carry q 1 = 1 := by omega
  simp only [hq0, hl1] at ge1 hl2eq
  have hhead1 :
      (q 1 = 5 ∧ carry q 2 = 0 ∧ carry q (L-1) = 0) ∨
      (q 1 = 14 ∧ carry q 2 = 1 ∧ carry q (L-1) = 1) := by
    have hcases : carry q (L-1) = 0 ∨ carry q (L-1) = 1 := by omega
    rcases hcases with hzero | hone
    · have hq1 : q 1 = 5 := by omega
      have hl2 : carry q 2 = 0 := by omega
      exact Or.inl ⟨hq1, hl2, hzero⟩
    · have hq1 : q 1 = 14 := by omega
      have hl2 : carry q 2 = 1 := by omega
      exact Or.inr ⟨hq1, hl2, hone⟩
  rcases h23 with ⟨h29, h3⟩ | ⟨h214, h3⟩
  · have hlast : 15 ≤ nextColumns q L 3 := by rcases h3 with h15 | h17 <;> omega
    rw [h29] at ge2
    have hq2 : q 2 = 4 ∨ q 2 = 13 := by
      have hcut : carry q (L-2) = 0 ∨ carry q (L-2) = 1 := by omega
      rcases hhead1 with ⟨hq1, hl2, hr1⟩ | ⟨hq1, hl2, hr1⟩ <;>
        rcases hcut with hcut | hcut <;>
        simp only [hq1, hl2, hcut] at ge2 hl3eq ht2 <;> omega
    rcases hq2 with hfour | hthirteen
    · rw [hfour] at ge3
      omega
    · rw [hthirteen] at ge3
      omega
  · have hlastLo : 15 ≤ nextColumns q L 3 := by rcases h3 with h15 | h16 <;> omega
    have hlastHi : nextColumns q L 3 ≤ 16 := by rcases h3 with h15 | h16 <;> omega
    rw [h214] at ge2
    refine ⟨h214, hL, hq0, hl1, hhead1, ?_⟩
    have hcases : carry q (L-2) = 0 ∨ carry q (L-2) = 1 := by omega
    rcases hcases with hzero | hone
    · have hq1 : q 1 = 5 := by
        rcases hhead1 with ⟨hq1, hl2, hr1⟩ | ⟨hq1, hl2, hr1⟩
        · exact hq1
        · omega
      have hl2 : carry q 2 = 0 := by omega
      have hq2 : q 2 = 9 := by omega
      have hl3 : carry q 3 = 0 := by omega
      have hh3eq : carry q (L-3) = 0 := by omega
      have hq3 : q 3 = nextColumns q L 3 - 9 := by omega
      have hl4 : carry q 4 = 0 := by omega
      exact Or.inl ⟨hq2, hq1, hl3, hzero, hq3, hl4, hh3eq⟩
    · have hq2 : q 2 = 18 := by
        rcases hhead1 with ⟨hq1, hl2, hr1⟩ | ⟨hq1, hl2, hr1⟩
        · omega
        · omega
      have hl3 : carry q 3 = 1 := by omega
      refine Or.inr ⟨hq2, hl3, hone, ?_⟩
      have hcases3 : carry q (L-3) = 0 ∨ carry q (L-3) = 1 := by omega
      rcases hcases3 with hzero3 | hone3
      · have hq3 : q 3 = nextColumns q L 3 - 9 := by omega
        have hl4 : carry q 4 = 0 := by omega
        exact Or.inl ⟨hq3, hl4, hzero3⟩
      · have hq3 : q 3 = nextColumns q L 3 := by omega
        have hl4 : carry q 4 = 1 := by omega
        exact Or.inr ⟨hq3, hl4, hone3⟩

private theorem fourth_all_clock_return
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q)
    (hW : 4 ≤ nextWidth q L)
    (h0 : nextColumns q L 0 = 1)
    (h1 : nextColumns q L 1 = 6)
    (h23 :
      (nextColumns q L 2 = 9 ∧
        (nextColumns q L 3 = 15 ∨ nextColumns q L 3 = 17)) ∨
      (nextColumns q L 2 = 14 ∧
        (nextColumns q L 3 = 15 ∨ nextColumns q L 3 = 16))) :
    carry q L = 1 ∧ nextColumns q L 2 = 14 ∧
      GrowingReturn q L (nextColumns q L 3) := by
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
    · exact ⟨hG, growing_one_six_return q L hq hL hG h0 h1 h23⟩
    · have hL3 : L = 3 := by omega
      have hm := growing_width_three_mirror q L hL3 hG
      have hlast : 15 ≤ nextColumns q L 3 := by
        rcases h23 with ⟨_, h3⟩ | ⟨_, h3⟩
        · rcases h3 with h15 | h17 <;> omega
        · rcases h3 with h15 | h16 <;> omega
      omega

/-- Four SAME incoming transitions force the complete correlated return.
No prior clock is assumed. The four rows are supplied only through their
admissibilities, widths and full finite joins. -/
theorem four_incoming_ten_fourteen_zero_return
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
    (h2 : nextColumns a A 2 = 0)
    (h3 : nextColumns a A 3 = 9 ∨ nextColumns a A 3 = 18) :
    FourIncomingReturn v c b a V C B A := by
  obtain ⟨haNG, hAP⟩ := first_all_clock_profile a A ha hW h0 h1 h2 h3
  have hA : 4 ≤ A := by simpa [nextWidth, haNG] using hW
  have hAcopy := hAP
  rcases hAcopy with
    ⟨ha0, ha1, ha2, hal1, hal2, hal3, hal4, har1, har2, har3, haTail⟩
  have hb3out : nextColumns b B 3 = 4 ∨ nextColumns b B 3 = 9 := by
    rw [hba 3 (by omega)]
    rcases haTail with ⟨_, hfour, _⟩ | ⟨_, hnine, _⟩
    · exact Or.inl hfour
    · exact Or.inr hnine
  obtain ⟨hbNG, hBPraw⟩ := second_all_clock_profile b B hb (by omega)
    ((hba 0 (by omega)).trans ha0)
    ((hba 1 (by omega)).trans ha1)
    ((hba 2 (by omega)).trans ha2) hb3out
  have hBwidth : B = A := by simpa [nextWidth, hbNG] using hBA
  have hB : 4 ≤ B := by omega
  have hBP : SecondProfile b B (a 3) := by
    simpa only [hba 3 (by omega)] using hBPraw
  have hBcopy := hBP
  rcases hBcopy with
    ⟨hb0, hb1, hb2, hbl1, hbl2, hbl3, hbl4, hbr1, hbr2, hbr3, hbTail⟩
  have hc3out : nextColumns c C 3 = 11 ∨ nextColumns c C 3 = 14 := by
    rw [hcb 3 (by omega)]
    rcases hbTail with ⟨_, heleven, _⟩ | ⟨_, hfourteen, _⟩
    · exact Or.inl heleven
    · exact Or.inr hfourteen
  obtain ⟨hcNG, hCPraw⟩ := third_all_clock_profile c C hc (by omega)
    ((hcb 0 (by omega)).trans hb0)
    ((hcb 1 (by omega)).trans hb1)
    ((hcb 2 (by omega)).trans hb2) hc3out
  have hCwidth : C = B := by simpa [nextWidth, hcNG] using hCB
  have hC : 4 ≤ C := by omega
  have hCP : ThirdProfile c C (b 3) := by
    simpa only [hcb 3 (by omega)] using hCPraw
  have hCcopy := hCP
  rcases hCcopy with ⟨hc0, hc1, hcl1, hcl2, hcl4, hcr1, hcr2, hcr3, hcTail⟩
  have hc23 :
      (c 2 = 9 ∧ (c 3 = 15 ∨ c 3 = 17)) ∨
      (c 2 = 14 ∧ (c 3 = 15 ∨ c 3 = 16)) := by
    rcases hcTail with ⟨_, hcases⟩ | ⟨_, hcases⟩
    · rcases hcases with ⟨h29, h315, _, _⟩ | ⟨h214, h315, _, _⟩
      · exact Or.inl ⟨h29, Or.inl h315⟩
      · exact Or.inr ⟨h214, Or.inl h315⟩
    · rcases hcases with ⟨h29, h317, _, _⟩ | ⟨h214, h316, _, _⟩
      · exact Or.inl ⟨h29, Or.inr h317⟩
      · exact Or.inr ⟨h214, Or.inr h316⟩
  have hv23 :
      (nextColumns v V 2 = 9 ∧
        (nextColumns v V 3 = 15 ∨ nextColumns v V 3 = 17)) ∨
      (nextColumns v V 2 = 14 ∧
        (nextColumns v V 3 = 15 ∨ nextColumns v V 3 = 16)) := by
    simpa only [hvc 2 (by omega), hvc 3 (by omega)] using hc23
  obtain ⟨hvG, hv2, hvReturnRaw⟩ := fourth_all_clock_return v V hv (by omega)
    ((hvc 0 (by omega)).trans hc0)
    ((hvc 1 (by omega)).trans hc1) hv23
  have hVwidth : V+1 = C := by
    simpa only [nextWidth, hvG, Nat.one_ne_zero, if_false] using hVC
  have hc2 : c 2 = 14 := (hvc 2 (by omega)).symm.trans hv2
  have hvReturn : GrowingReturn v V (c 3) := by
    simpa only [hvc 3 (by omega)] using hvReturnRaw
  have hcLast : (b 3 = 11 ∧ c 3 = 15) ∨ (b 3 = 14 ∧ c 3 = 16) := by
    rcases hcTail with ⟨h11, hcases⟩ | ⟨h14, hcases⟩
    · rcases hcases with ⟨h29, _, _, _⟩ | ⟨_, h315, _, _⟩
      · omega
      · exact Or.inl ⟨h11, h315⟩
    · rcases hcases with ⟨h29, _, _, _⟩ | ⟨_, h316, _, _⟩
      · omega
      · exact Or.inr ⟨h14, h316⟩
  have hcorrelated :
      (nextColumns a A 3 = 9 ∧ a 3 = 4 ∧ b 3 = 11 ∧ c 3 = 15) ∨
      (nextColumns a A 3 = 18 ∧ a 3 = 9 ∧ b 3 = 14 ∧ c 3 = 16) := by
    rcases haTail with ⟨h9, ha4, _⟩ | ⟨h18, ha9, _⟩
    · have hb11 : b 3 = 11 := by
        rcases hbTail with ⟨_, h11, _⟩ | ⟨hbad, _, _⟩
        · exact h11
        · omega
      have hc15 : c 3 = 15 := by
        rcases hcLast with ⟨_, h15⟩ | ⟨hbad, _⟩
        · exact h15
        · omega
      exact Or.inl ⟨h9, ha4, hb11, hc15⟩
    · have hb14 : b 3 = 14 := by
        rcases hbTail with ⟨hbad, _, _⟩ | ⟨_, h14, _⟩
        · omega
        · exact h14
      have hc16 : c 3 = 16 := by
        rcases hcLast with ⟨hbad, _⟩ | ⟨_, h16⟩
        · omega
        · exact h16
      exact Or.inr ⟨h18, ha9, hb14, hc16⟩
  exact ⟨haNG, hbNG, hcNG, hvG, hBwidth, hCwidth, hVwidth,
    hAP, hBP, hCP, hc2, hvReturn, hcorrelated⟩

#print axioms four_incoming_ten_fourteen_zero_return

end P196.Actual196NongrowthAdjacency.ZeroGapTenFourteenZeroIncomingReturn
