import P196.Foundations.LychrelDigitSums

namespace P196.Actual196NongrowthAdjacency.OuterTenSevenSixteenInverse

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-!
One genuine physical predecessor of output head (10,7) or (10,16).
Every displayed cut is the actual recursive carry of the SAME input q.
No input width lower bound is assumed; the theorem derives width at least3.
-/

private theorem outer_ten_data
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (h0 : nextColumns q L 0 = 10) :
    (carry q L = 0 ∧ q 0 = 5 ∧ carry q (L - 1) = 0) ∨
    (carry q L = 1 ∧ q 0 = 9 ∧ carry q (L - 1) = 1) := by
  have hq0 := ha.2.2.1 0 ha.1
  have htop := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  have hcut := carry_bounded q L ha.2.2.1 (L - 1) (by omega)
  have hback : carry q L = (q 0 + carry q (L - 1)) / 10 := by
    have h := (folded_carry_transition q L 0 ha.1 ha.2.2.2.1).2
    simpa only [Nat.sub_zero] using h
  by_cases hc : carry q L = 0
  · have he := folded_emission_no_overflow q L 0 ha.1 ha.2.2.2.1 hc
    change nextColumns q L 0 =
      (q 0 + 0) % 10 + (q 0 + carry q (L - 1)) % 10 at he
    rw [h0] at he
    have hq5 : q 0 = 5 := by omega
    have hh0 : carry q (L - 1) = 0 := by omega
    exact Or.inl ⟨hc, hq5, hh0⟩
  · have hc1 : carry q L = 1 := by omega
    have he := next_column_overflow_outer q L ha.1 hc1
    have hlo : carry q 1 = q 0 / 10 := by simp [carry]
    have hq9 : q 0 = 9 := by omega
    have hh1 : carry q (L - 1) = 1 := by omega
    exact Or.inr ⟨hc1, hq9, hh1⟩

private theorem width_ge_three_of_head_ne
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (hL : 2 ≤ L) (hne : q 0 ≠ q 1) : 3 ≤ L := by
  by_cases hthree : 3 ≤ L
  · exact hthree
  · have htwo : L = 2 := by omega
    have hs := ha.2.2.2.1 0 ha.1
    have heq : L - 1 - 0 = 1 := by omega
    have hsame : q 0 = q 1 := by simpa only [heq] using hs
    exact False.elim (hne hsame)

/-- The complete necessary three-way predecessor classification for
output head (10,7) or (10,16), including all actual carry and width data. -/
theorem head_ten_seven_sixteen_inverse
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (h0 : nextColumns q L 0 = 10)
    (h1 : nextColumns q L 1 = 7 ∨ nextColumns q L 1 = 16) :
    3 ≤ L ∧
    ((nextColumns q L 1 = 7 ∧
      ((carry q L = 0 ∧ q 0 = 5 ∧ q 1 = 3 ∧
          carry q (L - 2) = 1 ∧ carry q (L - 1) = 0 ∧
          nextWidth q L = L) ∨
       (carry q L = 1 ∧ q 0 = 9 ∧ q 1 = 17 ∧
          carry q (L - 1) = 1 ∧ nextWidth q L = L + 1))) ∨
     (nextColumns q L 1 = 16 ∧ carry q L = 0 ∧ q 0 = 5 ∧ q 1 = 8 ∧
       carry q (L - 2) = 0 ∧ carry q (L - 1) = 0 ∧
       nextWidth q L = L)) := by
  have houter := outer_ten_data q L ha h0
  have hq0cases : q 0 = 5 ∨ q 0 = 9 := by
    rcases houter with hng | hg
    · exact Or.inl hng.2.1
    · exact Or.inr hg.2.1
  have hpos := ha.1
  have hL2 : 2 ≤ L := by
    by_cases hone : L = 1
    · have heven : q 0 % 2 = 0 := ha.2.2.2.2 0 (by omega) (by omega)
      rcases hq0cases with hfive | hnine <;> omega
    · omega
  have hq1 := ha.2.2.1 1 (by omega)
  have hb2 := carry_bounded q L ha.2.2.1 (L - 2) (by omega)
  have heq : L - 1 - 1 = L - 2 := by omega
  have hback : carry q (L - 1) = (q 1 + carry q (L - 2)) / 10 := by
    have h := (folded_carry_transition q L 1 (by omega) ha.2.2.2.1).2
    simpa only [heq] using h
  rcases houter with ⟨hc, hq0, hh⟩ | ⟨hc, hq0, hh⟩
  · have hlo : carry q 1 = 0 := by simp [carry, hq0]
    have he : nextColumns q L 1 =
        (q 1 + carry q 1) % 10 + (q 1 + carry q (L - 2)) % 10 := by
      simpa only [heq] using
        folded_emission_no_overflow q L 1 (by omega) ha.2.2.2.1 hc
    rw [hlo] at he
    have hw : nextWidth q L = L := by simp [nextWidth, hc]
    rcases h1 with hseven | hsixteen
    · have hx : q 1 = 3 := by omega
      have hb : carry q (L - 2) = 1 := by omega
      have hL3 : 3 ≤ L := width_ge_three_of_head_ne q L ha hL2 (by omega)
      exact ⟨hL3, Or.inl ⟨hseven, Or.inl ⟨hc, hq0, hx, hb, hh, hw⟩⟩⟩
    · have hx : q 1 = 8 := by omega
      have hb : carry q (L - 2) = 0 := by omega
      have hL3 : 3 ≤ L := width_ge_three_of_head_ne q L ha hL2 (by omega)
      exact ⟨hL3, Or.inr ⟨hsixteen, hc, hq0, hx, hb, hh, hw⟩⟩
  · have hlo : carry q 1 = 0 := by simp [carry, hq0]
    have he := folded_emission_overflow q L 1 (by omega) hc
    have hd := folded_delay_update q L 0 ha.1 ha.2.2.2.1
    have hd0 : extended q L (L - 1) = 0 := by
      simpa only [Nat.sub_zero, hq0, hh] using hd
    have hem : nextColumns q L 1 = q 1 % 10 := by
      simpa only [hlo, hd0, Nat.add_zero] using he
    rcases h1 with hseven | hsixteen
    · have hx : q 1 = 17 := by omega
      have hL3 : 3 ≤ L := width_ge_three_of_head_ne q L ha hL2 (by omega)
      have hw : nextWidth q L = L + 1 := by simp [nextWidth, hc]
      exact ⟨hL3, Or.inl ⟨hseven, Or.inr ⟨hc, hq0, hx, hh, hw⟩⟩⟩
    · omega

#print axioms P196.Actual196NongrowthAdjacency.OuterTenSevenSixteenInverse.head_ten_seven_sixteen_inverse
end P196.Actual196NongrowthAdjacency.OuterTenSevenSixteenInverse
