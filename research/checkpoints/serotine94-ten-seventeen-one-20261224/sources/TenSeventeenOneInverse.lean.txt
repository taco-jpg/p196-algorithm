import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-!
# Exact incoming branches of the actual folded prefix (10,17,1)

Every coefficient and carry belongs to the same complete admissible
source word. The existing physical emission/carry equations and original
short-width lemmas are reused.

The first inverse is necessarily nongrowing and has prefix (5,8,10).
An incoming nongrowing edge to (5,8,10) has prefix (2,14,4).
An incoming growing edge has outer coefficient 14, second coefficient
3 or 12, and third coefficient 7 or 16, with the actual reflected carry
selecting each alternative.

These are finite-history necessary conditions, not a P196 resolution.
-/

namespace Direct196TenSeventeenOne

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
  CarryHistory DecimalPrefixObstruction

set_option Elab.async false
set_option maxHeartbeats 2000000

/-- Every actual output beginning (10,17,1) is nongrowing, and its
same complete predecessor begins exactly (5,8,10). Widths below four
are excluded by the existing physical short-width argument. -/
theorem prefix_ten_seventeen_one_inverse
    (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hp : Prefix (nextColumns q L) (nextWidth q L) 10 17 1) :
    carry q L = 0 ∧ Prefix q L 5 8 10 := by
  have hL := input_width_ge_four q L 10 17 1 ha hp
    (by decide) (by decide)
  have hterminal := carry_bounded q L ha.2.2.1 L (by omega)
  have hlow1 := carry_bounded q L ha.2.2.1 1 (by omega)
  have hhigh1 := carry_bounded q L ha.2.2.1 (L - 1) (by omega)
  have hhigh2 := carry_bounded q L ha.2.2.1 (L - 2) (by omega)
  have hhigh3 := carry_bounded q L ha.2.2.1 (L - 3) (by omega)
  have hq0 := ha.2.2.1 0 ha.1
  have hq1 := ha.2.2.1 1 (by omega)
  have hq2 := ha.2.2.1 2 (by omega)

  have hc : carry q L = 0 := by
    by_cases hc0 : carry q L = 0
    · exact hc0
    · have hc1 : carry q L = 1 := by omega
      have houter := next_column_overflow_outer q L ha.1 hc1
      have hvalue := hp.2.1
      have hroot : q 0 = 9 ∧ carry q 1 = 0 := by omega
      have ht0 :=
        (folded_carry_transition q L 0 ha.1 ha.2.2.2.1).2
      simp only [Nat.sub_zero] at ht0
      rw [hc1, hroot.1] at ht0
      have hh1 : carry q (L - 1) = 1 := by omega
      have hdelay : extended q L (L - 1) = 0 := by
        simpa [hroot.1, hh1] using
          (folded_delay_update q L 0 ha.1 ha.2.2.2.1)
      have he1 := folded_emission_overflow q L 1 (by omega) hc1
      rw [hp.2.2.1, hdelay] at he1
      omega

  have h0 := even_no_overflow_inverse q L 0 5 ha ha.1 hc rfl
    (by simpa only [Nat.sub_zero] using hc) hp.2.1
  have hl1 : carry q 1 = 0 := h0.2.1
  have hh1 : carry q (L - 1) = 0 := by
    simpa only [Nat.sub_zero] using h0.2.2

  have ht1 := folded_carry_transition q L 1 (by omega) ha.2.2.2.1
  have he1 := folded_emission_no_overflow q L 1 (by omega)
    ha.2.2.2.1 hc
  simp only [show L - 1 - 1 = L - 2 by omega, hl1, hh1] at ht1 he1
  have hdata1 :
      q 1 = 8 ∧ carry q 2 = 0 ∧ carry q (L - 2) = 1 := by
    have hvalue := hp.2.2.1
    have hcoefficient : q 1 = 8 := by omega
    refine ⟨hcoefficient, ?_, ?_⟩
    · change (q 1 + carry q 1) / 10 = 0
      rw [hcoefficient, hl1] <;> decide
    · omega

  have ht2 := folded_carry_transition q L 2 (by omega) ha.2.2.2.1
  have he2 := folded_emission_no_overflow q L 2 (by omega)
    ha.2.2.2.1 hc
  simp only [show L - 1 - 2 = L - 3 by omega,
    hdata1.2.1, hdata1.2.2] at ht2 he2
  have hthird : q 2 = 10 := by
    have hvalue := hp.2.2.2
    omega
  exact ⟨hc, by omega, h0.1, hdata1.1, hthird⟩

/-- In the nongrowing incoming branch, the same complete source of
(5,8,10) begins exactly (2,14,4). No free carry is introduced. -/
theorem prefix_five_eight_ten_nongrowth_inverse
    (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hp : Prefix (nextColumns q L) (nextWidth q L) 5 8 10)
    (hc : carry q L = 0) :
    Prefix q L 2 14 4 := by
  have hL := input_width_ge_four q L 5 8 10 ha hp
    (by decide) (by decide)
  have hhigh1 := carry_bounded q L ha.2.2.1 (L - 1) (by omega)
  have hhigh2 := carry_bounded q L ha.2.2.1 (L - 2) (by omega)
  have hhigh3 := carry_bounded q L ha.2.2.1 (L - 3) (by omega)
  have hq0 := ha.2.2.1 0 ha.1
  have hq1 := ha.2.2.1 1 (by omega)
  have hq2 := ha.2.2.1 2 (by omega)
  have hz : carry q 0 = 0 := rfl

  have ht0 := folded_carry_transition q L 0 ha.1 ha.2.2.2.1
  have he0 := folded_emission_no_overflow q L 0 ha.1
    ha.2.2.2.1 hc
  simp only [Nat.sub_zero, Nat.zero_add, hz, Nat.add_zero, hc] at ht0 he0
  have hdata0 :
      q 0 = 2 ∧ carry q 1 = 0 ∧ carry q (L - 1) = 1 := by
    have hvalue := hp.2.1
    omega

  have ht1 := folded_carry_transition q L 1 (by omega) ha.2.2.2.1
  have he1 := folded_emission_no_overflow q L 1 (by omega)
    ha.2.2.2.1 hc
  simp only [show L - 1 - 1 = L - 2 by omega,
    hdata0.2.1, hdata0.2.2] at ht1 he1
  have hdata1 :
      q 1 = 14 ∧ carry q 2 = 1 ∧ carry q (L - 2) = 0 := by
    have hvalue := hp.2.2.1
    have hcoefficient : q 1 = 14 := by omega
    refine ⟨hcoefficient, ?_, ?_⟩
    · change (q 1 + carry q 1) / 10 = 1
      rw [hcoefficient, hdata0.2.1] <;> decide
    · omega

  have ht2 := folded_carry_transition q L 2 (by omega) ha.2.2.2.1
  have he2 := folded_emission_no_overflow q L 2 (by omega)
    ha.2.2.2.1 hc
  simp only [show L - 1 - 2 = L - 3 by omega,
    hdata1.2.1, hdata1.2.2] at ht2 he2
  have hthird : q 2 = 4 := by
    have hvalue := hp.2.2.2
    omega
  exact ⟨by omega, hdata0.1, hdata1.1, hthird⟩

/-- Exact growing incoming alternatives, retaining the actual low and
reflected carries. The second source coefficient is 3 or 12; the third
is 7 or 16. These are four combinations, not a two-row classification. -/
theorem prefix_five_eight_ten_overflow_inverse
    (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hp : Prefix (nextColumns q L) (nextWidth q L) 5 8 10)
    (hc : carry q L = 1) :
    4 ≤ L ∧ q 0 = 14 ∧
      ((q 1 = 3 ∧ carry q 2 = 0 ∧ carry q (L - 1) = 0) ∨
       (q 1 = 12 ∧ carry q 2 = 1 ∧ carry q (L - 1) = 1)) ∧
      ((q 2 = 7 ∧ carry q (L - 2) = 0) ∨
       (q 2 = 16 ∧ carry q (L - 2) = 1)) := by
  have hL := input_width_ge_four q L 5 8 10 ha hp
    (by decide) (by decide)
  have hlow1 := carry_bounded q L ha.2.2.1 1 (by omega)
  have hhigh1 := carry_bounded q L ha.2.2.1 (L - 1) (by omega)
  have hhigh2 := carry_bounded q L ha.2.2.1 (L - 2) (by omega)
  have hhigh3 := carry_bounded q L ha.2.2.1 (L - 3) (by omega)
  have hq0 := ha.2.2.1 0 ha.1
  have hq1 := ha.2.2.1 1 (by omega)
  have hq2 := ha.2.2.1 2 (by omega)

  have houter := next_column_overflow_outer q L ha.1 hc
  have ht0 := (folded_carry_transition q L 0 ha.1 ha.2.2.2.1).2
  simp only [Nat.sub_zero, hc] at ht0
  have hroot : q 0 = 14 ∧ carry q 1 = 1 := by
    have hvalue := hp.2.1
    omega

  have hd0 := folded_delay_update q L 0 ha.1 ha.2.2.2.1
  simp only [Nat.zero_add, Nat.sub_zero, hroot.1] at hd0
  have hdelay0 :
      extended q L (L - 1) = 4 + carry q (L - 1) := by
    omega

  have ht1 := folded_carry_transition q L 1 (by omega) ha.2.2.2.1
  simp only [show L - 1 - 1 = L - 2 by omega, hroot.2] at ht1
  have he1 := folded_emission_overflow q L 1 (by omega) hc
  rw [hp.2.2.1, hroot.2, hdelay0] at he1
  have hsecond :
      (q 1 = 3 ∧ carry q 2 = 0 ∧ carry q (L - 1) = 0) ∨
      (q 1 = 12 ∧ carry q 2 = 1 ∧ carry q (L - 1) = 1) := by
    by_cases hh : carry q (L - 1) = 0
    · left
      have hcoefficient : q 1 = 3 := by omega
      refine ⟨hcoefficient, ?_, hh⟩
      change (q 1 + carry q 1) / 10 = 0
      rw [hcoefficient, hroot.2] <;> decide
    · right
      have hhigh : carry q (L - 1) = 1 := by omega
      have hcoefficient : q 1 = 12 := by omega
      refine ⟨hcoefficient, ?_, hhigh⟩
      change (q 1 + carry q 1) / 10 = 1
      rw [hcoefficient, hroot.2] <;> decide

  have ht2 := folded_carry_transition q L 2 (by omega) ha.2.2.2.1
  simp only [show L - 1 - 2 = L - 3 by omega] at ht2
  have hd1 := folded_delay_update q L 1 (by omega) ha.2.2.2.1
  rw [show L - 1 - 1 = L - 2 by omega] at hd1
  change extended q L (L - 2) =
    (q 1 + carry q (L - 2)) % 10 at hd1
  have he2 := folded_emission_overflow q L 2 (by omega) hc
  rw [hp.2.2.2, hd1] at he2
  have hthird :
      (q 2 = 7 ∧ carry q (L - 2) = 0) ∨
      (q 2 = 16 ∧ carry q (L - 2) = 1) := by
    rcases hsecond with hfirst | hfirst
    · rcases hfirst with ⟨hs, hl, hh⟩
      by_cases hh2 : carry q (L - 2) = 0
      · left
        omega
      · right
        omega
    · rcases hfirst with ⟨hs, hl, hh⟩
      by_cases hh2 : carry q (L - 2) = 0
      · left
        omega
      · right
        omega
  exact ⟨hL, hroot.1, hsecond, hthird⟩

/-- Complete necessary incoming-prefix split, with the actual terminal
carry identifying the nongrowing and growing alternatives. -/
theorem prefix_five_eight_ten_inverse
    (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hp : Prefix (nextColumns q L) (nextWidth q L) 5 8 10) :
    (carry q L = 0 ∧ Prefix q L 2 14 4) ∨
    (carry q L = 1 ∧
      (Prefix q L 14 3 7 ∨ Prefix q L 14 3 16 ∨
       Prefix q L 14 12 7 ∨ Prefix q L 14 12 16)) := by
  have hb := carry_bounded q L ha.2.2.1 L (by omega)
  by_cases hc0 : carry q L = 0
  · exact Or.inl ⟨hc0,
      prefix_five_eight_ten_nongrowth_inverse q L ha hp hc0⟩
  · have hc1 : carry q L = 1 := by omega
    obtain ⟨hL, h0, h1, h2⟩ :=
      prefix_five_eight_ten_overflow_inverse q L ha hp hc1
    right
    refine ⟨hc1, ?_⟩
    rcases h1 with ⟨h13, _, _⟩ | ⟨h112, _, _⟩
    · rcases h2 with ⟨h27, _⟩ | ⟨h216, _⟩
      · exact Or.inl ⟨by omega, h0, h13, h27⟩
      · exact Or.inr (Or.inl ⟨by omega, h0, h13, h216⟩)
    · rcases h2 with ⟨h27, _⟩ | ⟨h216, _⟩
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, h0, h112, h27⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, h0, h112, h216⟩))

#print axioms prefix_ten_seventeen_one_inverse
#print axioms prefix_five_eight_ten_nongrowth_inverse
#print axioms prefix_five_eight_ten_overflow_inverse
#print axioms prefix_five_eight_ten_inverse

end Direct196TenSeventeenOne
