import P196.Foundations.LychrelDigitSums

namespace P196.Actual196NongrowthAdjacency.MixedPrefix101710
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Growth with outer coefficient ten forces the delayed high digit to zero. -/
theorem overflow_outer_ten_second_le_nine (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 2 ≤ L) (hg : carry q L = 1)
    (h0 : nextColumns q L 0 = 10) : nextColumns q L 1 ≤ 9 := by
  have houter := next_column_overflow_outer q L ha.1 hg
  have hq0 := ha.2.2.1 0 ha.1
  have hc1 := carry_bounded q L ha.2.2.1 1 (by omega)
  have hb1 := carry_bounded q L ha.2.2.1 (L-1) (by omega)
  have ht0 := (folded_carry_transition q L 0 ha.1 ha.2.2.2.1).2
  simp only [Nat.sub_zero] at ht0
  rw [hg] at ht0
  have hq0eq : q 0 = 9 := by omega
  have hb1eq : carry q (L-1) = 1 := by omega
  have hd0 := folded_delay_update q L 0 ha.1 ha.2.2.2.1
  simp only [Nat.zero_add, Nat.sub_zero, hq0eq, hb1eq] at hd0
  have he1 := folded_emission_overflow q L 1 (by omega) hg
  omega

/-- The actual delayed high digit after overflowing prefix (5,8) is at most four. -/
theorem overflow_five_eight_third_le_thirteen (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 3 ≤ L) (hg : carry q L = 1)
    (h0 : nextColumns q L 0 = 5) (h1 : nextColumns q L 1 = 8) :
    nextColumns q L 2 ≤ 13 := by
  have houter := next_column_overflow_outer q L ha.1 hg
  have hq0 := ha.2.2.1 0 ha.1
  have hc1b := carry_bounded q L ha.2.2.1 1 (by omega)
  have hb1 := carry_bounded q L ha.2.2.1 (L-1) (by omega)
  have hb2 := carry_bounded q L ha.2.2.1 (L-2) (by omega)
  have ht0 := (folded_carry_transition q L 0 ha.1 ha.2.2.2.1).2
  simp only [Nat.sub_zero] at ht0
  rw [hg] at ht0
  have hq0eq : q 0 = 14 := by omega
  have hc1 : carry q 1 = 1 := by simp [carry, hq0eq]
  have hq1 := ha.2.2.1 1 (by omega)
  have ht1 := (folded_carry_transition q L 1 (by omega) ha.2.2.2.1).2
  have hd0 := folded_delay_update q L 0 ha.1 ha.2.2.2.1
  have hd1 := folded_delay_update q L 1 (by omega) ha.2.2.2.1
  have he1 := folded_emission_overflow q L 1 (by omega) hg
  rw [show L-1-1 = L-2 by omega] at ht1 hd1
  simp only [Nat.zero_add, Nat.sub_zero, hq0eq] at hd0
  change extended q L (L-2) = (q 1 + carry q (L-2)) % 10 at hd1
  have hd0eq : extended q L (L-1) = 4 + carry q (L-1) := by omega
  rw [hc1, hd0eq, h1] at he1
  have hdelay : extended q L (L-2) ≤ 4 := by
    have hb1cases :
        carry q (L-1) = 0 ∨ carry q (L-1) = 1 := by
      omega
    rcases hb1cases with hb10 | hb11
    · rw [hb10] at he1 ht1
      have hq1eq : q 1 = 3 := by omega
      rw [hq1eq] at hd1
      omega
    · rw [hb11] at he1 ht1
      have hq1eq : q 1 = 12 := by omega
      rw [hq1eq] at hd1
      omega
  have he2 := folded_emission_overflow q L 2 (by omega) hg
  omega


#print axioms overflow_outer_ten_second_le_nine
#print axioms overflow_five_eight_third_le_thirteen
end P196.Actual196NongrowthAdjacency.MixedPrefix101710
