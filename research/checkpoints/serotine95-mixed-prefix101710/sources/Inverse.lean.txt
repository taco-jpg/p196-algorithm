import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction
import P196.Actual196NongrowthAdjacency.MixedPrefix101710.Growth

/-! Complete mixed-clock ancestry obstruction for pair prefix (10,17,10). -/
namespace P196.Actual196NongrowthAdjacency.MixedPrefix101710
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Short source widths remain included; no first/third inequality is assumed. -/
theorem prefix_ten_seventeen_ten_inverse (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hp : Prefix (nextColumns q L) (nextWidth q L) 10 17 10) :
    carry q L = 0 ∧ Prefix q L 5 8 15 := by
  have hL2 : 2 ≤ L := by
    have h := hp.1
    unfold nextWidth at h
    split at h <;> omega
  have hc : carry q L = 0 := by
    have hb := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
    by_cases hz : carry q L = 0
    · exact hz
    · have hg : carry q L = 1 := by omega
      have hb' := overflow_outer_ten_second_le_nine q L ha hL2 hg hp.2.1
      have hh := hp.2.2.1
      omega
  have hL3 : 3 ≤ L := by simpa only [nextWidth, hc, if_true] using hp.1
  have h0 := even_no_overflow_inverse q L 0 5 ha ha.1 hc rfl
    (by simpa only [Nat.sub_zero] using hc) hp.2.1
  have hc1 : carry q 1 = 0 := h0.2.1
  have hb1 : carry q (L-1) = 0 := by simpa only [Nat.sub_zero] using h0.2.2
  have hq1 := ha.2.2.1 1 (by omega)
  have hb2 := carry_bounded q L ha.2.2.1 (L-2) (by omega)
  have ht1 := folded_carry_transition q L 1 (by omega) ha.2.2.2.1
  have he1 := folded_emission_no_overflow q L 1 (by omega) ha.2.2.2.1 hc
  rw [show L-1-1 = L-2 by omega] at ht1 he1
  rw [hc1, hb1] at ht1
  rw [hc1, hp.2.2.1] at he1
  have h1 : q 1 = 8 ∧ carry q 2 = 0 ∧ carry q (L-2) = 1 := by
    have hq : q 1 = 8 := by omega
    have hb : carry q (L-2) = 1 := by omega
    refine ⟨hq, ?_, hb⟩
    change (q 1 + carry q 1) / 10 = 0
    rw [hq, hc1]
    decide
  have hq2 := ha.2.2.1 2 (by omega)
  have hb3 := carry_bounded q L ha.2.2.1 (L-3) (by omega)
  have ht2 := folded_carry_transition q L 2 (by omega) ha.2.2.2.1
  have he2 := folded_emission_no_overflow q L 2 (by omega) ha.2.2.2.1 hc
  rw [show L-1-2 = L-3 by omega] at ht2 he2
  rw [h1.2.1, h1.2.2] at ht2
  rw [h1.2.1, hp.2.2.2] at he2
  have h2 : q 2 = 15 := by omega
  exact ⟨hc, hL3, h0.1, h1.1, h2⟩

theorem prefix_five_eight_fifteen_inverse (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hp : Prefix (nextColumns q L) (nextWidth q L) 5 8 15) :
    carry q L = 0 ∧ Prefix q L 2 14 7 := by
  have hL := input_width_ge_four q L 5 8 15 ha hp (by decide) (by decide)
  have hc : carry q L = 0 := by
    have hb := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
    by_cases hz : carry q L = 0
    · exact hz
    · have hg : carry q L = 1 := by omega
      have hb' := overflow_five_eight_third_le_thirteen q L ha (by omega) hg
        hp.2.1 hp.2.2.1
      have hh := hp.2.2.2
      omega
  have hq0 := ha.2.2.1 0 ha.1
  have hb1 := carry_bounded q L ha.2.2.1 (L-1) (by omega)
  have ht0 := folded_carry_transition q L 0 ha.1 ha.2.2.2.1
  have he0 := folded_emission_no_overflow q L 0 ha.1 ha.2.2.2.1 hc
  have hz : carry q 0 = 0 := rfl
  simp only [Nat.sub_zero, Nat.zero_add, hz] at ht0 he0
  rw [hc] at ht0
  rw [hp.2.1] at he0
  have h0 : q 0 = 2 ∧ carry q 1 = 0 ∧ carry q (L-1) = 1 := by omega
  have hq1 := ha.2.2.1 1 (by omega)
  have hb2 := carry_bounded q L ha.2.2.1 (L-2) (by omega)
  have ht1 := folded_carry_transition q L 1 (by omega) ha.2.2.2.1
  have he1 := folded_emission_no_overflow q L 1 (by omega) ha.2.2.2.1 hc
  rw [show L-1-1 = L-2 by omega] at ht1 he1
  rw [h0.2.1, h0.2.2] at ht1
  rw [h0.2.1, hp.2.2.1] at he1
  have h1 : q 1 = 14 ∧ carry q 2 = 1 ∧ carry q (L-2) = 0 := by
    have hq : q 1 = 14 := by omega
    have hb : carry q (L-2) = 0 := by omega
    refine ⟨hq, ?_, hb⟩
    change (q 1 + carry q 1) / 10 = 1
    rw [hq, h0.2.1]
    decide
  have hq2 := ha.2.2.1 2 (by omega)
  have hb3 := carry_bounded q L ha.2.2.1 (L-3) (by omega)
  have ht2 := folded_carry_transition q L 2 (by omega) ha.2.2.2.1
  have he2 := folded_emission_no_overflow q L 2 (by omega) ha.2.2.2.1 hc
  rw [show L-1-2 = L-3 by omega] at ht2 he2
  rw [h1.2.1, h1.2.2] at ht2
  rw [h1.2.1, hp.2.2.2] at he2
  have h2 : q 2 = 7 := by omega
  exact ⟨hc, by omega, h0.1, h1.1, h2⟩

theorem prefix_two_fourteen_seven_inverse (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hp : Prefix (nextColumns q L) (nextWidth q L) 2 14 7) :
    carry q L = 0 ∧ Prefix q L 1 7 3 := by
  have hL := input_width_ge_four q L 2 14 7 ha hp (by decide) (by decide)
  have hc : carry q L = 0 := by
    have hb := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
    by_cases hz : carry q L = 0
    · exact hz
    · have hg : carry q L = 1 := by omega
      have hb' := overflow_outer_two_second_le_eleven q L ha (by omega) hg hp.2.1
      have hh := hp.2.2.1
      omega
  have h0 := even_no_overflow_inverse q L 0 1 ha ha.1 hc rfl
    (by simpa only [Nat.sub_zero] using hc) hp.2.1
  have h1 := even_no_overflow_inverse q L 1 7 ha (by omega) hc h0.2.1
    (by simpa only [Nat.sub_zero] using h0.2.2) hp.2.2.1
  have hq2 := ha.2.2.1 2 (by omega)
  have hb3 := carry_bounded q L ha.2.2.1 (L-3) (by omega)
  have ht2 := folded_carry_transition q L 2 (by omega) ha.2.2.2.1
  have he2 := folded_emission_no_overflow q L 2 (by omega) ha.2.2.2.1 hc
  have hc2 : carry q 2 = 0 := h1.2.1
  have hb2 : carry q (L-2) = 0 := by simpa only [Nat.sub_sub] using h1.2.2
  rw [show L-1-2 = L-3 by omega] at ht2 he2
  rw [hc2, hb2] at ht2
  rw [hc2, hp.2.2.2] at he2
  have h2 : q 2 = 3 := by omega
  exact ⟨hc, by omega, h0.1, h1.1, h2⟩

#print axioms prefix_ten_seventeen_ten_inverse
#print axioms prefix_five_eight_fifteen_inverse
#print axioms prefix_two_fourteen_seven_inverse
end P196.Actual196NongrowthAdjacency.MixedPrefix101710
