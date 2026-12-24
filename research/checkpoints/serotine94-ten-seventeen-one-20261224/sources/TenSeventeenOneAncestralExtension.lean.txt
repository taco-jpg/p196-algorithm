import P196.Direct196Nongrowth.TenSeventeenOneAncestralInverse

/-! Proposed source only: the next two exact inverse layers.
Every coefficient and carry belongs to the same complete admissible word.
The original recorded query rows are consumed; no new search is run. -/

namespace Direct196TenSeventeenOne.AncestralExtension
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
  CarryHistory DecimalPrefixObstruction
set_option Elab.async false
set_option maxHeartbeats 4000000

theorem three_ten_sixteen_nongrowth
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (hp : Prefix (nextColumns q L) (nextWidth q L) 3 10 16)
    (hc : carry q L = 0) : Prefix q L 1 15 7 := by
  have hL := input_width_ge_four q L 3 10 16 ha hp (by decide) (by decide)
  have hl1 := carry_bounded q L ha.2.2.1 1 (by omega)
  have hl2 := carry_bounded q L ha.2.2.1 2 (by omega)
  have hl3 := carry_bounded q L ha.2.2.1 3 (by omega)
  have hh1 := carry_bounded q L ha.2.2.1 (L - 1) (by omega)
  have hh2 := carry_bounded q L ha.2.2.1 (L - 2) (by omega)
  have hh3 := carry_bounded q L ha.2.2.1 (L - 3) (by omega)
  have hq0 := ha.2.2.1 0 ha.1
  have hq1 := ha.2.2.1 1 (by omega)
  have hq2 := ha.2.2.1 2 (by omega)
  have hz : carry q 0 = 0 := rfl
  have hv0 := hp.2.1
  have hv1 := hp.2.2.1
  have hv2 := hp.2.2.2
  have ht0 := folded_carry_transition q L 0 ha.1 ha.2.2.2.1
  have he0 := folded_emission_no_overflow q L 0 ha.1 ha.2.2.2.1 hc
  simp only [Nat.sub_zero, Nat.zero_add, hz, Nat.add_zero, hc] at ht0 he0
  have hroot : q 0 = 1 ∧ carry q 1 = 0 ∧ carry q (L - 1) = 1 := by omega
  have ht1 := folded_carry_transition q L 1 (by omega) ha.2.2.2.1
  have he1 := folded_emission_no_overflow q L 1 (by omega) ha.2.2.2.1 hc
  simp only [show L - 1 - 1 = L - 2 by omega,
    hroot.2.1, hroot.2.2] at ht1 he1
  have hsecond : q 1 = 15 ∧ carry q 2 = 1 ∧ carry q (L - 2) = 0 := by
    have hcoefficient : q 1 = 15 := by omega
    refine ⟨hcoefficient, ?_, ?_⟩
    · change (q 1 + carry q 1) / 10 = 1
      rw [hcoefficient, hroot.2.1] <;> decide
    · omega
  have ht2 := folded_carry_transition q L 2 (by omega) ha.2.2.2.1
  have he2 := folded_emission_no_overflow q L 2 (by omega) ha.2.2.2.1 hc
  simp only [show L - 1 - 2 = L - 3 by omega,
    hsecond.2.1, hsecond.2.2] at ht2 he2
  exact ⟨by omega, hroot.1, hsecond.1, by omega⟩

theorem three_ten_sixteen_overflow
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (hp : Prefix (nextColumns q L) (nextWidth q L) 3 10 16)
    (hc : carry q L = 1) :
    Prefix q L 12 7 9 ∨ Prefix q L 12 7 18 ∨ Prefix q L 12 16 18 := by
  have hL := input_width_ge_four q L 3 10 16 ha hp (by decide) (by decide)
  have hl1 := carry_bounded q L ha.2.2.1 1 (by omega)
  have hl2 := carry_bounded q L ha.2.2.1 2 (by omega)
  have hl3 := carry_bounded q L ha.2.2.1 3 (by omega)
  have hh1 := carry_bounded q L ha.2.2.1 (L - 1) (by omega)
  have hh2 := carry_bounded q L ha.2.2.1 (L - 2) (by omega)
  have hh3 := carry_bounded q L ha.2.2.1 (L - 3) (by omega)
  have hq0 := ha.2.2.1 0 ha.1
  have hq1 := ha.2.2.1 1 (by omega)
  have hq2 := ha.2.2.1 2 (by omega)
  have hv0 := hp.2.1
  have hv1 := hp.2.2.1
  have hv2 := hp.2.2.2
  have ho := next_column_overflow_outer q L ha.1 hc
  have ht0 := folded_carry_transition q L 0 ha.1 ha.2.2.2.1
  simp only [Nat.sub_zero, Nat.zero_add, show carry q 0 = 0 from rfl, Nat.add_zero, hc] at ht0
  have hroot : q 0 = 12 ∧ carry q 1 = 1 := by omega
  have hd0 := folded_delay_update q L 0 ha.1 ha.2.2.2.1
  simp only [Nat.sub_zero, Nat.zero_add, hroot.1] at hd0
  have hdelay0 : extended q L (L - 1) = 2 + carry q (L - 1) := by omega
  have ht1 := folded_carry_transition q L 1 (by omega) ha.2.2.2.1
  simp only [show L - 1 - 1 = L - 2 by omega, hroot.2] at ht1
  have he1 := folded_emission_overflow q L 1 (by omega) hc
  rw [hv1, hroot.2, hdelay0] at he1
  have hsecond :
      (q 1 = 7 ∧ carry q 2 = 0) ∨ (q 1 = 16 ∧ carry q 2 = 1) := by
    by_cases hh : carry q (L - 1) = 0
    · left
      have hcoefficient : q 1 = 7 := by omega
      refine ⟨hcoefficient, ?_⟩
      change (q 1 + carry q 1) / 10 = 0
      rw [hcoefficient, hroot.2] <;> decide
    · right
      have hcoefficient : q 1 = 16 := by omega
      refine ⟨hcoefficient, ?_⟩
      change (q 1 + carry q 1) / 10 = 1
      rw [hcoefficient, hroot.2] <;> decide
  have ht2 := folded_carry_transition q L 2 (by omega) ha.2.2.2.1
  simp only [show L - 1 - 2 = L - 3 by omega] at ht2
  have hd1 := folded_delay_update q L 1 (by omega) ha.2.2.2.1
  rw [show L - 1 - 1 = L - 2 by omega] at hd1
  change extended q L (L - 2) = (q 1 + carry q (L - 2)) % 10 at hd1
  have he2 := folded_emission_overflow q L 2 (by omega) hc
  rw [hv2, hd1] at he2
  rcases hsecond with ⟨hs, hl⟩ | ⟨hs, hl⟩
  · by_cases hh : carry q (L - 2) = 0
    · exact Or.inl ⟨by omega, hroot.1, hs, by omega⟩
    · exact Or.inr (Or.inl ⟨by omega, hroot.1, hs, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, hroot.1, hs, by omega⟩)

/-- In particular, the target (12,7,18) has no actual predecessor. -/
theorem incoming_twelve_survivors
    (q : Nat → Nat) (L b c : Nat) (ha : Admissible L q)
    (hbc : (b = 7 ∧ (c = 9 ∨ c = 18)) ∨ (b = 16 ∧ c = 18))
    (hp : Prefix (nextColumns q L) (nextWidth q L) 12 b c) :
    carry q L = 0 ∧
      ((b = 7 ∧ c = 9 ∧ (Prefix q L 6 3 9 ∨ Prefix q L 6 3 14)) ∨
       (b = 16 ∧ c = 18 ∧ Prefix q L 6 8 9)) := by
  have hac : 12 ≠ c := by
    rcases hbc with ⟨_, hc⟩ | ⟨_, rfl⟩
    · rcases hc with rfl | rfl <;> decide
    · decide
  have hne : b ≠ c := by
    rcases hbc with ⟨rfl, hc⟩ | ⟨rfl, rfl⟩
    · rcases hc with rfl | rfl <;> decide
    · decide
  have hL := input_width_ge_four q L 12 b c ha hp hac hne
  have ht := carry_bounded q L ha.2.2.1 L (by omega)
  have hl1 := carry_bounded q L ha.2.2.1 1 (by omega)
  have hl2 := carry_bounded q L ha.2.2.1 2 (by omega)
  have hl3 := carry_bounded q L ha.2.2.1 3 (by omega)
  have hh1 := carry_bounded q L ha.2.2.1 (L - 1) (by omega)
  have hh2 := carry_bounded q L ha.2.2.1 (L - 2) (by omega)
  have hh3 := carry_bounded q L ha.2.2.1 (L - 3) (by omega)
  have hq0 := ha.2.2.1 0 ha.1
  have hq1 := ha.2.2.1 1 (by omega)
  have hq2 := ha.2.2.1 2 (by omega)
  have hv0 := hp.2.1
  have hv1 := hp.2.2.1
  have hv2 := hp.2.2.2
  have hg : carry q L = 0 := by
    by_cases hz : carry q L = 0
    · exact hz
    · have hone : carry q L = 1 := by omega
      have ho := next_column_overflow_outer q L ha.1 hone
      have ht0 := folded_carry_transition q L 0 ha.1 ha.2.2.2.1
      simp only [Nat.sub_zero, Nat.zero_add, show carry q 0 = 0 from rfl, Nat.add_zero, hone] at ht0
      omega
  have hroot := even_no_overflow_inverse q L 0 6 ha ha.1 hg rfl
    (by simpa only [Nat.sub_zero] using hg) hv0
  have hc1 : carry q 1 = 0 := hroot.2.1
  have hback1 : carry q (L - 1) = 0 := by
    simpa only [Nat.sub_zero] using hroot.2.2
  have ht1 := folded_carry_transition q L 1 (by omega) ha.2.2.2.1
  have he1 := folded_emission_no_overflow q L 1 (by omega) ha.2.2.2.1 hg
  simp only [show L - 1 - 1 = L - 2 by omega, hc1, hback1] at ht1 he1
  have hforward1 : carry q 2 = 0 := by
    change (q 1 + carry q 1) / 10 = 0
    rw [hc1] <;> omega
  have ht2 := folded_carry_transition q L 2 (by omega) ha.2.2.2.1
  have he2 := folded_emission_no_overflow q L 2 (by omega) ha.2.2.2.1 hg
  simp only [show L - 1 - 2 = L - 3 by omega] at ht2 he2
  refine ⟨hg, ?_⟩
  rcases hbc with ⟨rfl, hc⟩ | ⟨rfl, rfl⟩
  · have hsecond : q 1 = 3 ∧ carry q 2 = 0 ∧ carry q (L - 2) = 1 := by omega
    rcases hc with rfl | rfl
    · left
      refine ⟨rfl, rfl, ?_⟩
      by_cases he : q 2 = 9
      · exact Or.inl ⟨by omega, hroot.1, hsecond.1, he⟩
      · exact Or.inr ⟨by omega, hroot.1, hsecond.1, by omega⟩
    · omega
  · right
    exact ⟨rfl, rfl, by omega, hroot.1, by omega, by omega⟩

#print axioms three_ten_sixteen_nongrowth
#print axioms three_ten_sixteen_overflow
#print axioms incoming_twelve_survivors
end Direct196TenSeventeenOne.AncestralExtension
