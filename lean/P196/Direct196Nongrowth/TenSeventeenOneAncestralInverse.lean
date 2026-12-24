import P196.Direct196Nongrowth.TenSeventeenOneInverse

/-!
# Further exact ancestry of the (10,17,1) mixed-history branch

The three grouped inverses below retain the same complete admissible
source, its actual successor, and its actual terminal carry. They cover
four incoming fourteen-prefix rows, four incoming seven-prefix rows,
and three incoming three-prefix rows.

The arithmetic data are the already supplied eleven-row query, not a
new prefix search. All physical equations come from the existing
Foundation. No temporal consumer or outer-one inequality is reproved.
-/

namespace Direct196TenSeventeenOne.AncestralInverse

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
  CarryHistory DecimalPrefixObstruction

set_option Elab.async false
set_option maxHeartbeats 4000000

/-- Exact four-row inverse:
(14,3,7) <- (7,1,13), (14,3,16) <- (7,1,18),
(14,12,7) <- (7,6,3), (14,12,16) <- (7,6,8).
Every incoming edge is necessarily nongrowing. -/
theorem incoming_fourteen
    (q : Nat → Nat) (L b c : Nat)
    (ha : Admissible L q)
    (hb : b = 3 ∨ b = 12) (hc : c = 7 ∨ c = 16)
    (hp : Prefix (nextColumns q L) (nextWidth q L) 14 b c) :
    carry q L = 0 ∧
      Prefix q L 7 (b / 2) (if b = 3 then 10 + c / 2 else c / 2) := by
  have hac : 14 ≠ c := by
    rcases hc with rfl | rfl <;> decide
  have hbc : b ≠ c := by
    rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> decide
  have hL := input_width_ge_four q L 14 b c ha hp hac hbc
  have hterminal := carry_bounded q L ha.2.2.1 L (by omega)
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
  simp only [Nat.sub_zero, Nat.zero_add, hz, Nat.add_zero] at ht0

  have hg : carry q L = 0 := by
    by_cases hg0 : carry q L = 0
    · exact hg0
    · have hg1 : carry q L = 1 := by omega
      have he := next_column_overflow_outer q L ha.1 hg1
      omega

  have hroot := even_no_overflow_inverse q L 0 7 ha ha.1 hg rfl
    (by simpa only [Nat.sub_zero] using hg) hv0
  have hc1 : carry q 1 = 0 := hroot.2.1
  have hback1 : carry q (L - 1) = 0 := by
    simpa only [Nat.sub_zero] using hroot.2.2
  have ht1 := folded_carry_transition q L 1 (by omega) ha.2.2.2.1
  have he1 := folded_emission_no_overflow q L 1 (by omega)
    ha.2.2.2.1 hg
  simp only [show L - 1 - 1 = L - 2 by omega, hc1, hback1] at ht1 he1
  have hforward1 : carry q 2 = 0 := by
    change (q 1 + carry q 1) / 10 = 0
    rw [hc1] <;> omega
  have ht2 := folded_carry_transition q L 2 (by omega) ha.2.2.2.1
  have he2 := folded_emission_no_overflow q L 2 (by omega)
    ha.2.2.2.1 hg
  simp only [show L - 1 - 2 = L - 3 by omega] at ht2 he2

  refine ⟨hg, ?_⟩
  rcases hb with rfl | rfl
  · rcases hc with rfl | rfl
    · change Prefix q L 7 1 13
      exact ⟨by omega, hroot.1, by omega, by omega⟩
    · change Prefix q L 7 1 18
      exact ⟨by omega, hroot.1, by omega, by omega⟩
  · rcases hc with rfl | rfl
    · change Prefix q L 7 6 3
      exact ⟨by omega, hroot.1, by omega, by omega⟩
    · change Prefix q L 7 6 8
      exact ⟨by omega, hroot.1, by omega, by omega⟩

/-- Exact four-row inverse:
(7,1,13) <- (3,10,16), (7,1,18) <- (3,10,18),
(7,6,3) <- (3,13,1), (7,6,8) <- (3,13,3).
The actual growing alternatives are impossible for these four rows. -/
theorem incoming_seven
    (q : Nat → Nat) (L b c : Nat)
    (ha : Admissible L q)
    (hbc : (b = 1 ∧ (c = 13 ∨ c = 18)) ∨
      (b = 6 ∧ (c = 3 ∨ c = 8)))
    (hp : Prefix (nextColumns q L) (nextWidth q L) 7 b c) :
    carry q L = 0 ∧
      Prefix q L 3 (10 + b / 2)
        (if b = 1 then 10 + (c - 1) / 2 else (c - 1) / 2) := by
  have hac : 7 ≠ c := by
    rcases hbc with ⟨_, hc⟩ | ⟨_, hc⟩ <;>
      rcases hc with rfl | rfl <;> decide
  have hne : b ≠ c := by
    rcases hbc with ⟨rfl, hc⟩ | ⟨rfl, hc⟩ <;>
      rcases hc with rfl | rfl <;> decide
  have hL := input_width_ge_four q L 7 b c ha hp hac hne
  have hterminal := carry_bounded q L ha.2.2.1 L (by omega)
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
  simp only [Nat.sub_zero, Nat.zero_add, hz, Nat.add_zero] at ht0

  have hg : carry q L = 0 := by
    by_cases hg0 : carry q L = 0
    · exact hg0
    · have hg1 : carry q L = 1 := by omega
      have houter := next_column_overflow_outer q L ha.1 hg1
      have hroot : q 0 = 16 ∧ carry q 1 = 1 := by omega
      have hd0 := folded_delay_update q L 0 ha.1 ha.2.2.2.1
      simp only [Nat.zero_add, Nat.sub_zero, hroot.1] at hd0
      have hdelay0 :
          extended q L (L - 1) = 6 + carry q (L - 1) := by
        omega
      have ht1 := folded_carry_transition q L 1 (by omega) ha.2.2.2.1
      simp only [show L - 1 - 1 = L - 2 by omega, hroot.2] at ht1
      have he1 := folded_emission_overflow q L 1 (by omega) hg1
      rw [hv1, hroot.2, hdelay0] at he1
      rcases hbc with ⟨hb, hc⟩ | ⟨hb, hc⟩
      · omega
      · have hfirst :
            q 1 = 9 ∧ carry q (L - 1) = 0 ∧ carry q (L - 2) = 0 := by
          omega
        have hd1 := folded_delay_update q L 1 (by omega) ha.2.2.2.1
        rw [show L - 1 - 1 = L - 2 by omega] at hd1
        change extended q L (L - 2) =
          (q 1 + carry q (L - 2)) % 10 at hd1
        have hdelay1 : extended q L (L - 2) = 9 := by omega
        have he2 := folded_emission_overflow q L 2 (by omega) hg1
        rw [hv2, hdelay1] at he2
        rcases hc with hc | hc <;> omega

  have he0 := folded_emission_no_overflow q L 0 ha.1 ha.2.2.2.1 hg
  simp only [Nat.sub_zero, hz, Nat.add_zero] at he0
  have hroot :
      q 0 = 3 ∧ carry q 1 = 0 ∧ carry q (L - 1) = 1 := by
    omega
  have ht1 := folded_carry_transition q L 1 (by omega) ha.2.2.2.1
  have he1 := folded_emission_no_overflow q L 1 (by omega)
    ha.2.2.2.1 hg
  simp only [show L - 1 - 1 = L - 2 by omega,
    hroot.2.1, hroot.2.2] at ht1 he1
  have hforward1 : carry q 2 = 1 := by
    change (q 1 + carry q 1) / 10 = 1
    rw [hroot.2.1]
    rcases hbc with ⟨hb, _⟩ | ⟨hb, _⟩ <;> omega
  have ht2 := folded_carry_transition q L 2 (by omega) ha.2.2.2.1
  have he2 := folded_emission_no_overflow q L 2 (by omega)
    ha.2.2.2.1 hg
  simp only [show L - 1 - 2 = L - 3 by omega] at ht2 he2

  refine ⟨hg, ?_⟩
  rcases hbc with ⟨rfl, hc⟩ | ⟨rfl, hc⟩
  · rcases hc with rfl | rfl
    · change Prefix q L 3 10 16
      exact ⟨by omega, hroot.1, by omega, by omega⟩
    · change Prefix q L 3 10 18
      exact ⟨by omega, hroot.1, by omega, by omega⟩
  · rcases hc with rfl | rfl
    · change Prefix q L 3 13 1
      exact ⟨by omega, hroot.1, by omega, by omega⟩
    · change Prefix q L 3 13 3
      exact ⟨by omega, hroot.1, by omega, by omega⟩

/-- Exact three-row inverse:
(3,10,18) <- (1,15,8), (3,13,1) <- (1,16,10),
(3,13,3) <- (1,16,11), always with actual terminal carry zero.

For (3,13,3), width three is separately excluded by the odd middle
coefficient 13, and width four by the actual mirror equation.
No distinct-outer/third hypothesis is silently applied to that row. -/
theorem incoming_three
    (q : Nat → Nat) (L b c : Nat)
    (ha : Admissible L q)
    (hbc : (b = 10 ∧ c = 18) ∨ (b = 13 ∧ (c = 1 ∨ c = 3)))
    (hp : Prefix (nextColumns q L) (nextWidth q L) 3 b c) :
    carry q L = 0 ∧
      Prefix q L 1 (10 + b / 2)
        (if b = 10 then 8 else 9 + (c + 1) / 2) := by
  have hL : 4 ≤ L := by
    rcases hbc with ⟨rfl, rfl⟩ | ⟨rfl, hc⟩
    · exact input_width_ge_four q L 3 10 18 ha hp (by decide) (by decide)
    · rcases hc with rfl | rfl
      · exact input_width_ge_four q L 3 13 1 ha hp (by decide) (by decide)
      · have hn := NormalizationBridge.admissible_next q L ha
        have hW : 5 ≤ nextWidth q L := by
          have hmin := hp.1
          by_cases hthree : nextWidth q L = 3
          · have hmid := hn.2.2.2.2 1 (by omega) (by omega)
            have hvalue := hp.2.2.1
            omega
          · by_cases hfour : nextWidth q L = 4
            · have hs := hn.2.2.2.1 1 (by omega)
              rw [show nextWidth q L - 1 - 1 = 2 by omega] at hs
              have hsecond := hp.2.2.1
              have hthird := hp.2.2.2
              omega
            · omega
        unfold nextWidth at hW
        split at hW <;> omega

  have hterminal := carry_bounded q L ha.2.2.1 L (by omega)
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
  simp only [Nat.sub_zero, Nat.zero_add, hz, Nat.add_zero] at ht0

  have hg : carry q L = 0 := by
    by_cases hg0 : carry q L = 0
    · exact hg0
    · have hg1 : carry q L = 1 := by omega
      have houter := next_column_overflow_outer q L ha.1 hg1
      have hroot : q 0 = 12 ∧ carry q 1 = 1 := by omega
      have hd0 := folded_delay_update q L 0 ha.1 ha.2.2.2.1
      simp only [Nat.zero_add, Nat.sub_zero, hroot.1] at hd0
      have hdelay0 :
          extended q L (L - 1) = 2 + carry q (L - 1) := by
        omega
      have ht1 := folded_carry_transition q L 1 (by omega) ha.2.2.2.1
      simp only [show L - 1 - 1 = L - 2 by omega, hroot.2] at ht1
      have he1 := folded_emission_overflow q L 1 (by omega) hg1
      rw [hv1, hroot.2, hdelay0] at he1
      rcases hbc with ⟨hb, hc⟩ | ⟨hb, hc⟩
      · have hfirst : q 1 = 7 ∨ q 1 = 16 := by
          by_cases hh : carry q (L - 1) = 0
          · left
            omega
          · right
            omega
        have hd1 := folded_delay_update q L 1 (by omega) ha.2.2.2.1
        rw [show L - 1 - 1 = L - 2 by omega] at hd1
        change extended q L (L - 2) =
          (q 1 + carry q (L - 2)) % 10 at hd1
        have hdelay1 : extended q L (L - 2) ≤ 8 := by
          rcases hfirst with hfirst | hfirst <;> omega
        have he2 := folded_emission_overflow q L 2 (by omega) hg1
        rw [hv2] at he2
        omega
      · omega

  have he0 := folded_emission_no_overflow q L 0 ha.1 ha.2.2.2.1 hg
  simp only [Nat.sub_zero, hz, Nat.add_zero] at he0
  have hroot :
      q 0 = 1 ∧ carry q 1 = 0 ∧ carry q (L - 1) = 1 := by
    omega
  have ht1 := folded_carry_transition q L 1 (by omega) ha.2.2.2.1
  have he1 := folded_emission_no_overflow q L 1 (by omega)
    ha.2.2.2.1 hg
  simp only [show L - 1 - 1 = L - 2 by omega,
    hroot.2.1, hroot.2.2] at ht1 he1
  have hforward1 : carry q 2 = 1 := by
    change (q 1 + carry q 1) / 10 = 1
    rw [hroot.2.1]
    rcases hbc with ⟨hb, _⟩ | ⟨hb, _⟩ <;> omega
  have ht2 := folded_carry_transition q L 2 (by omega) ha.2.2.2.1
  have he2 := folded_emission_no_overflow q L 2 (by omega)
    ha.2.2.2.1 hg
  simp only [show L - 1 - 2 = L - 3 by omega] at ht2 he2

  refine ⟨hg, ?_⟩
  rcases hbc with ⟨rfl, rfl⟩ | ⟨rfl, hc⟩
  · change Prefix q L 1 15 8
    exact ⟨by omega, hroot.1, by omega, by omega⟩
  · rcases hc with rfl | rfl
    · change Prefix q L 1 16 10
      exact ⟨by omega, hroot.1, by omega, by omega⟩
    · change Prefix q L 1 16 11
      exact ⟨by omega, hroot.1, by omega, by omega⟩

#print axioms incoming_fourteen
#print axioms incoming_seven
#print axioms incoming_three

end Direct196TenSeventeenOne.AncestralInverse
