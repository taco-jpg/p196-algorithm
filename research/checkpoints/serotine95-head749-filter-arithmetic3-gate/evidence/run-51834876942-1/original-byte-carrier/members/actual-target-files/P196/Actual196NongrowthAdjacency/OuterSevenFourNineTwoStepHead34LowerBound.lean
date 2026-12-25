import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

namespace P196.Actual196NongrowthAdjacency.OuterSevenFourNineTwoStepHead34LowerBound

open DecimalDigits FoldedDecimal DecimalPrefixObstruction
open OverflowCarryNormalization CarryHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-!
Stronger public information extracted from the reviewed two-edge head34
argument. Every coefficient and carry belongs to the SAME actual rows.
The original 9f812 source and its review remain unchanged.

This separate source exposes the already-derived fourth lower bound and
third upper bound. All private helper bodies are copied byte-for-byte.
Source/API review and native acceptance remain pending.
-/

private theorem nongrowing_four_upper_one
    (x b : Nat) (_hx : x ≤ 18) (hb : b ≤ 1)
    (hcut : (x + b) / 10 = 1)
    (he : 4 = x % 10 + (x + b) % 10) : x = 12 ∧ b = 0 := by
  by_cases hsmall : x < 10
  · have hx9 : x = 9 := by omega
    have hb1 : b = 1 := by omega
    rw [hx9, hb1] at he
    change (4 : Nat) = 9 at he
    cases he
  · have hqx : x / 10 = 1 := by omega
    have hm := Nat.mod_add_div x 10
    have hm' := Nat.mod_add_div (x + b) 10
    rw [hqx] at hm
    rw [hcut] at hm'
    omega

private theorem growing_four_after_twelve
    (x b : Nat) (hx : x ≤ 18) (hb : b ≤ 1)
    (he : 4 = (x + 1) % 10 + (12 + (x + b) / 10) % 10) :
    x = 1 ∨ x = 10 := by
  by_cases hsmall : x + b < 10
  · rw [Nat.div_eq_of_lt hsmall] at he
    change 4 = (x + 1) % 10 + 2 at he
    by_cases hx9 : x = 9
    · rw [hx9] at he
      change (4 : Nat) = 2 at he
      cases he
    · have hxsmall : x + 1 < 10 := by omega
      rw [Nat.mod_eq_of_lt hxsmall] at he
      exact Or.inl (by omega)
  · have hq : (x + b) / 10 = 1 := by omega
    have hqx : (x + 1) / 10 = 1 := by omega
    rw [hq] at he
    change 4 = (x + 1) % 10 + 3 at he
    have hm := Nat.mod_add_div (x + 1) 10
    rw [hqx] at hm
    exact Or.inr (by omega)

private theorem residue_after_one_or_ten
    (x b : Nat) (hb : b ≤ 1) (hx : x = 1 ∨ x = 10) :
    (x + b) % 10 ≤ 2 := by
  have hb' : b = 0 ∨ b = 1 := by omega
  rcases hx with hx1 | hx10 <;> rcases hb' with hb0 | hb1
  · subst x
    subst b
    decide
  · subst x
    subst b
    decide
  · subst x
    subst b
    decide
  · subst x
    subst b
    decide

private theorem next_width_le_succ (q : Nat → Nat) (L : Nat) :
    nextWidth q L ≤ L + 1 := by
  unfold nextWidth
  split
  · exact Nat.le_succ L
  · exact Nat.le_refl (L + 1)

private theorem one_of_le_one_of_ne_zero
    (c : Nat) (hc : c ≤ 1) (hn : c ≠ 0) : c = 1 := by
  omega

private theorem growing_one_input
    (x c : Nat) (hx : 0 < x) (hc : c ≤ 1)
    (he : 1 + 10 * c = x + 1) : x = 10 := by
  omega

private theorem nongrowing_three_inverse
    (x b : Nat) (hb : b ≤ 1)
    (hcut : (x + b) / 10 = 0)
    (he : 3 = x % 10 + (x + b) % 10) :
    x = 1 ∧ b = 1 := by
  have hsum : x + b < 10 := by omega
  have hx : x < 10 := by omega
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hsum] at he
  omega

private theorem growing_three_inverse
    (x b : Nat) (hx : x ≤ 18) (hb : b ≤ 1)
    (hcut : (x + b) / 10 = 1)
    (he : 3 + 10 * (x / 10) = x + 1) : x = 12 := by
  by_cases hsmall : x < 10
  · rw [Nat.div_eq_of_lt hsmall] at he
    omega
  · have hq : x / 10 = 1 := by omega
    rw [hq] at he
    omega

private theorem growing_ten_after_one
    (x b : Nat) (hx : x ≤ 18) (hb : b ≤ 1)
    (he : 10 = x % 10 + (1 + (x + b) / 10) % 10) :
    (x = 9 ∧ b = 0) ∨ x = 18 := by
  by_cases hsmall : x + b < 10
  · have hxsmall : x < 10 := by omega
    rw [Nat.div_eq_of_lt hsmall, Nat.mod_eq_of_lt hxsmall] at he
    change 10 = x + 1 at he
    exact Or.inl ⟨by omega, by omega⟩
  · have hq : (x + b) / 10 = 1 := by omega
    rw [hq] at he
    change 10 = x % 10 + 2 at he
    have hr : x % 10 = 8 := by omega
    have hlarge : 10 ≤ x := by
      by_cases hlt : x < 10
      · rw [Nat.mod_eq_of_lt hlt] at hr
        omega
      · omega
    have hqx : x / 10 = 1 := by omega
    have hm := Nat.mod_add_div x 10
    rw [hr, hqx] at hm
    exact Or.inr (by omega)

private theorem growing_ten_after_ten
    (x b : Nat) (hx : x ≤ 18) (hb : b ≤ 1)
    (he : 10 = (x + 1) % 10 + (10 + (x + b) / 10) % 10) :
    x = 18 := by
  by_cases hsmall : x + b < 10
  · rw [Nat.div_eq_of_lt hsmall] at he
    change 10 = (x + 1) % 10 at he
    have hm := Nat.mod_lt (x + 1) (by decide : 0 < 10)
    omega
  · have hq : (x + b) / 10 = 1 := by omega
    have hqx : (x + 1) / 10 = 1 := by omega
    rw [hq] at he
    change 10 = (x + 1) % 10 + 1 at he
    have hm := Nat.mod_add_div (x + 1) 10
    rw [hqx] at hm
    omega

private theorem residue_after_nine_or_eighteen
    (x b : Nat) (hb : b ≤ 1)
    (hx : (x = 9 ∧ b = 0) ∨ x = 18) :
    8 ≤ (x + b) % 10 := by
  rcases hx with ⟨hx9, hb0⟩ | hx18
  · subst x
    subst b
    decide
  · have hbcases : b = 0 ∨ b = 1 := by omega
    subst x
    rcases hbcases with hb0 | hb1
    · subst b
      decide
    · subst b
      decide

private theorem output_head_one_second_le_ten
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (hL : 2 ≤ L) (h0 : nextColumns q L 0 = 1) :
    nextColumns q L 1 ≤ 10 := by
  have hi1 : 1 < L := Nat.lt_of_lt_of_le (by decide : 1 < 2) hL
  by_cases hc0 : carry q L = 0
  · have hge := no_overflow_outer_ge_two q L ha hc0
    rw [h0] at hge
    exact False.elim ((by decide : ¬ (2 : Nat) ≤ 1) hge)
  · have hcBound := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
    have hc1 : carry q L = 1 := one_of_le_one_of_ne_zero _ hcBound hc0
    have houter := next_column_overflow_outer q L ha.1 hc1
    rw [h0] at houter
    have hlBound := carry_bounded q L ha.2.2.1 1 (Nat.le_of_lt hi1)
    have hq0 : q 0 = 10 := growing_one_input (q 0) (carry q 1)
      ha.2.1 hlBound houter
    have hb := carry_bounded q L ha.2.2.1 (L - 1) (Nat.sub_le L 1)
    have hbsmall : carry q (L - 1) < 10 :=
      Nat.lt_of_le_of_lt hb (by decide : 1 < 10)
    have hd := folded_delay_update q L 0 ha.1 ha.2.2.2.1
    change extended q L (L - 1) =
      (q 0 + carry q (L - 1)) % 10 at hd
    rw [hq0] at hd
    have hdelay : extended q L (L - 1) ≤ 1 := by
      rw [hd]
      simpa only [Nat.add_mod, Nat.mod_self, Nat.zero_add,
        Nat.mod_eq_of_lt hbsmall] using hb
    have he := folded_emission_overflow q L 1 hi1 hc1
    have hl : (q 1 + carry q 1) % 10 ≤ 9 :=
      Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 10))
    rw [he]
    exact Nat.add_le_add hl hdelay

/-- Two genuine predecessors forbid the two incoming head34 profiles. -/
theorem two_step_head34_coefficient_bounds
    (f : Nat → Nat) (L : Nat) (ha : Admissible L f)
    (hW : 5 ≤ (iterPairs f L 2).1)
    (h0 : (iterPairs f L 2).2 0 = 3)
    (h1 : (iterPairs f L 2).2 1 = 4) :
    ((iterPairs f L 2).2 2 = 10 → 8 ≤ (iterPairs f L 2).2 3) ∧
      (iterPairs f L 2).2 2 ≤ 11 := by
  let E : Nat × (Nat → Nat) := (nextWidth f L, nextColumns f L)
  have haE : Admissible E.1 E.2 := iterPairs_admissible f L 1 ha
  have hEupper : E.1 ≤ L + 1 := next_width_le_succ f L
  have hPupper : (iterPairs f L 2).1 ≤ E.1 + 1 :=
    next_width_le_succ E.2 E.1
  have hE4 : 4 ≤ E.1 := Nat.le_of_succ_le_succ (Nat.le_trans hW hPupper)
  have hL3 : 3 ≤ L := Nat.le_of_succ_le_succ (Nat.le_trans hE4 hEupper)
  have hi1 : 1 < E.1 := Nat.lt_of_lt_of_le (by decide : 1 < 4) hE4
  have hi2 : 2 < E.1 := Nat.lt_of_lt_of_le (by decide : 2 < 4) hE4
  have hi3 : 3 < E.1 := Nat.lt_of_lt_of_le (by decide : 3 < 4) hE4
  have hp0 : nextColumns E.2 E.1 0 = 3 := h0
  have hp1 : nextColumns E.2 E.1 1 = 4 := h1
  have hb1 := carry_bounded E.2 E.1 haE.2.2.1 (E.1 - 1) (Nat.sub_le E.1 1)
  have hb2 := carry_bounded E.2 E.1 haE.2.2.1 (E.1 - 2) (Nat.sub_le E.1 2)
  have hb3 := carry_bounded E.2 E.1 haE.2.2.1 (E.1 - 3) (Nat.sub_le E.1 3)
  have hcut0 : carry E.2 E.1 =
      (E.2 0 + carry E.2 (E.1 - 1)) / 10 :=
    (folded_carry_transition E.2 E.1 0 haE.1 haE.2.2.2.1).2
  by_cases hc0 : carry E.2 E.1 = 0
  · rw [hc0] at hcut0
    have he0 := folded_emission_no_overflow E.2 E.1 0 haE.1 haE.2.2.2.1 hc0
    rw [hp0] at he0
    change 3 = E.2 0 % 10 + (E.2 0 + carry E.2 (E.1 - 1)) % 10 at he0
    obtain ⟨hE0, hback1⟩ := nongrowing_three_inverse
      (E.2 0) (carry E.2 (E.1 - 1)) hb1 hcut0.symm he0
    have hlow1 : carry E.2 1 = 0 := by simp [carry, hE0]
    have hcut1 := (folded_carry_transition E.2 E.1 1 hi1 haE.2.2.2.1).2
    rw [Nat.sub_sub E.1 1 1, hback1] at hcut1
    have he1 := folded_emission_no_overflow E.2 E.1 1 hi1 haE.2.2.2.1 hc0
    rw [Nat.sub_sub E.1 1 1, hp1, hlow1] at he1
    change 4 = E.2 1 % 10 + (E.2 1 + carry E.2 (E.1 - 2)) % 10 at he1
    have hE1 : E.2 1 = 12 := (nongrowing_four_upper_one
      (E.2 1) (carry E.2 (E.1 - 2)) (haE.2.2.1 1 hi1) hb2 hcut1.symm he1).1
    have hbound := output_head_one_second_le_ten f L ha
      (Nat.le_trans (by decide : 2 ≤ 3) hL3) hE0
    change E.2 1 ≤ 10 at hbound
    rw [hE1] at hbound
    exact False.elim ((by decide : ¬ (12 : Nat) ≤ 10) hbound)
  · have hcBound := carry_bounded E.2 E.1 haE.2.2.1 E.1 (Nat.le_refl E.1)
    have hc1 : carry E.2 E.1 = 1 := one_of_le_one_of_ne_zero _ hcBound hc0
    rw [hc1] at hcut0
    have houter := next_column_overflow_outer E.2 E.1 haE.1 hc1
    rw [hp0] at houter
    change 3 + 10 * (E.2 0 / 10) = E.2 0 + 1 at houter
    have hE0 : E.2 0 = 12 := growing_three_inverse
      (E.2 0) (carry E.2 (E.1 - 1)) (haE.2.2.1 0 haE.1)
      hb1 hcut0.symm houter
    have hlow1 : carry E.2 1 = 1 := by simp [carry, hE0]
    have hcut1 := (folded_carry_transition E.2 E.1 1 hi1 haE.2.2.2.1).2
    rw [Nat.sub_sub E.1 1 1] at hcut1
    have hdelay0 := folded_delay_update E.2 E.1 0 haE.1 haE.2.2.2.1
    change extended E.2 E.1 (E.1 - 1) =
      (E.2 0 + carry E.2 (E.1 - 1)) % 10 at hdelay0
    have he1 := folded_emission_overflow E.2 E.1 1 hi1 hc1
    rw [hp1, hdelay0, hlow1, hE0, hcut1] at he1
    have hE1cases : E.2 1 = 1 ∨ E.2 1 = 10 :=
      growing_four_after_twelve (E.2 1) (carry E.2 (E.1 - 2))
        (haE.2.2.1 1 hi1) hb2 he1
    have hdelay1 := folded_delay_update E.2 E.1 1 hi1 haE.2.2.2.1
    rw [Nat.sub_sub E.1 1 1] at hdelay1
    have he2 := folded_emission_overflow E.2 E.1 2 hi2 hc1
    rw [hdelay1] at he2
    have hr : (E.2 1 + carry E.2 (E.1 - 2)) % 10 ≤ 2 :=
      residue_after_one_or_ten (E.2 1) (carry E.2 (E.1 - 2)) hb2 hE1cases
    have hl : (E.2 2 + carry E.2 2) % 10 ≤ 9 :=
      Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 10))
    have hP2bound : (iterPairs f L 2).2 2 ≤ 11 := by
      change nextColumns E.2 E.1 2 ≤ 11
      rw [he2]
      exact Nat.add_le_add hl hr
    refine ⟨?_, ?_⟩
    · intro hten
      have hcut2 := (folded_carry_transition E.2 E.1 2 hi2 haE.2.2.2.1).2
      rw [Nat.sub_sub E.1 1 2] at hcut2
      have hE2 : (E.2 2 = 9 ∧ carry E.2 (E.1 - 3) = 0) ∨ E.2 2 = 18 := by
        rcases hE1cases with hE1one | hE1ten
        · have hlow2 : carry E.2 2 = 0 := by simp [carry, hE0, hE1one]
          have h := he2
          change (iterPairs f L 2).2 2 =
            (E.2 2 + carry E.2 2) % 10 +
              (E.2 1 + carry E.2 (E.1 - 2)) % 10 at h
          rw [hten, hlow2, hE1one, hcut2] at h
          change 10 = E.2 2 % 10 +
            (1 + (E.2 2 + carry E.2 (E.1 - 3)) / 10) % 10 at h
          exact growing_ten_after_one (E.2 2) (carry E.2 (E.1 - 3))
            (haE.2.2.1 2 hi2) hb3 h
        · have hlow2 : carry E.2 2 = 1 := by simp [carry, hE0, hE1ten]
          have h := he2
          change (iterPairs f L 2).2 2 =
            (E.2 2 + carry E.2 2) % 10 +
              (E.2 1 + carry E.2 (E.1 - 2)) % 10 at h
          rw [hten, hlow2, hE1ten, hcut2] at h
          exact Or.inr (growing_ten_after_ten
            (E.2 2) (carry E.2 (E.1 - 3)) (haE.2.2.1 2 hi2) hb3 h)
      have hres : 8 ≤ (E.2 2 + carry E.2 (E.1 - 3)) % 10 :=
        residue_after_nine_or_eighteen (E.2 2) (carry E.2 (E.1 - 3)) hb3 hE2
      have hdelay2 := folded_delay_update E.2 E.1 2 hi2 haE.2.2.2.1
      rw [Nat.sub_sub E.1 1 2] at hdelay2
      have he3 := folded_emission_overflow E.2 E.1 3 hi3 hc1
      rw [hdelay2] at he3
      have hP3bound : 8 ≤ (iterPairs f L 2).2 3 := by
        change 8 ≤ nextColumns E.2 E.1 3
        rw [he3]
        exact Nat.le_trans hres (Nat.le_add_left _ _)
      exact hP3bound
    · exact hP2bound

#print axioms P196.Actual196NongrowthAdjacency.OuterSevenFourNineTwoStepHead34LowerBound.two_step_head34_coefficient_bounds

private theorem head34_fifth_one_width
    (p : Nat → Nat) (W : Nat) (ha : Admissible W p)
    (hW : 5 ≤ W) (h0 : p 0 = 3) (h1 : p 1 = 4)
    (h4 : p 4 = 1) : 7 ≤ W := by
  have hne5 : W ≠ 5 := by
    intro hw
    subst W
    have hs := ha.2.2.2.1 0 (by decide)
    change p 0 = p 4 at hs
    rw [h0, h4] at hs
    cases hs
  have hne6 : W ≠ 6 := by
    intro hw
    subst W
    have hs := ha.2.2.2.1 1 (by decide)
    change p 1 = p 4 at hs
    rw [h1, h4] at hs
    cases hs
  omega

private theorem growing_nine_after_nine_eighteen_ne_eleven
    (x l b t : Nat) (hl : l ≤ 1) (hb : b ≤ 1)
    (ht : t = 9 ∨ t = 18)
    (he : 9 = (x + l) % 10 + (t + (x + b) / 10) % 10) : x ≠ 11 := by
  intro hx
  rw [hx] at he
  have hqb : (11 + b) / 10 = 1 := by omega
  have hql : (11 + l) / 10 = 1 := by omega
  have hm := Nat.mod_add_div (11 + l) 10
  rw [hql] at hm
  have hml : (11 + l) % 10 = 1 + l := by omega
  rw [hqb, hml] at he
  rcases ht with hnine | heighteen
  · rw [hnine] at he
    change 9 = (1 + l) + 0 at he
    omega
  · rw [heighteen] at he
    change 9 = (1 + l) + 9 at he
    omega

private theorem growing_one_next_delayed_residue_le_two
    (x y l b c : Nat) (hx : x ≤ 18) (hy : y ≤ 18)
    (hl : l ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hxne : x ≠ 11) (hcut : (y + c) / 10 = b)
    (he : 1 = (y + (x + l) / 10) % 10 + (x + b) % 10) :
    (y + c) % 10 ≤ 2 := by
  have hq : (x + l) / 10 ≤ 1 := by omega
  by_cases hb0 : b = 0
  · have hsum : y + c < 10 := by omega
    by_cases hy9 : y = 9
    · have hq1 : (x + l) / 10 = 1 := by
        by_cases hq0 : (x + l) / 10 = 0
        · have hh := he
          rw [hb0, hy9, hq0] at hh
          change 1 = 9 + x % 10 at hh
          omega
        · omega
      have hh := he
      rw [hb0, hy9, hq1] at hh
      simp only [Nat.add_zero, Nat.zero_add] at hh
      have hxlo : 9 ≤ x := by omega
      by_cases hx9 : x = 9
      · rw [hx9] at hh
        cases hh
      · have hqx : x / 10 = 1 := by omega
        have hm := Nat.mod_add_div x 10
        rw [hqx] at hm
        have hx11 : x = 11 := by omega
        exact False.elim (hxne hx11)
    · have hsmall : y + (x + l) / 10 < 10 := by omega
      have hh := he
      rw [hb0, Nat.mod_eq_of_lt hsmall] at hh
      have hy1 : y ≤ 1 := by omega
      exact Nat.le_trans (Nat.le_of_eq (Nat.mod_eq_of_lt hsum))
        (by omega : y + c ≤ 2)
  · have hb1 : b = 1 := by omega
    have hcy : (y + c) / 10 = 1 := hcut.trans hb1
    by_cases hy9 : y = 9
    · have hc1 : c = 1 := by omega
      have hz : (y + c) % 10 = 0 := by rw [hy9, hc1]
      exact Nat.le_trans (Nat.le_of_eq hz) (by decide : 0 ≤ 2)
    · have hy10 : 10 ≤ y := by omega
      have hqsum : (y + (x + l) / 10) / 10 = 1 := by omega
      have hm := Nat.mod_add_div (y + (x + l) / 10) 10
      rw [hqsum] at hm
      have hy11 : y ≤ 11 := by omega
      have hmc := Nat.mod_add_div (y + c) 10
      rw [hcy] at hmc
      omega

theorem two_step_head34_nine_one_sixth_le_eleven
    (f : Nat → Nat) (L : Nat) (ha : Admissible L f)
    (hW : 5 ≤ (iterPairs f L 2).1)
    (h0 : (iterPairs f L 2).2 0 = 3)
    (h1 : (iterPairs f L 2).2 1 = 4) :
    (iterPairs f L 2).2 2 = 10 → (iterPairs f L 2).2 3 = 9 →
      (iterPairs f L 2).2 4 = 1 → (iterPairs f L 2).2 5 ≤ 11 := by
  intro hten hnine hone
  let E : Nat × (Nat → Nat) := (nextWidth f L, nextColumns f L)
  have haE : Admissible E.1 E.2 := iterPairs_admissible f L 1 ha
  have hEupper : E.1 ≤ L + 1 := next_width_le_succ f L
  have hPupper : (iterPairs f L 2).1 ≤ E.1 + 1 :=
    next_width_le_succ E.2 E.1
  have hE4 : 4 ≤ E.1 := Nat.le_of_succ_le_succ (Nat.le_trans hW hPupper)
  have hL3 : 3 ≤ L := Nat.le_of_succ_le_succ (Nat.le_trans hE4 hEupper)
  have hi1 : 1 < E.1 := Nat.lt_of_lt_of_le (by decide : 1 < 4) hE4
  have hi2 : 2 < E.1 := Nat.lt_of_lt_of_le (by decide : 2 < 4) hE4
  have hi3 : 3 < E.1 := Nat.lt_of_lt_of_le (by decide : 3 < 4) hE4
  have hp0 : nextColumns E.2 E.1 0 = 3 := h0
  have hp1 : nextColumns E.2 E.1 1 = 4 := h1
  have hb1 := carry_bounded E.2 E.1 haE.2.2.1 (E.1 - 1) (Nat.sub_le E.1 1)
  have hb2 := carry_bounded E.2 E.1 haE.2.2.1 (E.1 - 2) (Nat.sub_le E.1 2)
  have hb3 := carry_bounded E.2 E.1 haE.2.2.1 (E.1 - 3) (Nat.sub_le E.1 3)
  have hcut0 : carry E.2 E.1 =
      (E.2 0 + carry E.2 (E.1 - 1)) / 10 :=
    (folded_carry_transition E.2 E.1 0 haE.1 haE.2.2.2.1).2
  by_cases hc0 : carry E.2 E.1 = 0
  · rw [hc0] at hcut0
    have he0 := folded_emission_no_overflow E.2 E.1 0 haE.1 haE.2.2.2.1 hc0
    rw [hp0] at he0
    change 3 = E.2 0 % 10 + (E.2 0 + carry E.2 (E.1 - 1)) % 10 at he0
    obtain ⟨hE0, hback1⟩ := nongrowing_three_inverse
      (E.2 0) (carry E.2 (E.1 - 1)) hb1 hcut0.symm he0
    have hlow1 : carry E.2 1 = 0 := by simp [carry, hE0]
    have hcut1 := (folded_carry_transition E.2 E.1 1 hi1 haE.2.2.2.1).2
    rw [Nat.sub_sub E.1 1 1, hback1] at hcut1
    have he1 := folded_emission_no_overflow E.2 E.1 1 hi1 haE.2.2.2.1 hc0
    rw [Nat.sub_sub E.1 1 1, hp1, hlow1] at he1
    change 4 = E.2 1 % 10 + (E.2 1 + carry E.2 (E.1 - 2)) % 10 at he1
    have hE1 : E.2 1 = 12 := (nongrowing_four_upper_one
      (E.2 1) (carry E.2 (E.1 - 2)) (haE.2.2.1 1 hi1) hb2 hcut1.symm he1).1
    have hbound := output_head_one_second_le_ten f L ha
      (Nat.le_trans (by decide : 2 ≤ 3) hL3) hE0
    change E.2 1 ≤ 10 at hbound
    rw [hE1] at hbound
    exact False.elim ((by decide : ¬ (12 : Nat) ≤ 10) hbound)
  · have hcBound := carry_bounded E.2 E.1 haE.2.2.1 E.1 (Nat.le_refl E.1)
    have hc1 : carry E.2 E.1 = 1 := one_of_le_one_of_ne_zero _ hcBound hc0
    rw [hc1] at hcut0
    have houter := next_column_overflow_outer E.2 E.1 haE.1 hc1
    rw [hp0] at houter
    change 3 + 10 * (E.2 0 / 10) = E.2 0 + 1 at houter
    have hE0 : E.2 0 = 12 := growing_three_inverse
      (E.2 0) (carry E.2 (E.1 - 1)) (haE.2.2.1 0 haE.1)
      hb1 hcut0.symm houter
    have hlow1 : carry E.2 1 = 1 := by simp [carry, hE0]
    have hcut1 := (folded_carry_transition E.2 E.1 1 hi1 haE.2.2.2.1).2
    rw [Nat.sub_sub E.1 1 1] at hcut1
    have hdelay0 := folded_delay_update E.2 E.1 0 haE.1 haE.2.2.2.1
    change extended E.2 E.1 (E.1 - 1) =
      (E.2 0 + carry E.2 (E.1 - 1)) % 10 at hdelay0
    have he1 := folded_emission_overflow E.2 E.1 1 hi1 hc1
    rw [hp1, hdelay0, hlow1, hE0, hcut1] at he1
    have hE1cases : E.2 1 = 1 ∨ E.2 1 = 10 :=
      growing_four_after_twelve (E.2 1) (carry E.2 (E.1 - 2))
        (haE.2.2.1 1 hi1) hb2 he1
    have hdelay1 := folded_delay_update E.2 E.1 1 hi1 haE.2.2.2.1
    rw [Nat.sub_sub E.1 1 1] at hdelay1
    have he2 := folded_emission_overflow E.2 E.1 2 hi2 hc1
    rw [hdelay1] at he2
    have hcut2 := (folded_carry_transition E.2 E.1 2 hi2 haE.2.2.2.1).2
    rw [Nat.sub_sub E.1 1 2] at hcut2
    have hE2 : (E.2 2 = 9 ∧ carry E.2 (E.1 - 3) = 0) ∨ E.2 2 = 18 := by
      rcases hE1cases with hE1one | hE1ten
      · have hlow2 : carry E.2 2 = 0 := by simp [carry, hE0, hE1one]
        have h := he2
        change (iterPairs f L 2).2 2 =
          (E.2 2 + carry E.2 2) % 10 +
            (E.2 1 + carry E.2 (E.1 - 2)) % 10 at h
        rw [hten, hlow2, hE1one, hcut2] at h
        change 10 = E.2 2 % 10 +
          (1 + (E.2 2 + carry E.2 (E.1 - 3)) / 10) % 10 at h
        exact growing_ten_after_one (E.2 2) (carry E.2 (E.1 - 3))
          (haE.2.2.1 2 hi2) hb3 h
      · have hlow2 : carry E.2 2 = 1 := by simp [carry, hE0, hE1ten]
        have h := he2
        change (iterPairs f L 2).2 2 =
          (E.2 2 + carry E.2 2) % 10 +
            (E.2 1 + carry E.2 (E.1 - 2)) % 10 at h
        rw [hten, hlow2, hE1ten, hcut2] at h
        exact Or.inr (growing_ten_after_ten
          (E.2 2) (carry E.2 (E.1 - 3)) (haE.2.2.1 2 hi2) hb3 h)
    have haP : Admissible (iterPairs f L 2).1 (iterPairs f L 2).2 :=
      iterPairs_admissible f L 2 ha
    have hPW7 : 7 ≤ (iterPairs f L 2).1 :=
      head34_fifth_one_width (iterPairs f L 2).2 (iterPairs f L 2).1
        haP hW h0 h1 hone
    have hE6 : 6 ≤ E.1 := Nat.le_of_succ_le_succ (Nat.le_trans hPW7 hPupper)
    have hi4 : 4 < E.1 := Nat.lt_of_lt_of_le (by decide : 4 < 6) hE6
    have hi5 : 5 < E.1 := Nat.lt_of_lt_of_le (by decide : 5 < 6) hE6
    have hb4 := carry_bounded E.2 E.1 haE.2.2.1 (E.1 - 4) (Nat.sub_le E.1 4)
    have hb5 := carry_bounded E.2 E.1 haE.2.2.1 (E.1 - 5) (Nat.sub_le E.1 5)
    have hl3 := carry_bounded E.2 E.1 haE.2.2.1 3 (Nat.le_of_lt hi3)
    have hE2simple : E.2 2 = 9 ∨ E.2 2 = 18 := by
      rcases hE2 with hnine | heighteen
      · exact Or.inl hnine.1
      · exact Or.inr heighteen
    have hcut3 := (folded_carry_transition E.2 E.1 3 hi3 haE.2.2.2.1).2
    rw [Nat.sub_sub E.1 1 3] at hcut3
    have hdelay2 := folded_delay_update E.2 E.1 2 hi2 haE.2.2.2.1
    rw [Nat.sub_sub E.1 1 2] at hdelay2
    have he3 := folded_emission_overflow E.2 E.1 3 hi3 hc1
    rw [hdelay2] at he3
    change (iterPairs f L 2).2 3 =
      (E.2 3 + carry E.2 3) % 10 +
        (E.2 2 + carry E.2 (E.1 - 3)) % 10 at he3
    rw [hnine, hcut3] at he3
    have hE3ne : E.2 3 ≠ 11 := growing_nine_after_nine_eighteen_ne_eleven
      (E.2 3) (carry E.2 3) (carry E.2 (E.1 - 4)) (E.2 2)
      hl3 hb4 hE2simple he3
    have hcut4 := (folded_carry_transition E.2 E.1 4 hi4 haE.2.2.2.1).2
    rw [Nat.sub_sub E.1 1 4] at hcut4
    have hdelay3 := folded_delay_update E.2 E.1 3 hi3 haE.2.2.2.1
    rw [Nat.sub_sub E.1 1 3] at hdelay3
    have he4 := folded_emission_overflow E.2 E.1 4 hi4 hc1
    rw [hdelay3] at he4
    change (iterPairs f L 2).2 4 =
      (E.2 4 + (E.2 3 + carry E.2 3) / 10) % 10 +
        (E.2 3 + carry E.2 (E.1 - 4)) % 10 at he4
    rw [hone] at he4
    have hres := growing_one_next_delayed_residue_le_two
      (E.2 3) (E.2 4) (carry E.2 3)
      (carry E.2 (E.1 - 4)) (carry E.2 (E.1 - 5))
      (haE.2.2.1 3 hi3) (haE.2.2.1 4 hi4)
      hl3 hb4 hb5 hE3ne hcut4.symm he4
    have hdelay4 := folded_delay_update E.2 E.1 4 hi4 haE.2.2.2.1
    rw [Nat.sub_sub E.1 1 4] at hdelay4
    have he5 := folded_emission_overflow E.2 E.1 5 hi5 hc1
    rw [hdelay4] at he5
    have hleft : (E.2 5 + carry E.2 5) % 10 ≤ 9 :=
      Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 10))
    change nextColumns E.2 E.1 5 ≤ 11
    rw [he5]
    exact Nat.add_le_add hleft hres

#print axioms P196.Actual196NongrowthAdjacency.OuterSevenFourNineTwoStepHead34LowerBound.two_step_head34_nine_one_sixth_le_eleven

end P196.Actual196NongrowthAdjacency.OuterSevenFourNineTwoStepHead34LowerBound
