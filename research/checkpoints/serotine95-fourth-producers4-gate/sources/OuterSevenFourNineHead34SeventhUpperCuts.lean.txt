import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction
import P196.Actual196NongrowthAdjacency.GrowingNineUpperCutBoundary

namespace P196.Actual196NongrowthAdjacency.OuterSevenFourNineHead34SeventhUpperCuts

open DecimalDigits FoldedDecimal DecimalPrefixObstruction
open OverflowCarryNormalization CarryHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-!
New SAME-row information beyond the accepted two-step head34 bounds.
The accepted lower34 module remains unchanged. Eleven private helper
bodies and the incoming-head construction are reused with exact provenance.
No native compilation, replay, or audit has been run for this source.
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


private theorem growing_nine_after_profile
    (x l b t : Nat) (hx : x ≤ 18) (hl : l ≤ 1) (hb : b ≤ 1)
    (ht : (t = 9 ∧ (x + b) / 10 = 0) ∨ (t = 18 ∧ l = 1))
    (he : 9 = (x + l) % 10 + (t + (x + b) / 10) % 10) :
    x = 0 ∨ (x = 9 ∧ l = 1) := by
  rcases ht with ⟨ht9, hq0⟩ | ⟨ht18, hl1⟩
  · rw [ht9, hq0] at he
    change 9 = (x + l) % 10 + 9 at he
    have hm : (x + l) % 10 = 0 := by omega
    have hx9 : x ≤ 9 := by omega
    by_cases hs : x + l < 10
    · rw [Nat.mod_eq_of_lt hs] at hm
      exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, by omega⟩
  · rw [ht18, hl1] at he
    by_cases hs : x + b < 10
    · rw [Nat.div_eq_of_lt hs] at he
      change 9 = (x + 1) % 10 + 8 at he
      by_cases hx9 : x = 9
      · rw [hx9] at he
        cases he
      · have hsmall : x + 1 < 10 := by omega
        rw [Nat.mod_eq_of_lt hsmall] at he
        exact Or.inl (by omega)
    · have hq : (x + b) / 10 = 1 := by omega
      have hqx : (x + 1) / 10 = 1 := by omega
      rw [hq] at he
      change 9 = (x + 1) % 10 + 9 at he
      have hm := Nat.mod_add_div (x + 1) 10
      rw [hqx] at hm
      exact Or.inr ⟨by omega, hl1⟩

private theorem growing_one_after_zero_profile
    (x b : Nat) (hx : x ≤ 18) (hb : b ≤ 1)
    (he : 1 = x % 10 + ((x + b) / 10) % 10) :
    x = 1 ∨ x = 10 := by
  by_cases hs : x + b < 10
  · have hxsmall : x < 10 := by omega
    rw [Nat.div_eq_of_lt hs, Nat.mod_eq_of_lt hxsmall] at he
    exact Or.inl (by omega)
  · have hq : (x + b) / 10 = 1 := by omega
    rw [hq] at he
    have hm := Nat.mod_add_div x 10
    exact Or.inr (by omega)

private theorem growing_one_after_nine_profile
    (x b : Nat) (hx : x ≤ 18) (hb : b ≤ 1)
    (he : 1 = (x + 1) % 10 + (9 + (x + b) / 10) % 10) :
    x = 10 := by
  by_cases hs : x + b < 10
  · rw [Nat.div_eq_of_lt hs] at he
    change 1 = (x + 1) % 10 + 9 at he
    omega
  · have hq : (x + b) / 10 = 1 := by omega
    have hqx : (x + 1) / 10 = 1 := by omega
    rw [hq] at he
    change 1 = (x + 1) % 10 + 0 at he
    have hm := Nat.mod_add_div (x + 1) 10
    rw [hqx] at hm
    omega

private theorem growing_nine_after_one_ten_profile
    (x b t : Nat) (hx : x ≤ 18) (hb : b ≤ 1)
    (ht : t = 1 ∨ t = 10)
    (he : 9 = (x + t / 10) % 10 + (t + (x + b) / 10) % 10) :
    x = 8 ∨ x = 17 := by
  rcases ht with ht1 | ht10
  · rw [ht1] at he
    change 9 = x % 10 + (1 + (x + b) / 10) % 10 at he
    by_cases hs : x + b < 10
    · have hxsmall : x < 10 := by omega
      rw [Nat.div_eq_of_lt hs, Nat.mod_eq_of_lt hxsmall] at he
      exact Or.inl (by omega)
    · have hq : (x + b) / 10 = 1 := by omega
      rw [hq] at he
      have hm := Nat.mod_add_div x 10
      exact Or.inr (by omega)
  · rw [ht10] at he
    change 9 = (x + 1) % 10 + (10 + (x + b) / 10) % 10 at he
    by_cases hs : x + b < 10
    · rw [Nat.div_eq_of_lt hs] at he
      change 9 = (x + 1) % 10 + 0 at he
      have hm := Nat.mod_add_div (x + 1) 10
      exact Or.inl (by omega)
    · have hq : (x + b) / 10 = 1 := by omega
      have hqx : (x + 1) / 10 = 1 := by omega
      rw [hq] at he
      change 9 = (x + 1) % 10 + 1 at he
      have hm := Nat.mod_add_div (x + 1) 10
      rw [hqx] at hm
      exact Or.inr (by omega)

private theorem growing_max_after_eight_seventeen
    (x y c d l : Nat) (hx : x = 8 ∨ x = 17)
    (hy : y ≤ 18) (hc : c ≤ 1) (hd : d ≤ 1) (hl : l ≤ 1)
    (hcut : (y + d) / 10 = c)
    (he : 18 = (y + (x + l) / 10) % 10 + (x + c) % 10) :
    x = 8 ∧ y = 9 ∧ c = 1 ∧ d = 1 := by
  have hleft : (y + (x + l) / 10) % 10 ≤ 9 :=
    Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 10))
  rcases hx with hx8 | hx17
  · have hlow : (x + l) / 10 = 0 := by rw [hx8]; omega
    have hsmall : x + c < 10 := by omega
    rw [hlow, Nat.add_zero, Nat.mod_eq_of_lt hsmall, hx8] at he
    have hmod : y % 10 ≤ 9 :=
      Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 10))
    have hc1 : c = 1 := by omega
    have hm := Nat.mod_add_div y 10
    have hy9 : y = 9 := by omega
    exact ⟨hx8, hy9, hc1, by omega⟩
  · have hq : (x + c) / 10 = 1 := by omega
    have hm := Nat.mod_add_div (x + c) 10
    rw [hq] at hm
    omega

private theorem head34_max_seventh_width
    (p : Nat → Nat) (W : Nat) (ha : Admissible W p)
    (hW : 7 ≤ W) (h0 : p 0 = 3) (h1 : p 1 = 4)
    (h6 : p 6 = 18) : 9 ≤ W := by
  have hn7 : W ≠ 7 := by
    intro hw
    subst W
    have hs := ha.2.2.2.1 0 (by decide)
    change p 0 = p 6 at hs
    rw [h0, h6] at hs
    cases hs
  have hn8 : W ≠ 8 := by
    intro hw
    subst W
    have hs := ha.2.2.2.1 1 (by decide)
    change p 1 = p 6 at hs
    rw [h1, h6] at hs
    cases hs
  omega

private theorem eighteen_low_bit_quotient
    (c : Nat) (hc : c ≤ 1) : (18 + c) / 10 = 1 := by
  omega

private theorem zero_low_bit_quotient
    (c : Nat) (hc : c ≤ 1) : (0 + c) / 10 = 0 := by
  omega

private theorem one_ten_low_quotient
    (x c : Nat) (hc : c ≤ 1) (hx : x = 1 ∨ x = 10) :
    (x + c) / 10 = x / 10 := by
  rcases hx with hx1 | hx10
  · rw [hx1]
    omega
  · rw [hx10]
    omega

private theorem eight_low_bit_quotient
    (c : Nat) (hc : c ≤ 1) : (8 + c) / 10 = 0 := by
  omega

private theorem two_step_head34_nine_one_nine_eighteen_core
    (f : Nat → Nat) (L : Nat) (ha : Admissible L f)
    (hW : 5 ≤ (iterPairs f L 2).1)
    (h0 : (iterPairs f L 2).2 0 = 3)
    (h1 : (iterPairs f L 2).2 1 = 4) :
    (iterPairs f L 2).2 2 = 10 → (iterPairs f L 2).2 3 = 9 →
      (iterPairs f L 2).2 4 = 1 → (iterPairs f L 2).2 5 = 9 →
      (iterPairs f L 2).2 6 = 18 → (iterPairs f L 2).2 7 ≤ 9 ∧
        carry (iterPairs f L 2).2 ((iterPairs f L 2).1 - 7) = 0 := by
  intro hten hnine hone hnine5 heighteen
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
    have hPW9 : 9 ≤ (iterPairs f L 2).1 :=
      head34_max_seventh_width (iterPairs f L 2).2 (iterPairs f L 2).1
        haP hPW7 h0 h1 heighteen
    have hE8 : 8 ≤ E.1 :=
      Nat.le_of_succ_le_succ (Nat.le_trans hPW9 hPupper)
    have hi4 : 4 < E.1 := Nat.lt_of_lt_of_le (by decide : 4 < 8) hE8
    have hi5 : 5 < E.1 := Nat.lt_of_lt_of_le (by decide : 5 < 8) hE8
    have hi6 : 6 < E.1 := Nat.lt_of_lt_of_le (by decide : 6 < 8) hE8
    have hi7 : 7 < E.1 := Nat.lt_of_lt_of_le (by decide : 7 < 8) hE8
    have hb4 := carry_bounded E.2 E.1 haE.2.2.1 (E.1 - 4) (Nat.sub_le E.1 4)
    have hb5 := carry_bounded E.2 E.1 haE.2.2.1 (E.1 - 5) (Nat.sub_le E.1 5)
    have hb6 := carry_bounded E.2 E.1 haE.2.2.1 (E.1 - 6) (Nat.sub_le E.1 6)
    have hb7 := carry_bounded E.2 E.1 haE.2.2.1 (E.1 - 7) (Nat.sub_le E.1 7)
    have hl2 := carry_bounded E.2 E.1 haE.2.2.1 2 (Nat.le_of_lt hi2)
    have hl3 := carry_bounded E.2 E.1 haE.2.2.1 3 (Nat.le_of_lt hi3)
    have hl4 := carry_bounded E.2 E.1 haE.2.2.1 4 (Nat.le_of_lt hi4)
    have hl5 := carry_bounded E.2 E.1 haE.2.2.1 5 (Nat.le_of_lt hi5)
    have hcut3 := (folded_carry_transition E.2 E.1 3 hi3 haE.2.2.2.1).2
    rw [Nat.sub_sub E.1 1 3] at hcut3
    have hE2profile :
        (E.2 2 = 9 ∧ (E.2 3 + carry E.2 (E.1 - 4)) / 10 = 0) ∨
          (E.2 2 = 18 ∧ carry E.2 3 = 1) := by
      rcases hE2 with ⟨hE29, hupper3⟩ | hE218
      · exact Or.inl ⟨hE29, hcut3.symm.trans hupper3⟩
      · have hlow3 : carry E.2 3 = 1 := by
          change (E.2 2 + carry E.2 2) / 10 = 1
          rw [hE218]
          exact eighteen_low_bit_quotient (carry E.2 2) hl2
        exact Or.inr ⟨hE218, hlow3⟩
    have hdelay2 := folded_delay_update E.2 E.1 2 hi2 haE.2.2.2.1
    rw [Nat.sub_sub E.1 1 2] at hdelay2
    have he3 := folded_emission_overflow E.2 E.1 3 hi3 hc1
    rw [hdelay2] at he3
    change (iterPairs f L 2).2 3 =
      (E.2 3 + carry E.2 3) % 10 +
        (E.2 2 + carry E.2 (E.1 - 3)) % 10 at he3
    rw [hnine, hcut3] at he3
    have hE3cases := growing_nine_after_profile
      (E.2 3) (carry E.2 3) (carry E.2 (E.1 - 4)) (E.2 2)
      (haE.2.2.1 3 hi3) hl3 hb4 hE2profile he3
    have hcut4 := (folded_carry_transition E.2 E.1 4 hi4 haE.2.2.2.1).2
    rw [Nat.sub_sub E.1 1 4] at hcut4
    have hdelay3 := folded_delay_update E.2 E.1 3 hi3 haE.2.2.2.1
    rw [Nat.sub_sub E.1 1 3] at hdelay3
    have he4 := folded_emission_overflow E.2 E.1 4 hi4 hc1
    rw [hdelay3] at he4
    change (iterPairs f L 2).2 4 =
      (E.2 4 + carry E.2 4) % 10 +
        (E.2 3 + carry E.2 (E.1 - 4)) % 10 at he4
    have hE4cases : E.2 4 = 1 ∨ E.2 4 = 10 := by
      rcases hE3cases with hE30 | ⟨hE39, hlow3⟩
      · have hlow4 : carry E.2 4 = 0 := by
          change (E.2 3 + carry E.2 3) / 10 = 0
          rw [hE30]
          exact zero_low_bit_quotient (carry E.2 3) hl3
        have hh := he4
        rw [hone, hlow4, hE30, hcut4] at hh
        simp only [Nat.zero_add, Nat.add_zero] at hh
        exact growing_one_after_zero_profile (E.2 4) (carry E.2 (E.1 - 5))
          (haE.2.2.1 4 hi4) hb5 hh
      · have hlow4 : carry E.2 4 = 1 := by
          change (E.2 3 + carry E.2 3) / 10 = 1
          rw [hE39, hlow3]
        have hh := he4
        rw [hone, hlow4, hE39, hcut4] at hh
        exact Or.inr (growing_one_after_nine_profile
          (E.2 4) (carry E.2 (E.1 - 5)) (haE.2.2.1 4 hi4) hb5 hh)
    have hlow5 : carry E.2 5 = E.2 4 / 10 := by
      change (E.2 4 + carry E.2 4) / 10 = E.2 4 / 10
      exact one_ten_low_quotient (E.2 4) (carry E.2 4) hl4 hE4cases
    have hcut5 := (folded_carry_transition E.2 E.1 5 hi5 haE.2.2.2.1).2
    rw [Nat.sub_sub E.1 1 5] at hcut5
    have hdelay4 := folded_delay_update E.2 E.1 4 hi4 haE.2.2.2.1
    rw [Nat.sub_sub E.1 1 4] at hdelay4
    have he5 := folded_emission_overflow E.2 E.1 5 hi5 hc1
    rw [hdelay4] at he5
    change (iterPairs f L 2).2 5 =
      (E.2 5 + carry E.2 5) % 10 +
        (E.2 4 + carry E.2 (E.1 - 5)) % 10 at he5
    rw [hnine5, hlow5, hcut5] at he5
    have hE5cases := growing_nine_after_one_ten_profile
      (E.2 5) (carry E.2 (E.1 - 6)) (E.2 4)
      (haE.2.2.1 5 hi5) hb6 hE4cases he5
    have hcut6 := (folded_carry_transition E.2 E.1 6 hi6 haE.2.2.2.1).2
    rw [Nat.sub_sub E.1 1 6] at hcut6
    have hdelay5 := folded_delay_update E.2 E.1 5 hi5 haE.2.2.2.1
    rw [Nat.sub_sub E.1 1 5] at hdelay5
    have he6 := folded_emission_overflow E.2 E.1 6 hi6 hc1
    rw [hdelay5] at he6
    change (iterPairs f L 2).2 6 =
      (E.2 6 + (E.2 5 + carry E.2 5) / 10) % 10 +
        (E.2 5 + carry E.2 (E.1 - 6)) % 10 at he6
    rw [heighteen] at he6
    obtain ⟨hE58, hE69, _hupper6, hupper7⟩ :=
      growing_max_after_eight_seventeen (E.2 5) (E.2 6)
        (carry E.2 (E.1 - 6)) (carry E.2 (E.1 - 7)) (carry E.2 5)
        hE5cases (haE.2.2.1 6 hi6) hb6 hb7 hl5 hcut6.symm he6
    have hlow6 : carry E.2 6 = 0 := by
      change (E.2 5 + carry E.2 5) / 10 = 0
      rw [hE58]
      exact eight_low_bit_quotient (carry E.2 5) hl5
    have hlow7 : carry E.2 7 = 0 := by
      change (E.2 6 + carry E.2 6) / 10 = 0
      rw [hE69, hlow6]
    have hdelay6 := folded_delay_update E.2 E.1 6 hi6 haE.2.2.2.1
    rw [Nat.sub_sub E.1 1 6] at hdelay6
    have he7 := folded_emission_overflow E.2 E.1 7 hi7 hc1
    rw [hdelay6] at he7
    rw [hlow7, hE69, hupper7] at he7
    change nextColumns E.2 E.1 7 = E.2 7 % 10 at he7
    have hpSmall : (iterPairs f L 2).2 7 ≤ 9 := by
      change nextColumns E.2 E.1 7 ≤ 9
      rw [he7]
      exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 10))
    have hboundary :=
      GrowingNineUpperCutBoundary.growing_nine_zero_low_upper_one_forces_next_upper_zero
        E.2 E.1 haE hc1 6 hi6 hE69 hlow7 hupper7
    have hPwidth : (iterPairs f L 2).1 = E.1 + 1 := by
      change nextWidth E.2 E.1 = E.1 + 1
      unfold nextWidth
      rw [if_neg (by rw [hc1]; decide)]
    have hpUpper : carry (iterPairs f L 2).2 ((iterPairs f L 2).1 - 7) = 0 := by
      rw [hPwidth]
      exact hboundary
    exact ⟨hpSmall, hpUpper⟩

theorem two_step_head34_nine_one_nine_eighteen_eighth_le_nine
    (f : Nat → Nat) (L : Nat) (ha : Admissible L f)
    (hW : 5 ≤ (iterPairs f L 2).1)
    (h0 : (iterPairs f L 2).2 0 = 3)
    (h1 : (iterPairs f L 2).2 1 = 4) :
    (iterPairs f L 2).2 2 = 10 → (iterPairs f L 2).2 3 = 9 →
      (iterPairs f L 2).2 4 = 1 → (iterPairs f L 2).2 5 = 9 →
      (iterPairs f L 2).2 6 = 18 → (iterPairs f L 2).2 7 ≤ 9 := by
  intro hten hnine hone hnine5 heighteen
  exact (two_step_head34_nine_one_nine_eighteen_core f L ha hW h0 h1
    hten hnine hone hnine5 heighteen).1

theorem two_step_head34_nine_one_nine_eighteen_upper_seventh_zero
    (f : Nat → Nat) (L : Nat) (ha : Admissible L f)
    (hW : 5 ≤ (iterPairs f L 2).1)
    (h0 : (iterPairs f L 2).2 0 = 3)
    (h1 : (iterPairs f L 2).2 1 = 4) :
    (iterPairs f L 2).2 2 = 10 → (iterPairs f L 2).2 3 = 9 →
      (iterPairs f L 2).2 4 = 1 → (iterPairs f L 2).2 5 = 9 →
      (iterPairs f L 2).2 6 = 18 → carry (iterPairs f L 2).2 ((iterPairs f L 2).1 - 7) = 0 := by
  intro hten hnine hone hnine5 heighteen
  exact (two_step_head34_nine_one_nine_eighteen_core f L ha hW h0 h1
    hten hnine hone hnine5 heighteen).2

#print axioms P196.Actual196NongrowthAdjacency.OuterSevenFourNineHead34SeventhUpperCuts.two_step_head34_nine_one_nine_eighteen_eighth_le_nine
#print axioms P196.Actual196NongrowthAdjacency.OuterSevenFourNineHead34SeventhUpperCuts.two_step_head34_nine_one_nine_eighteen_upper_seventh_zero

end P196.Actual196NongrowthAdjacency.OuterSevenFourNineHead34SeventhUpperCuts
