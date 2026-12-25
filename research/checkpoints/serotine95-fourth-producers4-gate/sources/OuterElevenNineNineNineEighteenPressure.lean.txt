import P196.Actual196NongrowthAdjacency.OuterElevenNine010aThirdAlignment
import P196.Actual196NongrowthAdjacency.OuterElevenNineFifthColumnPhysical
import P196.Actual196NongrowthAdjacency.OuterElevenNineFifthColumnArithmetic
import P196.Actual196NongrowthAdjacency.GrowingNineUpperCutBoundary

namespace P196.Actual196NongrowthAdjacency.OuterElevenNineNineNineEighteenPressure

open DecimalDigits FoldedDecimal
open OverflowCarryNormalization CarryHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-!
The SAME physical nine-step history preserves the original eleven caller
arguments and both earlier public types. One shared actual proof also
supplies the seventh-column terminal profile. Initial coefficients6/7=9
remain conclusion-side implications, with derived width bounds8/9.
Source and full-type audits are pending independent and native validation.
-/

private theorem ng_formulas (q : Nat → Nat) (L c l2 l3 : Nat)
    (ha : Admissible L q) (hL : 4 ≤ L)
    (hthird : q 2 = c) (hl2 : carry q 2 = l2) (hl3 : carry q 3 = l3)
    (hg : carry q L = 0) :
    nextColumns q L 2 =
        (c + l2) % 10 + (c + (q 3 + carry q (L - 4)) / 10) % 10 ∧
    nextColumns q L 3 =
        (q 3 + l3) % 10 + (q 3 + carry q (L - 4)) % 10 := by
  have hcut2 : L - 1 - 2 = L - 3 := by omega
  have hcut3 : L - 1 - 3 = L - 4 := by omega
  have hh : carry q (L - 3) =
      (q 3 + carry q (L - 4)) / 10 := by
    simpa only [hcut3] using
      (folded_carry_transition q L 3 (by omega) ha.2.2.2.1).2
  have he2 := folded_emission_no_overflow q L 2 (by omega) ha.2.2.2.1 hg
  have he3 := folded_emission_no_overflow q L 3 (by omega) ha.2.2.2.1 hg
  constructor
  · simpa only [hcut2, hthird, hl2, hh] using he2
  · simpa only [hcut3, hl3] using he3

private theorem g_formula (q : Nat → Nat) (L c l3 : Nat)
    (ha : Admissible L q) (hL : 4 ≤ L)
    (hthird : q 2 = c) (hl3 : carry q 3 = l3)
    (hg : carry q L = 1) :
    nextColumns q L 3 =
      (q 3 + l3) % 10 + (c + (q 3 + carry q (L - 4)) / 10) % 10 := by
  have hcut2 : L - 1 - 2 = L - 3 := by omega
  have hcut3 : L - 1 - 3 = L - 4 := by omega
  have hh : carry q (L - 3) =
      (q 3 + carry q (L - 4)) / 10 := by
    simpa only [hcut3] using
      (folded_carry_transition q L 3 (by omega) ha.2.2.2.1).2
  have hd : extended q L (L - 3) =
      (q 2 + carry q (L - 3)) % 10 := by
    simpa only [hcut2] using
      folded_delay_update q L 2 (by omega) ha.2.2.2.1
  have he := folded_emission_overflow q L 3 (by omega) hg
  simpa only [hd, hthird, hl3, hh] using he

private theorem sixth_row_equations
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 6 ≤ L) :
    (q 5 + carry q (L - 6)) / 10 = carry q (L - 5) ∧
    (carry q L = 0 →
      nextColumns q L 5 =
        (q 5 + (q 4 + carry q 4) / 10) % 10 +
          (q 5 + carry q (L - 6)) % 10) ∧
    (carry q L = 1 →
      nextColumns q L 5 =
        (q 5 + (q 4 + carry q 4) / 10) % 10 +
          (q 4 + carry q (L - 5)) % 10) := by
  have hi5 : 5 < L := by omega
  have hi4 : 4 < L := by omega
  have hs5 : L - 1 - 5 = L - 6 := by omega
  have hs4 : L - 1 - 4 = L - 5 := by omega
  have hd4 : L - (4 + 1) = L - 5 := by omega
  have hl5 : carry q 5 = (q 4 + carry q 4) / 10 := rfl
  refine ⟨?_, ?_, ?_⟩
  · have h := (folded_carry_transition q L 5 hi5 ha.2.2.2.1).2
    have h' : carry q (L - 5) = (q 5 + carry q (L - 6)) / 10 := by
      simpa only [hs5] using h
    exact h'.symm
  · intro hg
    have h := folded_emission_no_overflow q L 5 hi5 ha.2.2.2.1 hg
    simpa only [hs5, hl5] using h
  · intro hg
    have hd : extended q L (L - 5) =
        (q 4 + carry q (L - 5)) % 10 := by
      simpa only [hd4, hs4] using
        folded_delay_update q L 4 hi4 ha.2.2.2.1
    have h := folded_emission_overflow q L 5 hi5 hg
    simpa only [hl5, hd] using h


private theorem last_nine_cuts (b2 b4 b5 : Nat)
    (hb4 : b4 ≤ 1) (hb5 : b5 ≤ 1)
    (h : 9 = 2 + 4 * b2 + 2 * b4 + b5) :
    b2 = 1 ∧ b4 = 1 := by
  omega

private theorem nine_zero_cut (c : Nat)
    (h : (9 + c) / 10 = 0) : c = 0 := by
  omega

private theorem high_digit_cut (x c : Nat)
    (hlo : 10 ≤ x) (hhi : x ≤ 18) (hc : c ≤ 1) :
    (x + c) / 10 = 1 := by
  omega

private theorem seventeen_quotient (a c : Nat)
    (ha : a ≤ 1) (hc : c ≤ 1) :
    (17 + a + c) / 10 = 1 := by
  omega

private theorem eighteen_residue (c : Nat) (hc : c ≤ 1) :
    (18 + c) % 10 = 8 + c := by
  have hq : (18 + c) / 10 = 1 := by omega
  have hm := Nat.mod_add_div (18 + c) 10
  omega

private theorem after_eighteen (y c : Nat) (hc : c ≤ 1)
    (h : y = (18 + 1) % 10 + (18 + c) % 10) :
    y = 17 + c := by
  rw [eighteen_residue c hc] at h
  omega

private theorem growing_seventeen (y a : Nat) (ha : a ≤ 1)
    (h : y = (17 + a + 1) % 10 + (18 + 1) % 10) :
    y = 17 + a := by
  have hq : (17 + a + 1) / 10 = 1 := by omega
  have hm := Nat.mod_add_div (17 + a + 1) 10
  omega

private theorem after_seventeen (y a c : Nat)
    (ha : a ≤ 1) (hc : c ≤ 1)
    (h : y = (17 + a + 1) % 10 + (17 + a + c) % 10) :
    y = 15 + 2 * a + c := by
  have hq1 : (17 + a + 1) / 10 = 1 := by omega
  have hq2 : (17 + a + c) / 10 = 1 := by omega
  have hm1 := Nat.mod_add_div (17 + a + 1) 10
  have hm2 := Nat.mod_add_div (17 + a + c) 10
  omega

private theorem after_fifteen (y a b c : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (h : y = (15 + 2 * a + b + 1) % 10 +
      (15 + 2 * a + b + c) % 10) :
    y = 11 + 4 * a + 2 * b + c := by
  have hq1 : (15 + 2 * a + b + 1) / 10 = 1 := by omega
  have hq2 : (15 + 2 * a + b + c) / 10 = 1 := by omega
  have hm1 := Nat.mod_add_div (15 + 2 * a + b + 1) 10
  have hm2 := Nat.mod_add_div (15 + 2 * a + b + c) 10
  omega


private theorem bounded_quotient (x b : Nat)
    (hx : x ≤ 18) (hb : b ≤ 1) :
    (x + b) / 10 ≤ 1 := by
  omega

private theorem sixteen_residue (b : Nat) (hb : b ≤ 1) :
    (16 + b) % 10 = 6 + b := by
  have hq : (16 + b) / 10 = 1 := by omega
  have hm := Nat.mod_add_div (16 + b) 10
  omega

private theorem first_fourth_cut (b : Nat) (hb : b ≤ 1)
    (h : 18 = 9 + (9 + (9 + b) / 10) % 10) : b = 0 := by
  have hcases : b = 0 ∨ b = 1 := by omega
  rcases hcases with hzero | hone
  · exact hzero
  · rw [hone] at h
    omega

private theorem actual_nine_nine_trace
    (s : Nat → Nat) (L : Nat) (ha : Admissible L s) (hL : 3 ≤ L)
    (hclock : ∀ k : Fin 9,
      carry (iterPairs s L k.val).2 (iterPairs s L k.val).1 =
        ([0, 1, 0, 1, 0, 0, 1, 0, 0] : List Nat).getD k.val 0)
    (hheads : ∀ k : Fin 7,
      (iterPairs s L k.val).2 0 =
        ([7, 14, 5, 11, 2, 5, 11] : List Nat).getD k.val 0 ∧
      (iterPairs s L k.val).2 1 =
        ([4, 8, 13, 7, 9, 9, 9] : List Nat).getD k.val 0)
    (hthird : s 2 = 9 ∨ s 2 = 17 ∨ s 2 = 18)
    (hs3 : s 3 = 9) (hq3 : (iterPairs s L 6).2 3 = 9) :
    s 2 = 9 ∧ carry s (L - 4) = 0 ∧
      (iterPairs s L 1).2 3 = 18 ∧
      (iterPairs s L 2).2 3 = 18 ∧
      (iterPairs s L 3).2 3 = 18 ∧
      (iterPairs s L 4).2 3 = 16 ∧
      (iterPairs s L 5).2 3 = 14 ∧ (iterPairs s L 6).2 2 = 9 := by
  have hclock6 : ∀ k : Fin 6,
      carry (iterPairs s L k.val).2 (iterPairs s L k.val).1 =
        ([0, 1, 0, 1, 0, 0] : List Nat).getD k.val 0 := by
    rintro ⟨k, hk⟩
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hclock ⟨0, by decide⟩
    · exact hclock ⟨1, by decide⟩
    · exact hclock ⟨2, by decide⟩
    · exact hclock ⟨3, by decide⟩
    · exact hclock ⟨4, by decide⟩
    · exact hclock ⟨5, by decide⟩
  obtain ⟨ht0, ht1, ht2, ht3, ht4, ht5, _⟩ :=
    P196.Actual196NongrowthAdjacency.OuterElevenNine010aThirdAlignment.six_step_third_alignment
      s L ha hL hclock6 hheads hthird
  have hs0 : s 0 = 7 := (hheads ⟨0, by decide⟩).1
  have hs1 : s 1 = 4 := (hheads ⟨0, by decide⟩).2
  let R : Nat → Nat → Nat := fun k => (iterPairs s L k).2
  let W : Nat → Nat := fun k => (iterPairs s L k).1
  let X : Nat → Nat := fun k => R k 3
  let B : Nat → Nat := fun k => carry (R k) (W k - 4)
  have hx0 : X 0 = 9 := hs3
  have hr (k : Nat) : Admissible (W k) (R k) :=
    iterPairs_admissible s L k ha
  have hf (k : Nat) : 6 ≤ W k ∧ B k ≤ 1 := by
    obtain ⟨hwidth, _, _, _, hhigh4, _, _, _, _, _⟩ :=
      P196.Actual196NongrowthAdjacency.OuterElevenNineFifthColumnPhysical.physical_fifth_history
        s L ha hL hs0 hs1 ht0 k
    exact ⟨hwidth, hhigh4⟩
  have hw (k : Nat) : 4 ≤ W k :=
    Nat.le_trans (by decide : 4 ≤ 6) (hf k).1
  have hb (k : Nat) : B k ≤ 1 := (hf k).2
  have hx (k : Nat) : X k ≤ 18 :=
    (hr k).2.2.1 3 (Nat.lt_of_lt_of_le (by decide : 3 < 4) (hw k))
  have hp00 : R 0 0 = 7 := (hheads ⟨0, by decide⟩).1
  have hp01 : R 0 1 = 4 := (hheads ⟨0, by decide⟩).2
  have hp02 : R 0 2 = 9 := ht0
  have hg0 : carry (R 0) (W 0) = 0 := hclock ⟨0, by decide⟩
  have hl02 : carry (R 0) 2 = 0 := by
    simp [carry, hp00, hp01]
  have hl03 : carry (R 0) 3 = 0 := by
    simp [carry, hp00, hp01, hp02]
  have hp10 : R 1 0 = 14 := (hheads ⟨1, by decide⟩).1
  have hp11 : R 1 1 = 8 := (hheads ⟨1, by decide⟩).2
  have hp12 : R 1 2 = 18 := ht1
  have hg1 : carry (R 1) (W 1) = 1 := hclock ⟨1, by decide⟩
  have hl13 : carry (R 1) 3 = 1 := by
    simp [carry, hp10, hp11, hp12]
  have hp20 : R 2 0 = 5 := (hheads ⟨2, by decide⟩).1
  have hp21 : R 2 1 = 13 := (hheads ⟨2, by decide⟩).2
  have hp22 : R 2 2 = 17 := ht2
  have hg2 : carry (R 2) (W 2) = 0 := hclock ⟨2, by decide⟩
  have hl22 : carry (R 2) 2 = 1 := by
    simp [carry, hp20, hp21]
  have hl23 : carry (R 2) 3 = 1 := by
    simp [carry, hp20, hp21, hp22]
  have hp30 : R 3 0 = 11 := (hheads ⟨3, by decide⟩).1
  have hp31 : R 3 1 = 7 := (hheads ⟨3, by decide⟩).2
  have hp32 : R 3 2 = 16 := ht3
  have hg3 : carry (R 3) (W 3) = 1 := hclock ⟨3, by decide⟩
  have hl33 : carry (R 3) 3 = 1 := by
    simp [carry, hp30, hp31, hp32]
  have hp40 : R 4 0 = 2 := (hheads ⟨4, by decide⟩).1
  have hp41 : R 4 1 = 9 := (hheads ⟨4, by decide⟩).2
  have hp42 : R 4 2 = 14 := ht4
  have hg4 : carry (R 4) (W 4) = 0 := hclock ⟨4, by decide⟩
  have hl42 : carry (R 4) 2 = 0 := by
    simp [carry, hp40, hp41]
  have hl43 : carry (R 4) 3 = 1 := by
    simp [carry, hp40, hp41, hp42]
  have hp50 : R 5 0 = 5 := (hheads ⟨5, by decide⟩).1
  have hp51 : R 5 1 = 9 := (hheads ⟨5, by decide⟩).2
  have hp52 : R 5 2 = 9 := ht5
  have hg5 : carry (R 5) (W 5) = 0 := hclock ⟨5, by decide⟩
  have hl52 : carry (R 5) 2 = 0 := by
    simp [carry, hp50, hp51]
  have hl53 : carry (R 5) 3 = 0 := by
    simp [carry, hp50, hp51, hp52]
  have hn0 : R 1 2 = 9 + (9 + (X 0 + B 0) / 10) % 10 ∧
      X 1 = X 0 % 10 + (X 0 + B 0) % 10 := by
    simpa only [Nat.add_zero] using
      ng_formulas (R 0) (W 0) 9 0 0 (hr 0) (hw 0) hp02 hl02 hl03 hg0
  have hb0zero : B 0 = 0 := by
    have h := hn0.1
    rw [hp12, hx0] at h
    exact first_fourth_cut (B 0) (hb 0) h
  have hc0 : 9 + B 0 < 10 := by
    rw [hb0zero]
    decide
  have he0 : X 1 = 18 + B 0 := by
    have hh := hn0.2
    rw [hx0, hb0zero] at hh
    rw [hb0zero]
    exact hh
  have he1 : X 2 = (X 1 + 1) % 10 + 8 + (X 1 + B 1) / 10 := by
    have hh : X 2 = (X 1 + 1) % 10 +
        (18 + (X 1 + B 1) / 10) % 10 :=
      g_formula (R 1) (W 1) 18 1 (hr 1) (hw 1) hp12 hl13 hg1
    have hq : (X 1 + B 1) / 10 ≤ 1 :=
      bounded_quotient (X 1) (B 1) (hx 1) (hb 1)
    rw [eighteen_residue ((X 1 + B 1) / 10) hq] at hh
    simpa only [Nat.add_assoc] using hh
  have hn2 : R 3 2 = 8 + (17 + (X 2 + B 2) / 10) % 10 ∧
      X 3 = (X 2 + 1) % 10 + (X 2 + B 2) % 10 := by
    simpa only using
      ng_formulas (R 2) (W 2) 17 1 1 (hr 2) (hw 2) hp22 hl22 hl23 hg2
  have he3 : X 4 = (X 3 + 1) % 10 + 6 + (X 3 + B 3) / 10 := by
    have hh : X 4 = (X 3 + 1) % 10 +
        (16 + (X 3 + B 3) / 10) % 10 :=
      g_formula (R 3) (W 3) 16 1 (hr 3) (hw 3) hp32 hl33 hg3
    have hq : (X 3 + B 3) / 10 ≤ 1 :=
      bounded_quotient (X 3) (B 3) (hx 3) (hb 3)
    rw [sixteen_residue ((X 3 + B 3) / 10) hq] at hh
    simpa only [Nat.add_assoc] using hh
  have hn4 : R 5 2 = 4 + (14 + (X 4 + B 4) / 10) % 10 ∧
      X 5 = (X 4 + 1) % 10 + (X 4 + B 4) % 10 := by
    simpa only [Nat.add_zero] using
      ng_formulas (R 4) (W 4) 14 0 1 (hr 4) (hw 4) hp42 hl42 hl43 hg4
  have hn5 : R 6 2 = 9 + (9 + (X 5 + B 5) / 10) % 10 ∧
      X 6 = X 5 % 10 + (X 5 + B 5) % 10 := by
    simpa only [Nat.add_zero] using
      ng_formulas (R 5) (W 5) 9 0 0 (hr 5) (hw 5) hp52 hl52 hl53 hg5
  obtain ⟨_, htd1, htd2, htd3, htd4, htd5, htd6⟩ :=
    P196.Actual196NongrowthAdjacency.OuterElevenNineFifthColumnArithmetic.initial_nine_fourth_trace
      (X 1) (X 2) (X 3) (X 4) (X 5) (X 6)
      (B 0) (B 1) (B 2) (B 3) (B 4) (B 5)
      (hb 1) (hb 2) (hb 3) (hb 4) (hb 5)
      hc0 he0 he1 hn2.2 he3 hn4.2 hn5.2
  have hx6 : X 6 = 9 := hq3
  have hlast : 9 = 2 + 4 * B 2 + 2 * B 4 + B 5 := by
    rw [hx6] at htd6
    exact htd6
  obtain ⟨hb2eq, hb4eq⟩ := last_nine_cuts (B 2) (B 4) (B 5)
    (hb 4) (hb 5) hlast
  have hd3 : X 3 = 18 := by
    rw [hb2eq] at htd3
    exact htd3
  have hd4 : X 4 = 16 := by
    rw [hb2eq] at htd4
    exact htd4
  have hd5 : X 5 = 14 := by
    rw [hb2eq, hb4eq] at htd5
    exact htd5
  have ht6 : R 6 2 = 9 := by
    have h := hn5.1
    have hb5 := hb 5
    have hq : (14 + B 5) / 10 = 1 := by omega
    rw [hd5, hq] at h
    exact h
  exact ⟨ht0, hb0zero, htd1, htd2, hd3, hd4, hd5, ht6⟩

private theorem small_sixth_first_interval
    (z e u : Nat) (he : e ≤ 1) (hz : z = 1 ∨ z = 2)
    (hu : u = z % 10 + (z + e) % 10) : 2 ≤ u ∧ u ≤ 5 := by
  have hzl : 1 ≤ z := by omega
  have hzu : z ≤ 2 := by omega
  have hz10 : z < 10 := by omega
  have hze10 : z + e < 10 := by omega
  rw [Nat.mod_eq_of_lt hz10, Nat.mod_eq_of_lt hze10] at hu
  exact ⟨by omega, by omega⟩

private theorem small_sixth_upper_cut_zero
    (z e c : Nat) (hz : z ≤ 5) (he : e ≤ 1)
    (hcut : (z + e) / 10 = c) : c = 0 := by
  have hs : z + e < 10 := by omega
  rw [Nat.div_eq_of_lt hs] at hcut
  exact hcut.symm

private theorem growing_small_sixth_cut_one
    (z u e c : Nat) (hzlo : 2 ≤ z) (hzhi : z ≤ 5) (he : e ≤ 1)
    (hu : u = (z + 1) % 10 + 8)
    (hcut : (u + e) / 10 = c) : c = 1 := by
  have hs : z + 1 < 10 := by omega
  rw [Nat.mod_eq_of_lt hs] at hu
  omega


private theorem one_first_sixth (e z : Nat) (he : e ≤ 1)
    (h : z = 1 % 10 + (1 + e) % 10) : z = 2 + e := by
  have hl : 1 + e < 10 := by omega
  rw [Nat.mod_eq_of_lt hl] at h
  omega

private theorem one_second_sixth (e z : Nat) (he : e ≤ 1)
    (h : z = (2 + e + 1) % 10 + 8) : z = 11 + e := by
  have hl : 2 + e + 1 < 10 := by omega
  rw [Nat.mod_eq_of_lt hl] at h
  omega

private theorem one_third_sixth (a b z : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1)
    (h : z = (11 + a + 1) % 10 + (11 + a + b) % 10) :
    z = 3 + 2 * a + b := by
  have hq1 : (11 + a + 1) / 10 = 1 := by omega
  have hq2 : (11 + a + b) / 10 = 1 := by omega
  have hm1 := Nat.mod_add_div (11 + a + 1) 10
  have hm2 := Nat.mod_add_div (11 + a + b) 10
  omega

private theorem one_third_upper_zero (a b e c : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (he : e ≤ 1)
    (h : (3 + 2 * a + b + e) / 10 = c) : c = 0 := by
  omega

private theorem one_fourth_sixth (a b z : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1)
    (h : z = (3 + 2 * a + b + 1) % 10 + 8) :
    z = 12 + 2 * a + b := by
  have hl : 3 + 2 * a + b + 1 < 10 := by omega
  rw [Nat.mod_eq_of_lt hl] at h
  omega

private theorem one_fourth_upper_one (a b e c : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (he : e ≤ 1)
    (h : (12 + 2 * a + b + e) / 10 = c) : c = 1 := by
  omega

private theorem one_fifth_sixth (a b c z : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (h : z = (12 + 2 * a + b + 1) % 10 +
      (12 + 2 * a + b + c) % 10) :
    z = 5 + 4 * a + 2 * b + c := by
  have hq1 : (12 + 2 * a + b + 1) / 10 = 1 := by omega
  have hq2 : (12 + 2 * a + b + c) / 10 = 1 := by omega
  have hm1 := Nat.mod_add_div (12 + 2 * a + b + 1) 10
  have hm2 := Nat.mod_add_div (12 + 2 * a + b + c) 10
  omega

private theorem end_fifth_eighteen_cut (c : Nat) (h : 18 = 17 + c) :
    c = 1 := by
  omega

private theorem initial_upper_sixth_one (a b c e : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (he : e ≤ 1)
    (h : (5 + 4 * a + 2 * b + c + e) / 10 = 1) : a = 1 := by
  omega

private theorem sixth_six_explicit
    (a b c z : Nat) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hcut : (9 + 2 * a + b + c) / 10 = 1)
    (h : z = (9 + 2 * a + b + 1) % 10 +
      (9 + 2 * a + b + c) % 10) :
    z + 1 = 4 * a + 2 * b + c ∧ z ≤ 6 := by
  have hq : (9 + 2 * a + b + 1) / 10 = 1 := by omega
  have hm1 := Nat.mod_add_div (9 + 2 * a + b + c) 10
  have hm2 := Nat.mod_add_div (9 + 2 * a + b + 1) 10
  exact ⟨by omega, by omega⟩

private theorem fourth_after_zero_bound
    (l b x : Nat) (hl : l ≤ 1) (hb : b ≤ 1)
    (h : x = (0 + l) % 10 + (0 + b) % 10) : x ≤ 2 := by
  have hl10 : l < 10 := by omega
  have hb10 : b < 10 := by omega
  simp only [Nat.zero_add, Nat.mod_eq_of_lt hl10,
    Nat.mod_eq_of_lt hb10] at h
  omega

private theorem terminal_fifth_cuts
    (a b y z : Nat) (ha : a ≤ 1) (hb : b ≤ 1)
    (hy : y = 9 + (9 + a) % 10)
    (hz : z = y % 10 + (y + b) % 10) (hterminal : z ≤ 9) :
    a = 1 ∧ b = 1 ∧ y = 9 := by
  have hcases : a = 0 ∨ a = 1 := by omega
  rcases hcases with hzero | hone
  · rw [hzero] at hy
    have hy18 : y = 18 := by omega
    rw [hy18] at hz
    have hq : (18 + b) / 10 = 1 := by omega
    have hm := Nat.mod_add_div (18 + b) 10
    omega
  · rw [hone] at hy
    have hy9 : y = 9 := by omega
    rw [hy9] at hz
    have hb1 : b = 1 := by omega
    exact ⟨hone, hb1, hy9⟩

private theorem terminal_sixth_profile
    (z u e f : Nat) (hz : z ≤ 6) (he : e ≤ 1) (hf : f ≤ 1)
    (hcut7 : (z + 9 + e) / 10 = 1)
    (hu : u = (z + 9) % 10 + (z + 9 + e) % 10)
    (hcut8 : (u + f) / 10 = 1) :
    (z = 0 ∧ e = 1 ∧ f = 1) ∨
    (z = 5 ∧ e = 1 ∧ f = 1) ∨ z = 6 := by
  by_cases hz0 : z = 0
  · have he1 : e = 1 := by omega
    have hu9 : u = 9 := by
      rw [hz0, he1] at hu
      exact hu
    have hf1 : f = 1 := by omega
    exact Or.inl ⟨hz0, he1, hf1⟩
  · have hzl : 1 ≤ z := by omega
    have hq : (z + 9) / 10 = 1 := by omega
    have hm1 := Nat.mod_add_div (z + 9) 10
    have hm2 := Nat.mod_add_div (z + 9 + e) 10
    have huarith : u + 2 = 2 * z + e := by omega
    have hzlo : 5 ≤ z := by omega
    by_cases hz5 : z = 5
    · have he1 : e = 1 := by omega
      have hf1 : f = 1 := by omega
      exact Or.inr (Or.inl ⟨hz5, he1, hf1⟩)
    · exact Or.inr (Or.inr (by omega))

private theorem following_column_laws
    (q : Nat → Nat) (W k : Nat) (ha : Admissible W q)
    (hk : k + 1 < W) :
    (q (k + 1) + carry q (W - (k + 2))) / 10 =
        carry q (W - (k + 1)) ∧
    (carry q W = 0 →
      nextColumns q W (k + 1) =
        (q (k + 1) + carry q (k + 1)) % 10 +
          (q (k + 1) + carry q (W - (k + 2))) % 10) ∧
    (carry q W = 1 →
      nextColumns q W (k + 1) =
        (q (k + 1) + carry q (k + 1)) % 10 +
          (q k + carry q (W - (k + 1))) % 10) := by
  have hi : k < W := by omega
  have hs : W - 1 - (k + 1) = W - (k + 2) := by omega
  have ht : W - 1 - k = W - (k + 1) := by omega
  refine ⟨?_, ?_, ?_⟩
  · have h := (folded_carry_transition q W (k + 1) hk ha.2.2.2.1).2
    simpa only [hs] using h.symm
  · intro hg
    simpa only [hs] using
      folded_emission_no_overflow q W (k + 1) hk ha.2.2.2.1 hg
  · intro hg
    have hd := folded_delay_update q W k hi ha.2.2.2.1
    rw [ht] at hd
    have h := folded_emission_overflow q W (k + 1) hk hg
    rw [hd] at h
    exact h

private theorem first_nine_width_eight
    (s : Nat → Nat) (L : Nat) (ha : Admissible L s)
    (hL : 7 ≤ L) (h0 : s 0 = 7) (h6 : s 6 = 9) : 8 ≤ L := by
  have hn : L ≠ 7 := by
    intro h
    subst L
    have hs := ha.2.2.2.1 0 (by decide)
    change s 0 = s 6 at hs
    rw [h0, h6] at hs
    cases hs
  omega

private theorem second_nine_width_nine
    (s : Nat → Nat) (L : Nat) (ha : Admissible L s)
    (hL : 8 ≤ L) (h0 : s 0 = 7) (h7 : s 7 = 9) : 9 ≤ L := by
  have hn : L ≠ 8 := by
    intro h
    subst L
    have hs := ha.2.2.2.1 0 (by decide)
    change s 0 = s 7 at hs
    rw [h0, h7] at hs
    cases hs
  omega

private theorem nine_bit_quotient (b : Nat) (hb : b ≤ 1) :
    (9 + b) / 10 = b := by
  omega

private theorem seventh_second_value
    (a u : Nat) (ha : a ≤ 1)
    (h : u = 9 + (3 + a) % 10) : u = 12 + a := by
  have hsmall : 3 + a < 10 := by omega
  rw [Nat.mod_eq_of_lt hsmall] at h
  omega

private theorem seventh_third_value
    (a b u : Nat) (ha : a ≤ 1) (hb : b ≤ 1)
    (h : u = (12 + a + 1) % 10 + (12 + a + b) % 10) :
    u = 5 + 2 * a + b := by
  have hq1 : (12 + a + 1) / 10 = 1 := by omega
  have hq2 : (12 + a + b) / 10 = 1 := by omega
  have hm1 := Nat.mod_add_div (12 + a + 1) 10
  have hm2 := Nat.mod_add_div (12 + a + b) 10
  omega

private theorem seventh_fourth_value
    (a b u : Nat) (ha : a ≤ 1) (hb : b ≤ 1)
    (h : u = (5 + 2 * a + b) % 10 + 6) :
    u = 11 + 2 * a + b := by
  have hsmall : 5 + 2 * a + b < 10 := by omega
  rw [Nat.mod_eq_of_lt hsmall] at h
  omega

private theorem seventh_fifth_value
    (a b c u : Nat) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (h : u = (11 + 2 * a + b + 1) % 10 +
      (11 + 2 * a + b + c) % 10) :
    u = 3 + 4 * a + 2 * b + c := by
  have hq1 : (11 + 2 * a + b + 1) / 10 = 1 := by omega
  have hq2 : (11 + 2 * a + b + c) / 10 = 1 := by omega
  have hm1 := Nat.mod_add_div (11 + 2 * a + b + 1) 10
  have hm2 := Nat.mod_add_div (11 + 2 * a + b + c) 10
  omega

private theorem seventh_fifth_small
    (a b c u : Nat) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hport : a = 1 → b = 0)
    (h : u = 3 + 4 * a + 2 * b + c) : u ≤ 8 := by
  by_cases ha0 : a = 0
  · omega
  · have ha1 : a = 1 := by omega
    have hb0 := hport ha1
    omega

private theorem seventh_sixth_value
    (u b v : Nat) (hu : u ≤ 8) (hb : b ≤ 1)
    (h : v = (u + 1) % 10 + (u + b) % 10) :
    v = 2 * u + 1 + b := by
  have h1 : u + 1 < 10 := by omega
  have h2 : u + b < 10 := by omega
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h
  omega

private theorem two_high_seventh_cuts
    (u v e f : Nat) (he : e ≤ 1) (hf : f ≤ 1)
    (hcut : (u + e) / 10 = 1)
    (hv : v = (u + 1) % 10 + (u + e) % 10)
    (hnext : (v + f) / 10 = 1) : 14 ≤ u := by
  by_cases h14 : 14 ≤ u
  · exact h14
  · have hu : u ≤ 13 := by omega
    have hulo : 9 ≤ u := by omega
    by_cases hu9 : u = 9
    · have he1 : e = 1 := by omega
      rw [hu9, he1] at hv
      have hv0 : v = 0 := hv
      omega
    · have hu10 : 10 ≤ u := by omega
      have hq : (u + 1) / 10 = 1 := by omega
      have hm1 := Nat.mod_add_div (u + 1) 10
      have hm2 := Nat.mod_add_div (u + e) 10
      omega

private theorem terminal_seventh_support
    (u v w a b c e : Nat)
    (hu : u ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (he : e = (u + a) / 10)
    (hv : v = u % 10 + 5 + e)
    (hcut : (v + b) / 10 = 1)
    (hw : w = (v + 1) % 10 + (v + b) % 10)
    (hnext : (w + c) / 10 = 1) :
    u = 9 ∨ u = 18 := by
  have hv14 := two_high_seventh_cuts v w b c hb hc hcut hw hnext
  by_cases hsmall : u < 10
  · have hm : u % 10 = u := Nat.mod_eq_of_lt hsmall
    rw [hm] at hv
    exact Or.inl (by omega)
  · have hul : 10 ≤ u := by omega
    have hq : u / 10 = 1 := by omega
    have hqa : (u + a) / 10 = 1 := by omega
    have hm := Nat.mod_add_div u 10
    exact Or.inr (by omega)

private theorem terminal_seventh_parameters
    (a b c d u : Nat) (ha : a ≤ 1) (hb : b ≤ 1)
    (hc : c ≤ 1) (hd : d ≤ 1)
    (h : u = 7 + 8 * a + 4 * b + 2 * c + d)
    (hu : u = 9 ∨ u = 18) :
    b = 0 ∧ c = 1 ∧ d = a ∧ u = 9 + 9 * a := by
  rcases hu with h9 | h18 <;> omega

private theorem two_nines_force_seventh_cut
    (a b v : Nat) (ha : a ≤ 1)
    (hv : v = 9 + (9 + a) % 10)
    (hcut : (v + b) / 10 = 0) : a = 1 := by
  by_cases ha0 : a = 0
  · rw [ha0] at hv
    have hv18 : v = 18 := hv
    omega
  · omega

private theorem small_with_bit_quotient
    (x b : Nat) (hx : x ≤ 8) (hb : b ≤ 1) :
    (x + b) / 10 = 0 := by
  omega

private theorem seventh_three_quotients
    (a b c : Nat) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) :
    (12 + a + b) / 10 = 1 ∧
    (5 + 2 * a + b + c) / 10 = 0 ∧
    (11 + 2 * a + b + c) / 10 = 1 := by
  omega

private theorem seventh_sixth_linear
    (a b c d u v : Nat)
    (hu : u = 3 + 4 * a + 2 * b + c)
    (hv : v = 2 * u + 1 + d) :
    v = 7 + 8 * a + 4 * b + 2 * c + d := by
  omega

private theorem sixth_five_from_linear
    (z : Nat) (hz : z + 1 = 4 * 1 + 2 * 1 + 0) : z = 5 := by
  omega

private theorem fifth_sixth_tail_cuts
    (z e f : Nat) (hz : z = 5)
    (ht : (z = 0 ∧ e = 1 ∧ f = 1) ∨
      (z = 5 ∧ e = 1 ∧ f = 1) ∨ z = 6) :
    e = 1 ∧ f = 1 := by
  rcases ht with ⟨h0, _, _⟩ | ⟨_, he, hf⟩ | h6
  · omega
  · exact ⟨he, hf⟩
  · omega

private theorem nine_step_detailed_terminal_trace
    (s : Nat → Nat) (L : Nat) (ha : Admissible L s) (hL : 3 ≤ L)
    (hclock : ∀ k : Fin 9,
      carry (iterPairs s L k.val).2 (iterPairs s L k.val).1 =
        ([0, 1, 0, 1, 0, 0, 1, 0, 0] : List Nat).getD k.val 0)
    (hheads : ∀ k : Fin 7,
      (iterPairs s L k.val).2 0 =
        ([7, 14, 5, 11, 2, 5, 11] : List Nat).getD k.val 0 ∧
      (iterPairs s L k.val).2 1 =
        ([4, 8, 13, 7, 9, 9, 9] : List Nat).getD k.val 0)
    (hthird : s 2 = 9 ∨ s 2 = 17 ∨ s 2 = 18)
    (_hterminal : ∀ i, i < (iterPairs s L 9).1 →
      (iterPairs s L 9).2 i ≤ 9)
    (hs3 : s 3 = 9) (hs4 : s 4 = 9) (hq3 : (iterPairs s L 6).2 3 = 9) :
    s 5 = 1 → (iterPairs s L 6).2 4 = 18 →
    carry s (L - 6) = 1 ∧
    let R : Nat → Nat → Nat := fun k => (iterPairs s L k).2
    let W : Nat → Nat := fun k => (iterPairs s L k).1
    let E : Nat → Nat := fun k => carry (R k) (W k - 6)
    let Z : Nat → Nat := fun k => R k 5
    (7 ≤ L ∧ carry (R 7) (W 7 - 5) = 1 ∧ carry (R 8) (W 8 - 5) = 1 ∧
      ((E 2 = 0 ∧ E 4 = 0 ∧ E 5 = 1 ∧ Z 6 = 0 ∧ E 7 = 1 ∧ E 8 = 1) ∨
       (E 2 = 1 ∧ E 4 = 1 ∧ E 5 = 0 ∧ Z 6 = 5 ∧ E 7 = 1 ∧ E 8 = 1) ∨
       (E 2 = 1 ∧ E 4 = 1 ∧ E 5 = 1 ∧ Z 6 = 6))) ∧
    (s 6 = 9 →
      let F : Nat → Nat := fun k => carry (R k) (W k - 7)
      let U : Nat → Nat := fun k => R k 6
      8 ≤ L ∧ E 2 = 1 ∧ E 4 = 1 ∧ E 5 = 0 ∧ Z 6 = 5 ∧
      E 7 = 1 ∧ E 8 = 1 ∧ F 2 = 0 ∧ F 4 = 1 ∧ F 5 = F 1 ∧
      U 6 = 9 + 9 * F 1 ∧ (s 7 = 9 → 9 ≤ L ∧ F 1 = 1 ∧ U 6 = 18)) := by
  intro hfirst hfinal
  have hsmall : s 5 = 1 ∨ s 5 = 2 := Or.inl hfirst
  obtain ⟨hs2, hb0zero, hx1, hx2, hx3, hx4, hx5, hthird6⟩ :=
    actual_nine_nine_trace s L ha hL hclock hheads hthird hs3 hq3
  have hs0 : s 0 = 7 := (hheads ⟨0, by decide⟩).1
  have hs1 : s 1 = 4 := (hheads ⟨0, by decide⟩).2
  let R : Nat → Nat → Nat := fun k => (iterPairs s L k).2
  let W : Nat → Nat := fun k => (iterPairs s L k).1
  let X : Nat → Nat := fun k => R k 3
  let Y : Nat → Nat := fun k => R k 4
  let B : Nat → Nat := fun k => carry (R k) (W k - 4)
  let C : Nat → Nat := fun k => carry (R k) (W k - 5)
  let Z : Nat → Nat := fun k => R k 5
  let E : Nat → Nat := fun k => carry (R k) (W k - 6)
  change X 1 = 18 at hx1
  change X 2 = 18 at hx2
  change X 3 = 18 at hx3
  change X 4 = 16 at hx4
  change X 5 = 14 at hx5
  change B 0 = 0 at hb0zero
  have hx0 : X 0 = 9 := hs3
  have hy0 : Y 0 = 9 := hs4
  have hr (k : Nat) : Admissible (W k) (R k) :=
    iterPairs_admissible s L k ha
  have hf (k : Nat) :
      6 ≤ W k ∧ B k ≤ 1 ∧ C k ≤ 1 ∧
      (Y k + C k) / 10 = B k ∧
      (carry (R k) (W k) = 0 →
        Y (k + 1) =
          (Y k + (X k + carry (R k) 3) / 10) % 10 +
            (Y k + C k) % 10) ∧
      (carry (R k) (W k) = 1 →
        Y (k + 1) =
          (Y k + (X k + carry (R k) 3) / 10) % 10 +
            (X k + B k) % 10) := by
    obtain ⟨hwidth, _, _, _, hhigh4, hhigh5, _, hcut, hno, hyes⟩ :=
      P196.Actual196NongrowthAdjacency.OuterElevenNineFifthColumnPhysical.physical_fifth_history
        s L ha hL hs0 hs1 hs2 k
    exact ⟨hwidth, hhigh4, hhigh5, hcut.symm, hno, hyes⟩
  have hc (k : Nat) : C k ≤ 1 := (hf k).2.2.1
  have fcut (k : Nat) : (Y k + C k) / 10 = B k := (hf k).2.2.2.1
  have fng (k : Nat) (hg : carry (R k) (W k) = 0) :
      Y (k + 1) =
        (Y k + (X k + carry (R k) 3) / 10) % 10 +
          (Y k + C k) % 10 := (hf k).2.2.2.2.1 hg
  have fg (k : Nat) (hg : carry (R k) (W k) = 1) :
      Y (k + 1) =
        (Y k + (X k + carry (R k) 3) / 10) % 10 +
          (X k + B k) % 10 := (hf k).2.2.2.2.2 hg
  have low3_bound (k : Nat) : carry (R k) 3 ≤ 1 :=
    carry_bounded (R k) (W k) (hr k).2.2.1 3
      (Nat.le_trans (by decide : 3 ≤ 6) (hf k).1)
  have he (k : Nat) : E k ≤ 1 :=
    carry_bounded (R k) (W k) (hr k).2.2.1 (W k - 6)
      (Nat.sub_le (W k) 6)
  have hz (k : Nat) :
      (Z k + E k) / 10 = C k ∧
      (carry (R k) (W k) = 0 →
        Z (k + 1) =
          (Z k + (Y k + carry (R k) 4) / 10) % 10 +
            (Z k + E k) % 10) ∧
      (carry (R k) (W k) = 1 →
        Z (k + 1) =
          (Z k + (Y k + carry (R k) 4) / 10) % 10 +
            (Y k + C k) % 10) :=
    sixth_row_equations (R k) (W k) (hr k) (hf k).1
  have hg0 : carry (R 0) (W 0) = 0 := hclock ⟨0, by decide⟩
  have hg1 : carry (R 1) (W 1) = 1 := hclock ⟨1, by decide⟩
  have hg2 : carry (R 2) (W 2) = 0 := hclock ⟨2, by decide⟩
  have hg3 : carry (R 3) (W 3) = 1 := hclock ⟨3, by decide⟩
  have hg4 : carry (R 4) (W 4) = 0 := hclock ⟨4, by decide⟩
  have hg5 : carry (R 5) (W 5) = 0 := hclock ⟨5, by decide⟩
  have hl03 : carry (R 0) 3 = 0 := by
    change carry s 3 = 0
    simp [carry, hs0, hs1, hs2]
  have hl04 : (X 0 + carry (R 0) 3) / 10 = 0 := by
    simp only [hx0, hl03]
  have hl14 : carry (R 1) 4 = 1 := by
    change (X 1 + carry (R 1) 3) / 10 = 1
    rw [hx1]
    exact high_digit_cut 18 (carry (R 1) 3) (by decide) (by decide) (low3_bound 1)
  have hl24 : carry (R 2) 4 = 1 := by
    change (X 2 + carry (R 2) 3) / 10 = 1
    rw [hx2]
    exact high_digit_cut 18 (carry (R 2) 3) (by decide) (by decide) (low3_bound 2)
  have hl34 : carry (R 3) 4 = 1 := by
    change (X 3 + carry (R 3) 3) / 10 = 1
    rw [hx3]
    exact high_digit_cut 18 (carry (R 3) 3) (by decide) (by decide) (low3_bound 3)
  have hl44 : carry (R 4) 4 = 1 := by
    change (X 4 + carry (R 4) 3) / 10 = 1
    rw [hx4]
    exact high_digit_cut 16 (carry (R 4) 3) (by decide) (by decide) (low3_bound 4)
  have hl54 : carry (R 5) 4 = 1 := by
    change (X 5 + carry (R 5) 3) / 10 = 1
    rw [hx5]
    exact high_digit_cut 14 (carry (R 5) 3) (by decide) (by decide) (low3_bound 5)
  have hc0zero : C 0 = 0 := by
    have h := fcut 0
    rw [hy0, hb0zero] at h
    exact nine_zero_cut (C 0) h
  have hy1 : Y 1 = 18 := by
    have h := fng 0 hg0
    rw [hy0, hl04, hc0zero] at h
    exact h
  have hb1 : B 1 = 1 := by
    have h := fcut 1
    rw [hy1] at h
    exact h.symm.trans (high_digit_cut 18 (C 1) (by decide) (by decide) (hc 1))
  have hy2 : Y 2 = 18 := by
    have h := fg 1 hg1
    change Y 2 =
      (Y 1 + carry (R 1) 4) % 10 + (X 1 + B 1) % 10 at h
    rw [hy1, hl14, hx1, hb1] at h
    exact h
  have hy3 : Y 3 = 17 + C 2 := by
    have h := fng 2 hg2
    change Y 3 =
      (Y 2 + carry (R 2) 4) % 10 + (Y 2 + C 2) % 10 at h
    rw [hy2, hl24] at h
    exact after_eighteen (Y 3) (C 2) (hc 2) h
  have hb3 : B 3 = 1 := by
    have h := fcut 3
    rw [hy3] at h
    exact h.symm.trans (seventeen_quotient (C 2) (C 3) (hc 2) (hc 3))
  have hy4 : Y 4 = 17 + C 2 := by
    have h := fg 3 hg3
    change Y 4 =
      (Y 3 + carry (R 3) 4) % 10 + (X 3 + B 3) % 10 at h
    rw [hy3, hl34, hx3, hb3] at h
    exact growing_seventeen (Y 4) (C 2) (hc 2) h
  have hy5 : Y 5 = 15 + 2 * C 2 + C 4 := by
    have h := fng 4 hg4
    change Y 5 =
      (Y 4 + carry (R 4) 4) % 10 + (Y 4 + C 4) % 10 at h
    rw [hy4, hl44] at h
    exact after_seventeen (Y 5) (C 2) (C 4) (hc 2) (hc 4) h
  have hy6 : Y 6 = 11 + 4 * C 2 + 2 * C 4 + C 5 := by
    have h := fng 5 hg5
    change Y 6 =
      (Y 5 + carry (R 5) 4) % 10 + (Y 5 + C 5) % 10 at h
    rw [hy5, hl54] at h
    exact after_fifteen (Y 6) (C 2) (C 4) (C 5) (hc 2) (hc 4) (hc 5) h
  have hl04carry : carry (R 0) 4 = 0 := hl04
  have hl05 : (Y 0 + carry (R 0) 4) / 10 = 0 := by
    rw [hy0, hl04carry]
  have hz1 : Z 1 = Z 0 % 10 + (Z 0 + E 0) % 10 := by
    have h := (hz 0).2.1 hg0
    rw [hl05] at h
    exact h
  have hz0small : Z 0 = 1 ∨ Z 0 = 2 := hsmall
  obtain ⟨hz1lo, hz1hi⟩ := small_sixth_first_interval
    (Z 0) (E 0) (Z 1) (he 0) hz0small hz1
  have hc1zero : C 1 = 0 := small_sixth_upper_cut_zero
    (Z 1) (E 1) (C 1) hz1hi (he 1) (hz 1).1
  have hl15 : (Y 1 + carry (R 1) 4) / 10 = 1 := by
    rw [hy1, hl14]
  have hz2 : Z 2 = (Z 1 + 1) % 10 + 8 := by
    have h := (hz 1).2.2 hg1
    rw [hl15, hy1, hc1zero] at h
    exact h
  have hc2one : C 2 = 1 := growing_small_sixth_cut_one
    (Z 1) (Z 2) (E 2) (C 2) hz1lo hz1hi (he 2) hz2 (hz 2).1
  have hz0one : Z 0 = 1 := hfirst
  have hz1exact : Z 1 = 2 + E 0 := by
    have h := hz1
    rw [hz0one] at h
    exact one_first_sixth (E 0) (Z 1) (he 0) h
  have hz2exact : Z 2 = 11 + E 0 := by
    have h := hz2
    rw [hz1exact] at h
    exact one_second_sixth (E 0) (Z 2) (he 0) h
  have hl25 : (Y 2 + carry (R 2) 4) / 10 = 1 := by
    rw [hy2, hl24]
  have hz3exact : Z 3 = 3 + 2 * E 0 + E 2 := by
    have h := (hz 2).2.1 hg2
    rw [hl25, hz2exact] at h
    exact one_third_sixth (E 0) (E 2) (Z 3) (he 0) (he 2) h
  have hc3zero : C 3 = 0 := by
    have h := (hz 3).1
    rw [hz3exact] at h
    exact one_third_upper_zero (E 0) (E 2) (E 3) (C 3)
      (he 0) (he 2) (he 3) h
  have hy3exact : Y 3 = 18 := by
    rw [hc2one] at hy3
    exact hy3
  have hl35 : (Y 3 + carry (R 3) 4) / 10 = 1 := by
    rw [hy3exact, hl34]
  have hz4exact : Z 4 = 12 + 2 * E 0 + E 2 := by
    have h := (hz 3).2.2 hg3
    rw [hl35, hy3exact, hc3zero, hz3exact] at h
    exact one_fourth_sixth (E 0) (E 2) (Z 4) (he 0) (he 2) h
  have hc4one : C 4 = 1 := by
    have h := (hz 4).1
    rw [hz4exact] at h
    exact one_fourth_upper_one (E 0) (E 2) (E 4) (C 4)
      (he 0) (he 2) (he 4) h
  have hy4exact : Y 4 = 18 := by
    rw [hc2one] at hy4
    exact hy4
  have hl45 : (Y 4 + carry (R 4) 4) / 10 = 1 := by
    rw [hy4exact, hl44]
  have hz5exact : Z 5 = 5 + 4 * E 0 + 2 * E 2 + E 4 := by
    have h := (hz 4).2.1 hg4
    rw [hl45, hz4exact] at h
    exact one_fifth_sixth (E 0) (E 2) (E 4) (Z 5)
      (he 0) (he 2) (he 4) h
  have hc5one : C 5 = 1 := by
    have hlast : Y 6 = 18 := hfinal
    have h := hy6
    rw [hc2one, hc4one] at h
    change Y 6 = 17 + C 5 at h
    exact end_fifth_eighteen_cut (C 5) (hlast.symm.trans h)
  have hE0 : E 0 = 1 := by
    have h := (hz 5).1
    rw [hz5exact, hc5one] at h
    exact initial_upper_sixth_one (E 0) (E 2) (E 4) (E 5)
      (he 0) (he 2) (he 4) (he 5) h
  have hLseven : 7 ≤ L := by
    have hwidth6 : 6 ≤ L := (hf 0).1
    by_cases h : 7 ≤ L
    · exact h
    · have hLsix : L = 6 := by omega
      have hEzero : E 0 = 0 := by
        change carry s (L - 6) = 0
        rw [hLsix]
        rfl
      omega
  have hy5exact : Y 5 = 18 := by
    rw [hc2one, hc4one] at hy5
    exact hy5
  have hy6final : Y 6 = 18 := hfinal
  have hz5reduced : Z 5 = 9 + 2 * E 2 + E 4 := by
    rw [hE0] at hz5exact
    exact hz5exact
  have hl55 : (Y 5 + carry (R 5) 4) / 10 = 1 := by
    rw [hy5exact, hl54]
  have hz6formula : Z 6 =
      (9 + 2 * E 2 + E 4 + 1) % 10 +
        (9 + 2 * E 2 + E 4 + E 5) % 10 := by
    have h := (hz 5).2.1 hg5
    rw [hl55, hz5reduced] at h
    exact h
  have hcut5 : (9 + 2 * E 2 + E 4 + E 5) / 10 = 1 := by
    have h := (hz 5).1
    rw [hz5reduced, hc5one] at h
    exact h
  obtain ⟨hz6linear, hz6bound⟩ := sixth_six_explicit
    (E 2) (E 4) (E 5) (Z 6) (he 2) (he 4) (he 5) hcut5 hz6formula
  have hc6zero : C 6 = 0 := by
    have he6 := he 6
    have hsmall : Z 6 + E 6 < 10 := by omega
    have h := (hz 6).1
    rw [Nat.div_eq_of_lt hsmall] at h
    exact h.symm
  have hg6 : carry (R 6) (W 6) = 1 := hclock ⟨6, by decide⟩
  have hg7 : carry (R 7) (W 7) = 0 := hclock ⟨7, by decide⟩
  have hg8 : carry (R 8) (W 8) = 0 := hclock ⟨8, by decide⟩
  have hp60 : R 6 0 = 11 := (hheads ⟨6, by decide⟩).1
  have hp61 : R 6 1 = 9 := (hheads ⟨6, by decide⟩).2
  have hp62 : R 6 2 = 9 := hthird6
  have hx6 : X 6 = 9 := hq3
  have hl63 : carry (R 6) 3 = 1 := by
    simp [carry, hp60, hp61, hp62]
  have hl64 : carry (R 6) 4 = 1 := by
    change (X 6 + carry (R 6) 3) / 10 = 1
    rw [hx6, hl63]
  have hb6one : B 6 = 1 := by
    have h := fcut 6
    rw [hy6final, hc6zero] at h
    exact h.symm
  have hx7 : X 7 = 0 := by
    have h := g_formula (R 6) (W 6) 9 1 (hr 6)
      (Nat.le_trans (by decide : 4 ≤ 6) (hf 6).1) hp62 hl63 hg6
    change X 7 = (X 6 + 1) % 10 +
      (9 + (X 6 + B 6) / 10) % 10 at h
    rw [hx6, hb6one] at h
    exact h
  have hy7 : Y 7 = 9 := by
    have h := fg 6 hg6
    change Y 7 = (Y 6 + carry (R 6) 4) % 10 +
      (X 6 + B 6) % 10 at h
    rw [hy6final, hl64, hx6, hb6one] at h
    exact h
  have hl74 : carry (R 7) 4 = 0 := by
    change (X 7 + carry (R 7) 3) / 10 = 0
    rw [hx7]
    have hlow := low3_bound 7
    have hsmall : 0 + carry (R 7) 3 < 10 := by omega
    exact Nat.div_eq_of_lt hsmall
  have hx8bound : X 8 ≤ 2 := by
    have hwidth := (hf 7).1
    have hshift : W 7 - 1 - 3 = W 7 - 4 := by omega
    have h := folded_emission_no_overflow (R 7) (W 7) 3
      (by omega) (hr 7).2.2.2.1 hg7
    have hformula : X 8 = (X 7 + carry (R 7) 3) % 10 +
        (X 7 + B 7) % 10 := by
      simpa only [hshift] using h
    rw [hx7] at hformula
    exact fourth_after_zero_bound (carry (R 7) 3) (B 7) (X 8)
      (low3_bound 7) (hf 7).2.1 hformula
  have hl84 : carry (R 8) 4 = 0 := by
    change (X 8 + carry (R 8) 3) / 10 = 0
    have hlow := low3_bound 8
    have hsmall : X 8 + carry (R 8) 3 < 10 := by omega
    exact Nat.div_eq_of_lt hsmall
  have hy8formula : Y 8 = 9 + (9 + C 7) % 10 := by
    have h := fng 7 hg7
    change Y 8 = (Y 7 + carry (R 7) 4) % 10 +
      (Y 7 + C 7) % 10 at h
    rw [hy7, hl74] at h
    exact h
  have hy9formula : Y 9 = Y 8 % 10 + (Y 8 + C 8) % 10 := by
    have h := fng 8 hg8
    change Y 9 = (Y 8 + carry (R 8) 4) % 10 +
      (Y 8 + C 8) % 10 at h
    rw [hl84] at h
    simpa only [Nat.add_zero] using h
  have hy9low : Y 9 ≤ 9 := by
    have hwidth := (hf 9).1
    exact _hterminal 4 (by omega)
  obtain ⟨hc7one, hc8one, _hy8nine⟩ :=
    terminal_fifth_cuts (C 7) (C 8) (Y 8) (Y 9)
      (hc 7) (hc 8) hy8formula hy9formula hy9low
  have hl65 : (Y 6 + carry (R 6) 4) / 10 = 1 := by
    rw [hy6final, hl64]
  have hz7exact : Z 7 = Z 6 + 9 := by
    have h := (hz 6).2.2 hg6
    rw [hl65, hy6final, hc6zero] at h
    have hsmall : Z 6 + 1 < 10 := by omega
    rw [Nat.mod_eq_of_lt hsmall] at h
    omega
  have hl75 : (Y 7 + carry (R 7) 4) / 10 = 0 := by
    rw [hy7, hl74]
  have hz8formula : Z 8 = (Z 6 + 9) % 10 +
      (Z 6 + 9 + E 7) % 10 := by
    have h := (hz 7).2.1 hg7
    rw [hl75, hz7exact] at h
    simpa only [Nat.add_zero] using h
  have he7cut : (Z 6 + 9 + E 7) / 10 = 1 := by
    have h := (hz 7).1
    rw [hz7exact, hc7one] at h
    exact h
  have he8cut : (Z 8 + E 8) / 10 = 1 := by
    have h := (hz 8).1
    rw [hc8one] at h
    exact h
  have htail := terminal_sixth_profile (Z 6) (Z 8) (E 7) (E 8)
    hz6bound (he 7) (he 8) he7cut hz8formula he8cut
  have he2 := he 2
  have he4 := he 4
  have he5 := he 5
  have hTailResult : 7 ≤ L ∧ C 7 = 1 ∧ C 8 = 1 ∧
      ((E 2 = 0 ∧ E 4 = 0 ∧ E 5 = 1 ∧ Z 6 = 0 ∧ E 7 = 1 ∧ E 8 = 1) ∨
       (E 2 = 1 ∧ E 4 = 1 ∧ E 5 = 0 ∧ Z 6 = 5 ∧ E 7 = 1 ∧ E 8 = 1) ∨
       (E 2 = 1 ∧ E 4 = 1 ∧ E 5 = 1 ∧ Z 6 = 6)) := by
    refine ⟨hLseven, hc7one, hc8one, ?_⟩
    rcases htail with ⟨hz0, he7, he8⟩ | ⟨hz5, he7, he8⟩ | hz6
    · exact Or.inl ⟨by omega, by omega, by omega, hz0, he7, he8⟩
    · exact Or.inr (Or.inl ⟨by omega, by omega, by omega, hz5, he7, he8⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega, by omega, hz6⟩)
  refine ⟨hE0, hTailResult, ?_⟩
  intro hseventh
  let U : Nat → Nat := fun k => R k 6
  let F : Nat → Nat := fun k => carry (R k) (W k - 7)
  have hU0 : U 0 = 9 := hseventh
  have hLeight : 8 ≤ L :=
    first_nine_width_eight s L ha hLseven hs0 hseventh
  have hWlower (k : Nat) : L ≤ W k := by
    induction k with
    | zero => exact Nat.le_refl L
    | succ k ih =>
        change L ≤ nextWidth (R k) (W k)
        unfold nextWidth
        split <;> omega
  have hW8 (k : Nat) : 8 ≤ W k := Nat.le_trans hLeight (hWlower k)
  have hF (k : Nat) : F k ≤ 1 :=
    carry_bounded (R k) (W k) (hr k).2.2.1 (W k - 7) (Nat.sub_le (W k) 7)
  have hu (k : Nat) :
      (U k + F k) / 10 = E k ∧
      (carry (R k) (W k) = 0 →
        U (k + 1) = (U k + carry (R k) 6) % 10 + (U k + F k) % 10) ∧
      (carry (R k) (W k) = 1 →
        U (k + 1) = (U k + carry (R k) 6) % 10 + (Z k + E k) % 10) :=
    following_column_laws (R k) (W k) 5 (hr k)
      (Nat.lt_of_lt_of_le (by decide : 6 < 8) (hW8 k))
  have hF0one : F 0 = 1 := by
    have h := (hu 0).1
    rw [hU0, hE0, nine_bit_quotient (F 0) (hF 0)] at h
    exact h
  have hl06 : carry (R 0) 6 = 0 := by
    change (Z 0 + (Y 0 + carry (R 0) 4) / 10) / 10 = 0
    rw [hz0one, hl05]
  have hU1 : U 1 = 9 := by
    have h := (hu 0).2.1 hg0
    rw [hU0, hl06, hF0one] at h
    exact h
  have hE1bit : E 1 = F 1 := by
    have h := (hu 1).1
    rw [hU1, nine_bit_quotient (F 1) (hF 1)] at h
    exact h.symm
  have hz1three : Z 1 = 3 := by simpa only [hE0] using hz1exact
  have hz2twelve : Z 2 = 12 := by simpa only [hE0] using hz2exact
  have hl16 : carry (R 1) 6 = 0 := by
    change (Z 1 + (Y 1 + carry (R 1) 4) / 10) / 10 = 0
    rw [hz1three, hl15]
  have hl26 : carry (R 2) 6 = 1 := by
    change (Z 2 + (Y 2 + carry (R 2) 4) / 10) / 10 = 1
    rw [hz2twelve, hl25]
  have hU2 : U 2 = 12 + F 1 := by
    have h := (hu 1).2.2 hg1
    rw [hU1, hl16, hz1three, hE1bit] at h
    exact seventh_second_value (F 1) (U 2) (hF 1) h
  have hE2one : E 2 = 1 := by
    have h := (hu 2).1
    rw [hU2] at h
    exact h.symm.trans
      (seventh_three_quotients (F 1) (F 2) 0 (hF 1) (hF 2) (by decide)).1
  have hU3 : U 3 = 5 + 2 * F 1 + F 2 := by
    have h := (hu 2).2.1 hg2
    rw [hU2, hl26] at h
    exact seventh_third_value (F 1) (F 2) (U 3) (hF 1) (hF 2) h
  have hE3zero : E 3 = 0 := by
    have h := (hu 3).1
    rw [hU3] at h
    exact h.symm.trans
      (seventh_three_quotients (F 1) (F 2) (F 3) (hF 1) (hF 2) (hF 3)).2.1
  have hz3six : Z 3 = 6 := by simpa only [hE0, hE2one] using hz3exact
  have hz4fifteen : Z 4 = 15 := by simpa only [hE0, hE2one] using hz4exact
  have hl36 : carry (R 3) 6 = 0 := by
    change (Z 3 + (Y 3 + carry (R 3) 4) / 10) / 10 = 0
    rw [hz3six, hl35]
  have hl46 : carry (R 4) 6 = 1 := by
    change (Z 4 + (Y 4 + carry (R 4) 4) / 10) / 10 = 1
    rw [hz4fifteen, hl45]
  have hU4 : U 4 = 11 + 2 * F 1 + F 2 := by
    have h := (hu 3).2.2 hg3
    rw [hU3, hl36, hz3six, hE3zero] at h
    have hh : U 4 = (5 + 2 * F 1 + F 2) % 10 + 6 := by
      simpa only [Nat.add_zero] using h
    exact seventh_fourth_value (F 1) (F 2) (U 4) (hF 1) (hF 2) hh
  have hE4one : E 4 = 1 := by
    have h := (hu 4).1
    rw [hU4] at h
    exact h.symm.trans
      (seventh_three_quotients (F 1) (F 2) (F 4) (hF 1) (hF 2) (hF 4)).2.2
  have hU5 : U 5 = 3 + 4 * F 1 + 2 * F 2 + F 4 := by
    have h := (hu 4).2.1 hg4
    rw [hU4, hl46] at h
    exact seventh_fifth_value (F 1) (F 2) (F 4) (U 5)
      (hF 1) (hF 2) (hF 4) h
  have hl17 : carry (R 1) 7 = 0 := by
    change (U 1 + carry (R 1) 6) / 10 = 0
    rw [hU1, hl16]
  have hW2 : W 2 = W 1 + 1 := by
    change nextWidth (R 1) (W 1) = W 1 + 1
    unfold nextWidth
    rw [if_neg (by rw [hg1]; decide)]
  have hport : F 1 = 1 → F 2 = 0 := by
    intro hF1
    have h :=
      GrowingNineUpperCutBoundary.growing_nine_zero_low_upper_one_forces_next_upper_zero
        (R 1) (W 1) (hr 1) hg1 6
        (Nat.lt_of_lt_of_le (by decide : 6 < 8) (hW8 1)) hU1 hl17 hF1
    change carry (R 2) ((W 1 + 1) - 7) = 0 at h
    change carry (R 2) (W 2 - 7) = 0
    rw [hW2]
    exact h
  have hU5small : U 5 ≤ 8 :=
    seventh_fifth_small (F 1) (F 2) (F 4) (U 5)
      (hF 1) (hF 2) (hF 4) hport hU5
  have hE5zero : E 5 = 0 :=
    (hu 5).1.symm.trans (small_with_bit_quotient (U 5) (F 5) hU5small (hF 5))
  have hz6five : Z 6 = 5 := by
    have h := hz6linear
    rw [hE2one, hE4one, hE5zero] at h
    exact sixth_five_from_linear (Z 6) h
  obtain ⟨hE7one, hE8one⟩ :=
    fifth_sixth_tail_cuts (Z 6) (E 7) (E 8) hz6five htail
  have hz5twelve : Z 5 = 12 := by
    simpa only [hE0, hE2one, hE4one] using hz5exact
  have hl56 : carry (R 5) 6 = 1 := by
    change (Z 5 + (Y 5 + carry (R 5) 4) / 10) / 10 = 1
    rw [hz5twelve, hl55]
  have hU6linear : U 6 = 7 + 8 * F 1 + 4 * F 2 + 2 * F 4 + F 5 := by
    have h := (hu 5).2.1 hg5
    rw [hl56] at h
    have hh := seventh_sixth_value (U 5) (F 5) (U 6) hU5small (hF 5) h
    exact seventh_sixth_linear (F 1) (F 2) (F 4) (F 5) (U 5) (U 6) hU5 hh
  have hl66 : carry (R 6) 6 = 0 := by
    change (Z 6 + (Y 6 + carry (R 6) 4) / 10) / 10 = 0
    rw [hz6five, hl65]
  have hl76 : carry (R 7) 6 = 1 := by
    change (Z 7 + (Y 7 + carry (R 7) 4) / 10) / 10 = 1
    rw [hz7exact, hz6five, hl75]
  have hU7 : U 7 = U 6 % 10 + 5 + E 6 := by
    have h := (hu 6).2.2 hg6
    rw [hl66, hz6five] at h
    have hsmall : 5 + E 6 < 10 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left (he 6) 5) (by decide : 6 < 10)
    rw [Nat.mod_eq_of_lt hsmall] at h
    simpa only [Nat.add_zero, Nat.add_assoc] using h
  have hU8 : U 8 = (U 7 + 1) % 10 + (U 7 + F 7) % 10 := by
    have h := (hu 7).2.1 hg7
    rw [hl76] at h
    exact h
  have hF7cut : (U 7 + F 7) / 10 = 1 := by
    have h := (hu 7).1
    rw [hE7one] at h
    exact h
  have hF8cut : (U 8 + F 8) / 10 = 1 := by
    have h := (hu 8).1
    rw [hE8one] at h
    exact h
  have hU6bound : U 6 ≤ 18 :=
    (hr 6).2.2.1 6 (Nat.lt_of_lt_of_le (by decide : 6 < 8) (hW8 6))
  have hU6support : U 6 = 9 ∨ U 6 = 18 :=
    terminal_seventh_support (U 6) (U 7) (U 8) (F 6) (F 7) (F 8) (E 6)
      hU6bound (hF 6) (hF 7) (hF 8) (hu 6).1.symm hU7 hF7cut hU8 hF8cut
  obtain ⟨hF2zero, hF4one, hF5eq, hU6out⟩ :=
    terminal_seventh_parameters (F 1) (F 2) (F 4) (F 5) (U 6)
      (hF 1) (hF 2) (hF 4) (hF 5) hU6linear hU6support
  change 8 ≤ L ∧ E 2 = 1 ∧ E 4 = 1 ∧ E 5 = 0 ∧ Z 6 = 5 ∧
    E 7 = 1 ∧ E 8 = 1 ∧ F 2 = 0 ∧ F 4 = 1 ∧ F 5 = F 1 ∧
    U 6 = 9 + 9 * F 1 ∧ (s 7 = 9 → 9 ≤ L ∧ F 1 = 1 ∧ U 6 = 18)
  refine ⟨hLeight, hE2one, hE4one, hE5zero, hz6five, hE7one, hE8one,
    hF2zero, hF4one, hF5eq, hU6out, ?_⟩
  intro heighth
  let V : Nat → Nat := fun k => R k 7
  let G : Nat → Nat := fun k => carry (R k) (W k - 8)
  have hV0 : V 0 = 9 := heighth
  have hG (k : Nat) : G k ≤ 1 :=
    carry_bounded (R k) (W k) (hr k).2.2.1 (W k - 8) (Nat.sub_le (W k) 8)
  have hv (k : Nat) :
      (V k + G k) / 10 = F k ∧
      (carry (R k) (W k) = 0 →
        V (k + 1) = (V k + carry (R k) 7) % 10 + (V k + G k) % 10) ∧
      (carry (R k) (W k) = 1 →
        V (k + 1) = (V k + carry (R k) 7) % 10 + (U k + F k) % 10) :=
    following_column_laws (R k) (W k) 6 (hr k)
      (Nat.lt_of_lt_of_le (by decide : 7 < 8) (hW8 k))
  have hG0one : G 0 = 1 := by
    have h := (hv 0).1
    rw [hV0, hF0one, nine_bit_quotient (G 0) (hG 0)] at h
    exact h
  have hl07 : carry (R 0) 7 = 0 := by
    change (U 0 + carry (R 0) 6) / 10 = 0
    rw [hU0, hl06]
  have hV1 : V 1 = 9 := by
    have h := (hv 0).2.1 hg0
    rw [hV0, hl07, hG0one] at h
    exact h
  have hV2 : V 2 = 9 + (9 + F 1) % 10 := by
    have h := (hv 1).2.2 hg1
    rw [hV1, hl17, hU1] at h
    exact h
  have hG2cut : (V 2 + G 2) / 10 = 0 := by
    have h := (hv 2).1
    rw [hF2zero] at h
    exact h
  have hF1one : F 1 = 1 :=
    two_nines_force_seventh_cut (F 1) (G 2) (V 2) (hF 1) hV2 hG2cut
  have hU6eighteen : U 6 = 18 := by
    simpa only [hF1one] using hU6out
  exact ⟨second_nine_width_nine s L ha hLeight hs0 heighth, hF1one, hU6eighteen⟩

theorem nine_step_nine_nine_one_sixth_eighteen_forces_initial_upper_sixth
    (s : Nat → Nat) (L : Nat) (ha : Admissible L s) (hL : 3 ≤ L)
    (hclock : ∀ k : Fin 9,
      carry (iterPairs s L k.val).2 (iterPairs s L k.val).1 =
        ([0, 1, 0, 1, 0, 0, 1, 0, 0] : List Nat).getD k.val 0)
    (hheads : ∀ k : Fin 7,
      (iterPairs s L k.val).2 0 =
        ([7, 14, 5, 11, 2, 5, 11] : List Nat).getD k.val 0 ∧
      (iterPairs s L k.val).2 1 =
        ([4, 8, 13, 7, 9, 9, 9] : List Nat).getD k.val 0)
    (hthird : s 2 = 9 ∨ s 2 = 17 ∨ s 2 = 18)
    (_hterminal : ∀ i, i < (iterPairs s L 9).1 →
      (iterPairs s L 9).2 i ≤ 9)
    (hs3 : s 3 = 9) (hs4 : s 4 = 9) (hq3 : (iterPairs s L 6).2 3 = 9) :
    s 5 = 1 → (iterPairs s L 6).2 4 = 18 → carry s (L - 6) = 1 := by
  intro hfirst hfinal
  exact (nine_step_detailed_terminal_trace s L ha hL hclock hheads hthird _hterminal hs3 hs4 hq3 hfirst hfinal).1

theorem nine_step_nine_nine_eighteen_sixth_tail_cases
    (s : Nat → Nat) (L : Nat) (ha : Admissible L s) (hL : 3 ≤ L)
    (hclock : ∀ k : Fin 9,
      carry (iterPairs s L k.val).2 (iterPairs s L k.val).1 =
        ([0, 1, 0, 1, 0, 0, 1, 0, 0] : List Nat).getD k.val 0)
    (hheads : ∀ k : Fin 7,
      (iterPairs s L k.val).2 0 =
        ([7, 14, 5, 11, 2, 5, 11] : List Nat).getD k.val 0 ∧
      (iterPairs s L k.val).2 1 =
        ([4, 8, 13, 7, 9, 9, 9] : List Nat).getD k.val 0)
    (hthird : s 2 = 9 ∨ s 2 = 17 ∨ s 2 = 18)
    (_hterminal : ∀ i, i < (iterPairs s L 9).1 →
      (iterPairs s L 9).2 i ≤ 9)
    (hs3 : s 3 = 9) (hs4 : s 4 = 9) (hq3 : (iterPairs s L 6).2 3 = 9) :
    s 5 = 1 → (iterPairs s L 6).2 4 = 18 →
    let R : Nat → Nat → Nat := fun k => (iterPairs s L k).2
    let W : Nat → Nat := fun k => (iterPairs s L k).1
    let E : Nat → Nat := fun k => carry (R k) (W k - 6)
    let Z : Nat → Nat := fun k => R k 5
    7 ≤ L ∧ carry (R 7) (W 7 - 5) = 1 ∧ carry (R 8) (W 8 - 5) = 1 ∧
      ((E 2 = 0 ∧ E 4 = 0 ∧ E 5 = 1 ∧ Z 6 = 0 ∧ E 7 = 1 ∧ E 8 = 1) ∨
       (E 2 = 1 ∧ E 4 = 1 ∧ E 5 = 0 ∧ Z 6 = 5 ∧ E 7 = 1 ∧ E 8 = 1) ∨
       (E 2 = 1 ∧ E 4 = 1 ∧ E 5 = 1 ∧ Z 6 = 6)) := by
  intro hfirst hfinal
  exact (nine_step_detailed_terminal_trace s L ha hL hclock hheads hthird _hterminal hs3 hs4 hq3 hfirst hfinal).2.1

theorem nine_step_nine_nine_eighteen_seventh_tail_profile
    (s : Nat → Nat) (L : Nat) (ha : Admissible L s) (hL : 3 ≤ L)
    (hclock : ∀ k : Fin 9,
      carry (iterPairs s L k.val).2 (iterPairs s L k.val).1 =
        ([0, 1, 0, 1, 0, 0, 1, 0, 0] : List Nat).getD k.val 0)
    (hheads : ∀ k : Fin 7,
      (iterPairs s L k.val).2 0 =
        ([7, 14, 5, 11, 2, 5, 11] : List Nat).getD k.val 0 ∧
      (iterPairs s L k.val).2 1 =
        ([4, 8, 13, 7, 9, 9, 9] : List Nat).getD k.val 0)
    (hthird : s 2 = 9 ∨ s 2 = 17 ∨ s 2 = 18)
    (_hterminal : ∀ i, i < (iterPairs s L 9).1 →
      (iterPairs s L 9).2 i ≤ 9)
    (hs3 : s 3 = 9) (hs4 : s 4 = 9) (hq3 : (iterPairs s L 6).2 3 = 9) :
    s 5 = 1 → (iterPairs s L 6).2 4 = 18 → s 6 = 9 →
    let R : Nat → Nat → Nat := fun k => (iterPairs s L k).2
    let W : Nat → Nat := fun k => (iterPairs s L k).1
    let E : Nat → Nat := fun k => carry (R k) (W k - 6)
    let Z : Nat → Nat := fun k => R k 5
    let F : Nat → Nat := fun k => carry (R k) (W k - 7)
    let U : Nat → Nat := fun k => R k 6
    8 ≤ L ∧ E 2 = 1 ∧ E 4 = 1 ∧ E 5 = 0 ∧ Z 6 = 5 ∧
      E 7 = 1 ∧ E 8 = 1 ∧ F 2 = 0 ∧ F 4 = 1 ∧ F 5 = F 1 ∧
      U 6 = 9 + 9 * F 1 ∧ (s 7 = 9 → 9 ≤ L ∧ F 1 = 1 ∧ U 6 = 18) := by
  intro hfirst hfinal hseventh
  exact (nine_step_detailed_terminal_trace s L ha hL hclock hheads hthird _hterminal hs3 hs4 hq3 hfirst hfinal).2.2 hseventh

#print axioms P196.Actual196NongrowthAdjacency.OuterElevenNineNineNineEighteenPressure.nine_step_nine_nine_one_sixth_eighteen_forces_initial_upper_sixth
#print axioms P196.Actual196NongrowthAdjacency.OuterElevenNineNineNineEighteenPressure.nine_step_nine_nine_eighteen_sixth_tail_cases
#print axioms P196.Actual196NongrowthAdjacency.OuterElevenNineNineNineEighteenPressure.nine_step_nine_nine_eighteen_seventh_tail_profile
end P196.Actual196NongrowthAdjacency.OuterElevenNineNineNineEighteenPressure
