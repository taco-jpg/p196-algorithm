import P196.Actual196NongrowthAdjacency.OuterElevenNine010aThirdAlignment
import P196.Actual196NongrowthAdjacency.OuterElevenNineFifthColumnPhysical
import P196.Actual196NongrowthAdjacency.OuterElevenNineFifthColumnArithmetic

namespace P196.Actual196NongrowthAdjacency.OuterElevenNineNineNineForwardSeventeenBound

open DecimalDigits FoldedDecimal
open OverflowCarryNormalization CarryHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-!
The original SAME nine-step history with initial fourth/fifth9 and row6 fourth9
turns an initial sixth coefficient1 into row6 fifth at least17.
All original history premises and actual carry cuts are retained.
The sixth profile is an explicit conclusion-side input, supplied separately
by the actual Head749 predecessor theorem. No independent witness is used.
The old initial-nine-nine physical helper/prefix bodies are exact source reuse.
This new module imports only the three established alignment/fifth providers.
Source-only: native elaboration and independent review remain pending.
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
      (iterPairs s L 5).2 3 = 14 := by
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
  exact ⟨ht0, hb0zero, htd1, htd2, hd3, hd4, hd5⟩

private theorem one_sixth_first_interval
    (e u : Nat) (he : e ≤ 1)
    (hu : u = 1 % 10 + (1 + e) % 10) : 2 ≤ u ∧ u ≤ 3 := by
  have hs : 1 + e < 10 := by omega
  rw [Nat.mod_eq_of_lt hs] at hu
  change u = 1 + (1 + e) at hu
  exact ⟨by omega, by omega⟩

private theorem sixth_upper_cut_zero_of_eight
    (z e c : Nat) (hz : z ≤ 8) (he : e ≤ 1)
    (hcut : (z + e) / 10 = c) : c = 0 := by
  have hs : z + e < 10 := by omega
  rw [Nat.div_eq_of_lt hs] at hcut
  exact hcut.symm

private theorem growing_two_three_sixth_interval
    (z u : Nat) (hzlo : 2 ≤ z) (hzhi : z ≤ 3)
    (hu : u = (z + 1) % 10 + 8) : 11 ≤ u ∧ u ≤ 12 := by
  have hs : z + 1 < 10 := by omega
  rw [Nat.mod_eq_of_lt hs] at hu
  exact ⟨by omega, by omega⟩

private theorem nongrowing_eleven_twelve_sixth_interval
    (z e u : Nat) (hzlo : 11 ≤ z) (hzhi : z ≤ 12) (he : e ≤ 1)
    (hu : u = (z + 1) % 10 + (z + e) % 10) : 3 ≤ u ∧ u ≤ 6 := by
  have hq1 : (z + 1) / 10 = 1 := by omega
  have hq2 : (z + e) / 10 = 1 := by omega
  have hm1 := Nat.mod_add_div (z + 1) 10
  have hm2 := Nat.mod_add_div (z + e) 10
  rw [hq1] at hm1
  rw [hq2] at hm2
  exact ⟨by omega, by omega⟩

private theorem growing_three_six_sixth_interval
    (z u : Nat) (hzlo : 3 ≤ z) (hzhi : z ≤ 6)
    (hu : u = (z + 1) % 10 + 8) : 12 ≤ u ∧ u ≤ 15 := by
  have hs : z + 1 < 10 := by omega
  rw [Nat.mod_eq_of_lt hs] at hu
  exact ⟨by omega, by omega⟩

private theorem final_fifth_with_second_fourth_cuts_one
    (y c : Nat) (h : y = 11 + 4 * 1 + 2 * 1 + c) : 17 ≤ y := by
  omega

/-- The SAME second and fourth sixth-column cuts force the final fifth coefficient at least17. -/
theorem nine_step_nine_nine_sixth_one_fifth_ge_seventeen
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
    s 5 = 1 → 17 ≤ (iterPairs s L 6).2 4 := by
  intro hsixth
  obtain ⟨hs2, hb0zero, hx1, hx2, hx3, hx4, hx5⟩ :=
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
  have hz0one : Z 0 = 1 := hsixth
  rw [hz0one] at hz1
  obtain ⟨hz1lo, hz1hi⟩ := one_sixth_first_interval (E 0) (Z 1) (he 0) hz1
  have hc1zero : C 1 = 0 := sixth_upper_cut_zero_of_eight
    (Z 1) (E 1) (C 1) (Nat.le_trans hz1hi (by decide : 3 ≤ 8)) (he 1) (hz 1).1
  have hl15 : (Y 1 + carry (R 1) 4) / 10 = 1 := by
    rw [hy1, hl14]
  have hz2 : Z 2 = (Z 1 + 1) % 10 + 8 := by
    have h := (hz 1).2.2 hg1
    rw [hl15, hy1, hc1zero] at h
    exact h
  obtain ⟨hz2lo, hz2hi⟩ := growing_two_three_sixth_interval
    (Z 1) (Z 2) hz1lo hz1hi hz2
  have hc2one : C 2 = 1 := (hz 2).1.symm.trans
    (high_digit_cut (Z 2) (E 2)
      (Nat.le_trans (by decide : 10 ≤ 11) hz2lo)
      (Nat.le_trans hz2hi (by decide : 12 ≤ 18)) (he 2))
  have hl25 : (Y 2 + carry (R 2) 4) / 10 = 1 := by
    rw [hy2, hl24]
  have hz3 : Z 3 = (Z 2 + 1) % 10 + (Z 2 + E 2) % 10 := by
    have h := (hz 2).2.1 hg2
    rw [hl25] at h
    exact h
  obtain ⟨hz3lo, hz3hi⟩ := nongrowing_eleven_twelve_sixth_interval
    (Z 2) (E 2) (Z 3) hz2lo hz2hi (he 2) hz3
  have hc3zero : C 3 = 0 := sixth_upper_cut_zero_of_eight
    (Z 3) (E 3) (C 3) (Nat.le_trans hz3hi (by decide : 6 ≤ 8)) (he 3) (hz 3).1
  have hl35 : (Y 3 + carry (R 3) 4) / 10 = 1 := by
    rw [hy3, hc2one, hl34]
  have hz4 : Z 4 = (Z 3 + 1) % 10 + 8 := by
    have h := (hz 3).2.2 hg3
    rw [hl35, hy3, hc2one, hc3zero] at h
    exact h
  obtain ⟨hz4lo, hz4hi⟩ := growing_three_six_sixth_interval
    (Z 3) (Z 4) hz3lo hz3hi hz4
  have hc4one : C 4 = 1 := (hz 4).1.symm.trans
    (high_digit_cut (Z 4) (E 4)
      (Nat.le_trans (by decide : 10 ≤ 12) hz4lo)
      (Nat.le_trans hz4hi (by decide : 15 ≤ 18)) (he 4))
  rw [hc2one, hc4one] at hy6
  exact final_fifth_with_second_fourth_cuts_one (Y 6) (C 5) hy6

#print axioms P196.Actual196NongrowthAdjacency.OuterElevenNineNineNineForwardSeventeenBound.nine_step_nine_nine_sixth_one_fifth_ge_seventeen

end P196.Actual196NongrowthAdjacency.OuterElevenNineNineNineForwardSeventeenBound
