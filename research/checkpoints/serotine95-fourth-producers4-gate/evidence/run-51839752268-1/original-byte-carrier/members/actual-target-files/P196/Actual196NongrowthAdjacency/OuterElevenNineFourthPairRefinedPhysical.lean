import P196.Actual196NongrowthAdjacency.OuterElevenNineFourthPairPhysical
import P196.Actual196NongrowthAdjacency.OuterElevenNineFifthColumnPhysical
import P196.Actual196NongrowthAdjacency.OuterElevenNineFifthColumnArithmetic

namespace P196.Actual196NongrowthAdjacency.OuterElevenNineFourthPairRefinedPhysical

open DecimalDigits FoldedDecimal
open OverflowCarryNormalization CarryHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-!
Eleven necessary fourth-coordinate pairs on the SAME physical history.
The public thirteen-pair theorem is reused unchanged. Its initial9 cases
with row-six fourth4 or7 are removed using actual fifth-column equations.
All rows, widths, old cuts, and new cuts below belong to iterPairs s L.
The terminal hypothesis remains the entire physical ninth row.
No saved268-table membership, candidate realization, or original196
membership is used. All new dependencies require native acceptance.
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

private theorem high_chain (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 4 ≤ L) :
    carry q (L - 3) = (q 3 + carry q (L - 4)) / 10 ∧
    carry q (L - 2) = (q 2 + carry q (L - 3)) / 10 ∧
    carry q (L - 1) = (q 1 + carry q (L - 2)) / 10 := by
  have h3 : L - 1 - 3 = L - 4 := by omega
  have h2 : L - 1 - 2 = L - 3 := by omega
  have h1 : L - 1 - 1 = L - 2 := by omega
  refine ⟨?_, ?_, ?_⟩
  · simpa only [h3] using
      (folded_carry_transition q L 3 (by omega) ha.2.2.2.1).2
  · simpa only [h2] using
      (folded_carry_transition q L 2 (by omega) ha.2.2.2.1).2
  · simpa only [h1] using
      (folded_carry_transition q L 1 (by omega) ha.2.2.2.1).2

private theorem growth_1197 (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 4 ≤ L)
    (h0 : q 0 = 11) (h1 : q 1 = 9) (h2 : q 2 = 9) (h3 : q 3 = 7)
    (hg : carry q L = 1) :
    nextColumns q L 0 = 2 ∧ nextColumns q L 1 = 1 ∧
    nextColumns q L 2 = 9 ∧ nextColumns q L 3 = 17 := by
  obtain ⟨hh3, hh2, hh1⟩ := high_chain q L ha hL
  have hb := carry_bounded q L ha.2.2.1 (L - 4) (by omega)
  rw [h3] at hh3
  have hhi3 : carry q (L - 3) = 0 := by omega
  rw [h2, hhi3] at hh2
  have hhi2 : carry q (L - 2) = 0 := by omega
  rw [h1, hhi2] at hh1
  have hhi1 : carry q (L - 1) = 0 := by omega
  have hl1 : carry q 1 = 1 := by simp [carry, h0]
  have hl2 : carry q 2 = 1 := by simp [carry, h0, h1]
  have hl3 : carry q 3 = 1 := by simp [carry, h0, h1, h2]
  have hl4 : carry q 4 = 0 := by simp [carry, h0, h1, h2, h3]
  have hi1 : L - 1 + 1 = L := by omega
  have hi2 : L - 2 + 1 = L - 1 := by omega
  have hi3 : L - 3 + 1 = L - 2 := by omega
  have he0 := next_column_overflow_outer q L ha.1 hg
  have he1 := next_column_overflow_interior q L 1 (by decide)
    (by omega) ha.2.2.2.1 hg
  have he2 := next_column_overflow_interior q L 2 (by decide)
    (by omega) ha.2.2.2.1 hg
  have he3 := next_column_overflow_interior q L 3 (by decide)
    (by omega) ha.2.2.2.1 hg
  rw [hl1, h0] at he0
  rw [hi1, hl2, hg, h1, h0, hl1, hhi1] at he1
  rw [hi2, hl3, hhi1, h2, h1, hl2, hhi2] at he2
  rw [hi3, hl4, hhi2, h3, h2, hl3, hhi3] at he3
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem nongrowth_21917 (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 4 ≤ L)
    (h0 : q 0 = 2) (h1 : q 1 = 1) (h2 : q 2 = 9) (h3 : q 3 = 17)
    (hg : carry q L = 0) :
    nextColumns q L 0 = 4 ∧ nextColumns q L 1 = 3 ∧
    nextColumns q L 2 = 9 ∧
    nextColumns q L 3 = 14 + carry q (L - 4) := by
  obtain ⟨hh3, hh2, hh1⟩ := high_chain q L ha hL
  have hb := carry_bounded q L ha.2.2.1 (L - 4) (by omega)
  rw [h3] at hh3
  have hhi3 : carry q (L - 3) = 1 := by omega
  rw [h2, hhi3] at hh2
  have hhi2 : carry q (L - 2) = 1 := by omega
  rw [h1, hhi2] at hh1
  have hhi1 : carry q (L - 1) = 0 := by omega
  have hl0 : carry q 0 = 0 := rfl
  have hl1 : carry q 1 = 0 := by simp [carry, h0]
  have hl2 : carry q 2 = 0 := by simp [carry, h0, h1]
  have hl3 : carry q 3 = 0 := by simp [carry, h0, h1, h2]
  have hl4 : carry q 4 = 1 := by simp [carry, h0, h1, h2, h3]
  have hi1 : L - 1 - 1 = L - 2 := by omega
  have hi2 : L - 1 - 2 = L - 3 := by omega
  have hi3 : L - 1 - 3 = L - 4 := by omega
  have he0 := next_column_no_overflow q L 0 (by omega) ha.2.2.2.1 hg
  have he1 := next_column_no_overflow q L 1 (by omega) ha.2.2.2.1 hg
  have he2 := next_column_no_overflow q L 2 (by omega) ha.2.2.2.1 hg
  have he3 := next_column_no_overflow q L 3 (by omega) ha.2.2.2.1 hg
  simp only [Nat.sub_zero] at he0
  rw [hl1, hg, h0, hl0, hhi1] at he0
  rw [hi1, hl2, hhi1, h1, hl1, hhi2] at he1
  rw [hi2, hl3, hhi2, h2, hl2, hhi3] at he2
  rw [hi3, hl4, hhi3, h3, hl3] at he3
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Eleven necessary pairs, with precisely the original physical hypotheses. -/
theorem nine_step_fourth_pair_eleven_support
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
    (hterminal : ∀ i, i < (iterPairs s L 9).1 →
      (iterPairs s L 9).2 i ≤ 9) :
    ((s 3 = 2 ∨ s 3 = 6) ∧
      ((iterPairs s L 6).2 3 = 4 ∨ (iterPairs s L 6).2 3 = 5 ∨
        (iterPairs s L 6).2 3 = 9)) ∨
    ((s 3 = 4 ∨ s 3 = 8) ∧ (iterPairs s L 6).2 3 = 9) ∨
    (s 3 = 9 ∧
      ((iterPairs s L 6).2 3 = 5 ∨ (iterPairs s L 6).2 3 = 6 ∨
        (iterPairs s L 6).2 3 = 9)) := by
  have hpair :=
    P196.Actual196NongrowthAdjacency.OuterElevenNineFourthPairPhysical.nine_step_fourth_pair_support
      s L ha hL hclock hheads hthird hterminal
  rcases hpair with h26 | h48 | ⟨hs3, hend⟩
  · exact Or.inl h26
  · exact Or.inr (Or.inl h48)
  · refine Or.inr (Or.inr ⟨hs3, ?_⟩)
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
    obtain ⟨ht0, ht1, ht2, ht3, ht4, ht5, ht6⟩ :=
      P196.Actual196NongrowthAdjacency.OuterElevenNine010aThirdAlignment.six_step_third_alignment
        s L ha hL hclock6 hheads hthird
    have hs0 : s 0 = 7 := (hheads ⟨0, by decide⟩).1
    have hs1 : s 1 = 4 := (hheads ⟨0, by decide⟩).2
    let R : Nat → Nat → Nat := fun k => (iterPairs s L k).2
    let W : Nat → Nat := fun k => (iterPairs s L k).1
    let X : Nat → Nat := fun k => R k 3
    let Y : Nat → Nat := fun k => R k 4
    let B : Nat → Nat := fun k => carry (R k) (W k - 4)
    let C : Nat → Nat := fun k => carry (R k) (W k - 5)
    have hx0 : X 0 = 9 := hs3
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
          s L ha hL hs0 hs1 ht0 k
      exact ⟨hwidth, hhigh4, hhigh5, hcut.symm, hno, hyes⟩
    have hw (k : Nat) : 4 ≤ W k := by
      have hh := (hf k).1
      omega
    have hb (k : Nat) : B k ≤ 1 := (hf k).2.1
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
    have hx (k : Nat) : X k ≤ 18 :=
      (hr k).2.2.1 3 (by have hh := hw k; omega)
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
    have hp60 : R 6 0 = 11 := (hheads ⟨6, by decide⟩).1
    have hp61 : R 6 1 = 9 := (hheads ⟨6, by decide⟩).2
    have hp62 : R 6 2 = 9 := ht6
    have hn0 : R 1 2 = 9 + (9 + (X 0 + B 0) / 10) % 10 ∧
        X 1 = X 0 % 10 + (X 0 + B 0) % 10 := by
      simpa only [Nat.add_zero] using
        ng_formulas (R 0) (W 0) 9 0 0 (hr 0) (hw 0) hp02 hl02 hl03 hg0
    have hb0zero : B 0 = 0 := by
      have hbit : B 0 = 0 ∨ B 0 = 1 := by
        have hh := hb 0
        omega
      rcases hbit with hzero | hone
      · exact hzero
      · have hh := hn0.1
        rw [hp12, hx0, hone] at hh
        omega
    have hc0 : 9 + B 0 < 10 := by omega
    have he0 : X 1 = 18 + B 0 := by
      have hh := hn0.2
      rw [hx0, hb0zero] at hh
      rw [hb0zero]
      exact hh
    have he1 : X 2 = (X 1 + 1) % 10 + 8 + (X 1 + B 1) / 10 := by
      have hh : X 2 = (X 1 + 1) % 10 +
          (18 + (X 1 + B 1) / 10) % 10 :=
        g_formula (R 1) (W 1) 18 1 (hr 1) (hw 1) hp12 hl13 hg1
      have hq : (X 1 + B 1) / 10 ≤ 1 := by
        have hxx := hx 1
        have hbb := hb 1
        omega
      have hd : (18 + (X 1 + B 1) / 10) / 10 = 1 := by omega
      have hm := Nat.mod_add_div (18 + (X 1 + B 1) / 10) 10
      omega
    have hn2 : R 3 2 = 8 + (17 + (X 2 + B 2) / 10) % 10 ∧
        X 3 = (X 2 + 1) % 10 + (X 2 + B 2) % 10 := by
      simpa only using
        ng_formulas (R 2) (W 2) 17 1 1 (hr 2) (hw 2) hp22 hl22 hl23 hg2
    have he3 : X 4 = (X 3 + 1) % 10 + 6 + (X 3 + B 3) / 10 := by
      have hh : X 4 = (X 3 + 1) % 10 +
          (16 + (X 3 + B 3) / 10) % 10 :=
        g_formula (R 3) (W 3) 16 1 (hr 3) (hw 3) hp32 hl33 hg3
      have hq : (X 3 + B 3) / 10 ≤ 1 := by
        have hxx := hx 3
        have hbb := hb 3
        omega
      have hd : (16 + (X 3 + B 3) / 10) / 10 = 1 := by omega
      have hm := Nat.mod_add_div (16 + (X 3 + B 3) / 10) 10
      omega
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
    change X 6 = 4 ∨ X 6 = 5 ∨ X 6 = 6 ∨ X 6 = 7 ∨ X 6 = 9 at hend
    change X 6 = 5 ∨ X 6 = 6 ∨ X 6 = 9
    rcases hend with hfour | hfive | hsix | hseven | hnine
    · obtain ⟨hb2eq, hb4eq, hb5eq⟩ :
          B 2 = 0 ∧ B 4 = 1 ∧ B 5 = 0 := by
        have hbb2 := hb 2
        have hbb4 := hb 4
        have hbb5 := hb 5
        omega
      have hd3 : X 3 = 17 := by omega
      have hd4 : X 4 = 15 := by omega
      have fy2 : Y 2 = (Y 1 + 1) % 10 + (18 + B 1) % 10 := by
        simpa only [htd1, hl13, Nat.reduceAdd, Nat.reduceDiv] using fg 1 hg1
      have fc2 : (Y 2 + C 2) / 10 = 0 := by
        simpa only [hb2eq] using fcut 2
      have fy3 : Y 3 = (Y 2 + 1) % 10 + (Y 2 + C 2) % 10 := by
        simpa only [htd2, hl23, Nat.reduceAdd, Nat.reduceDiv] using fng 2 hg2
      have fy4 : Y 4 = (Y 3 + 1) % 10 + (17 + B 3) % 10 := by
        simpa only [hd3, hl33, Nat.reduceAdd, Nat.reduceDiv] using fg 3 hg3
      have fc4 : (Y 4 + C 4) / 10 = 1 := by
        simpa only [hb4eq] using fcut 4
      have fy5 : Y 5 = (Y 4 + 1) % 10 + (Y 4 + C 4) % 10 := by
        simpa only [hd4, hl43, Nat.reduceAdd, Nat.reduceDiv] using fng 4 hg4
      have fc5 : (Y 5 + C 5) / 10 = 0 := by
        simpa only [hb5eq] using fcut 5
      exact False.elim
        (P196.Actual196NongrowthAdjacency.OuterElevenNineFifthColumnArithmetic.nine_four_fifth_equations_impossible
          (Y 1) (Y 2) (Y 3) (Y 4) (Y 5) (B 1) (B 3) (C 2) (C 4) (C 5)
          (hb 1) (hb 3) (hc 2) (hc 4) (hc 5)
          fy2 fc2 fy3 fy4 fc4 fy5 fc5)
    · exact Or.inl hfive
    · exact Or.inr (Or.inl hsix)
    · obtain ⟨hb2eq, hb4eq, hb5eq⟩ :
          B 2 = 1 ∧ B 4 = 0 ∧ B 5 = 1 := by
        have hbb2 := hb 2
        have hbb4 := hb 4
        have hbb5 := hb 5
        omega
      have hd3 : X 3 = 18 := by omega
      have hd4 : X 4 = 16 := by omega
      have hd5 : X 5 = 13 := by omega
      have fy4 : Y 4 = (Y 3 + 1) % 10 + (18 + B 3) % 10 := by
        simpa only [hd3, hl33, Nat.reduceAdd, Nat.reduceDiv] using fg 3 hg3
      have fc4 : (Y 4 + C 4) / 10 = 0 := by
        simpa only [hb4eq] using fcut 4
      have fy5 : Y 5 = (Y 4 + 1) % 10 + (Y 4 + C 4) % 10 := by
        simpa only [hd4, hl43, Nat.reduceAdd, Nat.reduceDiv] using fng 4 hg4
      have fc5 : (Y 5 + C 5) / 10 = 1 := by
        simpa only [hb5eq] using fcut 5
      have fy6 : Y 6 = (Y 5 + 1) % 10 + (Y 5 + C 5) % 10 := by
        simpa only [hd5, hl53, Nat.reduceAdd, Nat.reduceDiv] using fng 5 hg5
      have hl63 : carry (R 6) 3 = 1 := by
        simp [carry, hp60, hp61, hp62]
      have hg6 : carry (R 6) (W 6) = 1 := hclock ⟨6, by decide⟩
      obtain ⟨hp70, hp71, hp72, hx7⟩ :
          R 7 0 = 2 ∧ R 7 1 = 1 ∧ R 7 2 = 9 ∧ X 7 = 17 :=
        growth_1197 (R 6) (W 6) (hr 6) (hw 6) hp60 hp61 hp62 hseven hg6
      have hl73 : carry (R 7) 3 = 0 := by
        simp [carry, hp70, hp71, hp72]
      have hg7 : carry (R 7) (W 7) = 0 := hclock ⟨7, by decide⟩
      obtain ⟨hp80, hp81, hp82, hx8b⟩ :
          R 8 0 = 4 ∧ R 8 1 = 3 ∧ R 8 2 = 9 ∧ X 8 = 14 + B 7 :=
        nongrowth_21917 (R 7) (W 7) (hr 7) (hw 7) hp70 hp71 hp72 hx7 hg7
      have hl82 : carry (R 8) 2 = 0 := by
        simp [carry, hp80, hp81]
      have hl83 : carry (R 8) 3 = 0 := by
        simp [carry, hp80, hp81, hp82]
      have hg8 : carry (R 8) (W 8) = 0 := hclock ⟨8, by decide⟩
      have hfourth9 : X 9 = X 8 % 10 + (X 8 + B 8) % 10 := by
        simpa only [Nat.add_zero] using
          (ng_formulas (R 8) (W 8) 9 0 0 (hr 8) (hw 8) hp82 hl82 hl83 hg8).2
      have htermX : X 9 ≤ 9 :=
        hterminal 3 (by have hh := hw 9; change 3 < W 9; omega)
      have hb7zero : B 7 = 0 := by
        have hbb7 := hb 7
        have hbb8 := hb 8
        have hd0 : X 8 / 10 = 1 := by omega
        have hd1 : (X 8 + B 8) / 10 = 1 := by omega
        have hm0 := Nat.mod_add_div (X 8) 10
        have hm1 := Nat.mod_add_div (X 8 + B 8) 10
        omega
      have hx8 : X 8 = 14 := by omega
      have fy7 : Y 7 = Y 6 % 10 + (7 + B 6) % 10 := by
        simpa only [hseven, hl63, Nat.reduceAdd, Nat.reduceDiv, Nat.add_zero] using fg 6 hg6
      have fc7 : (Y 7 + C 7) / 10 = 0 := by
        simpa only [hb7zero] using fcut 7
      have fy8 : Y 8 = (Y 7 + 1) % 10 + (Y 7 + C 7) % 10 := by
        simpa only [hx7, hl73, Nat.reduceAdd, Nat.reduceDiv] using fng 7 hg7
      have fy9 : Y 9 = (Y 8 + 1) % 10 + (Y 8 + C 8) % 10 := by
        simpa only [hx8, hl83, Nat.reduceAdd, Nat.reduceDiv] using fng 8 hg8
      have htermY : Y 9 ≤ 9 :=
        hterminal 4 (by have hh := (hf 9).1; change 4 < W 9; omega)
      exact False.elim
        (P196.Actual196NongrowthAdjacency.OuterElevenNineFifthColumnArithmetic.nine_seven_fifth_equations_impossible
          (Y 3) (Y 4) (Y 5) (Y 6) (Y 7) (Y 8) (Y 9)
          (B 3) (B 6) (C 4) (C 5) (C 6) (C 7) (C 8)
          (hb 3) (hb 6) (hc 4) (hc 5) (hc 6) (hc 7) (hc 8)
          fy4 fc4 fy5 fc5 fy6 (fcut 6) fy7 fc7 fy8 fy9 htermY)
    · exact Or.inr (Or.inr hnine)

#print axioms P196.Actual196NongrowthAdjacency.OuterElevenNineFourthPairRefinedPhysical.nine_step_fourth_pair_eleven_support

end P196.Actual196NongrowthAdjacency.OuterElevenNineFourthPairRefinedPhysical
