import P196.Actual196NongrowthAdjacency.OuterElevenNineFourthColumnPhysical
import P196.Actual196NongrowthAdjacency.OuterElevenNineFourthPairArithmetic

namespace P196.Actual196NongrowthAdjacency.OuterElevenNineFourthPairPhysical

open DecimalDigits FoldedDecimal
open OverflowCarryNormalization CarryHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-!
Preserve the coupling between the first and sixth fourth coefficients.
The old physical support theorem supplies its independent supports.
The stronger relation is derived from six actual local recurrences,
without re-encoding or re-enumerating the nine-edge scalar candidate.
Every intermediate row and boundary carry below is the literal iterPairs
row or its own width-minus-four carry.
All newly imported sources still require their separately recorded native
acceptance; this excluded research source makes no acceptance claim.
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

/-- Thirteen necessary fourth-coordinate pairs for the SAME actual history. -/
theorem nine_step_fourth_pair_support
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
      ((iterPairs s L 6).2 3 = 4 ∨ (iterPairs s L 6).2 3 = 5 ∨
        (iterPairs s L 6).2 3 = 6 ∨ (iterPairs s L 6).2 3 = 7 ∨
        (iterPairs s L 6).2 3 = 9)) := by
  have hunion :=
    P196.Actual196NongrowthAdjacency.OuterElevenNineFourthColumnPhysical.nine_step_fourth_column_support
      s L ha hL hclock hheads hthird hterminal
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
  have hL4 : 4 ≤ L := by
    have hne : L ≠ 3 := by
      intro he
      have hs := ha.2.2.2.1 0 ha.1
      have hs' : s 0 = s 2 := by simpa only [he] using hs
      omega
    omega
  let R : Nat → Nat → Nat := fun k => (iterPairs s L k).2
  let W : Nat → Nat := fun k => (iterPairs s L k).1
  let X : Nat → Nat := fun k => R k 3
  let B : Nat → Nat := fun k => carry (R k) (W k - 4)
  have hr (k : Nat) : Admissible (W k) (R k) :=
    iterPairs_admissible s L k ha
  have hw (k : Nat) : 4 ≤ W k := by
    have hp := DecimalWidthGrowth.width_lower_potential s L k ha
    rw [hs0] at hp
    change k + 4 * L ≤ 4 * W k + 1 at hp
    omega
  have hb (k : Nat) : B k ≤ 1 :=
    carry_bounded (R k) (W k) (hr k).2.2.1 (W k - 4) (by omega)
  have hx (k : Nat) : X k ≤ 18 := (hr k).2.2.1 3 (by have h := hw k; omega)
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
  have hl12 : carry (R 1) 2 = 0 := by
    simp [carry, hp10, hp11]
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
  have hl32 : carry (R 3) 2 = 0 := by
    simp [carry, hp30, hp31]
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
  have hc0 : X 0 + B 0 < 10 := by
    have hh := hn0.1
    rw [hp12] at hh
    have hxx := hx 0
    have hbb := hb 0
    omega
  have he0 : X 1 = 2 * X 0 + B 0 := by
    have hh := hn0.2
    omega
  have he1 : X 2 = (X 1 + 1) % 10 + 8 + (X 1 + B 1) / 10 := by
    have hh : X 2 = (X 1 + 1) % 10 +
        (18 + (X 1 + B 1) / 10) % 10 :=
      g_formula (R 1) (W 1) 18 1 (hr 1) (hw 1) hp12 hl13 hg1
    have hxx := hx 1
    have hbb := hb 1
    omega
  have hn2 : R 3 2 = 8 + (17 + (X 2 + B 2) / 10) % 10 ∧
      X 3 = (X 2 + 1) % 10 + (X 2 + B 2) % 10 := by
    simpa only using
      ng_formulas (R 2) (W 2) 17 1 1 (hr 2) (hw 2) hp22 hl22 hl23 hg2
  have hc2 : 10 ≤ X 2 + B 2 := by
    have hh := hn2.1
    rw [hp32] at hh
    have hxx := hx 2
    have hbb := hb 2
    omega
  have he3 : X 4 = (X 3 + 1) % 10 + 6 + (X 3 + B 3) / 10 := by
    have hh : X 4 = (X 3 + 1) % 10 +
        (16 + (X 3 + B 3) / 10) % 10 :=
      g_formula (R 3) (W 3) 16 1 (hr 3) (hw 3) hp32 hl33 hg3
    have hxx := hx 3
    have hbb := hb 3
    omega
  have hn4 : R 5 2 = 4 + (14 + (X 4 + B 4) / 10) % 10 ∧
      X 5 = (X 4 + 1) % 10 + (X 4 + B 4) % 10 := by
    simpa only [Nat.add_zero] using
      ng_formulas (R 4) (W 4) 14 0 1 (hr 4) (hw 4) hp42 hl42 hl43 hg4
  have hc4 : 10 ≤ X 4 + B 4 := by
    have hh := hn4.1
    rw [hp52] at hh
    have hxx := hx 4
    have hbb := hb 4
    omega
  have hn5 : R 6 2 = 9 + (9 + (X 5 + B 5) / 10) % 10 ∧
      X 6 = X 5 % 10 + (X 5 + B 5) % 10 := by
    simpa only [Nat.add_zero] using
      ng_formulas (R 5) (W 5) 9 0 0 (hr 5) (hw 5) hp52 hl52 hl53 hg5
  have hc5 : 10 ≤ X 5 + B 5 := by
    have hh := hn5.1
    rw [hp62] at hh
    have hxx := hx 5
    have hbb := hb 5
    omega
  exact P196.Actual196NongrowthAdjacency.OuterElevenNineFourthPairArithmetic.fourth_coordinate_pair_of_six_recurrences
    (X 0) (X 1) (X 2) (X 3) (X 4) (X 5) (X 6)
    (B 0) (B 1) (B 2) (B 3) (B 4) (B 5)
    (hb 0) (hb 1) (hb 2) (hb 3) (hb 4) (hb 5)
    (hx 0) (hx 1) (hx 2) (hx 3) (hx 4) (hx 5) (hx 6)
    hc0 he0 he1 hc2 hn2.2 he3 hc4 hn4.2 hc5 hn5.2 hunion.1 hunion.2

#print axioms P196.Actual196NongrowthAdjacency.OuterElevenNineFourthPairPhysical.nine_step_fourth_pair_support

end P196.Actual196NongrowthAdjacency.OuterElevenNineFourthPairPhysical
