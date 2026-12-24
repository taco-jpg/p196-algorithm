import P196.Direct196Nongrowth.OuterOneSupport

/-! Four-step ancestry obstruction for paired prefix (10,6,9,0).
All inverses retain the actual source, both carry directions, and finite
widths. This source is pending strict Lean verification. -/
namespace P196.Direct196Nongrowth.Prefix10690Ancestry
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open P196.Direct196Nongrowth.OuterOneSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def PrefixFour (q : Nat → Nat) (L a b c d : Nat) : Prop :=
  4 ≤ L ∧ q 0 = a ∧ q 1 = b ∧ q 2 = c ∧ q 3 = d

private theorem four_prefix_width (q : Nat → Nat) (L a b c d : Nat)
    (ha : Admissible L q) (hp : PrefixFour q L a b c d)
    (hda : d ≠ a) (hdb : d ≠ b) (hdc : d ≠ c) : 7 ≤ L := by
  obtain ⟨hL,h0,h1,h2,h3⟩ := hp
  by_cases hw : 7 ≤ L
  · exact hw
  · have hc : L = 4 ∨ L = 5 ∨ L = 6 := by omega
    rcases hc with hfour | hfive | hsix
    · have hs := ha.2.2.2.1 0 (by omega)
      have he : q 0 = q 3 := by simpa only [hfour] using hs
      omega
    · have hs := ha.2.2.2.1 1 (by omega)
      have he : q 1 = q 3 := by simpa only [hfive] using hs
      omega
    · have hs := ha.2.2.2.1 2 (by omega)
      have he : q 2 = q 3 := by simpa only [hsix] using hs
      omega

theorem prefix_10690_inverse (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hp : PrefixFour (nextColumns q L) (nextWidth q L) 10 6 9 0) :
    carry q L = 0 ∧ PrefixFour q L 5 3 4 10 := by
  have hwide := four_prefix_width (nextColumns q L) (nextWidth q L)
    _ _ _ _ (NormalizationBridge.admissible_next q L ha) hp
    (by decide) (by decide) (by decide)
  have hwidth : nextWidth q L ≤ L+1 := by
    unfold nextWidth
    split <;> omega
  have hL : 6 ≤ L := by omega
  obtain ⟨_hN, h0, h1, h2, h3⟩ := hp
  have hb := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  have hq0b := ha.2.2.1 0 ha.1
  have hq1b := ha.2.2.1 1 (by omega)
  have hq2b := ha.2.2.1 2 (by omega)
  have hq3b := ha.2.2.1 3 (by omega)
  have hb1 := carry_bounded q L ha.2.2.1 (L-1) (by omega)
  have hb2 := carry_bounded q L ha.2.2.1 (L-2) (by omega)
  have hb3 := carry_bounded q L ha.2.2.1 (L-3) (by omega)
  have hb4 := carry_bounded q L ha.2.2.1 (L-4) (by omega)
  have hl1b := carry_bounded q L ha.2.2.1 1 (by omega)
  have hl2b := carry_bounded q L ha.2.2.1 2 (by omega)
  have hl3b := carry_bounded q L ha.2.2.1 3 (by omega)
  have hl4b := carry_bounded q L ha.2.2.1 4 (by omega)
  have hl1 : carry q 1 = q 0 / 10 := rfl
  have hl2 : carry q 2 = (q 1 + carry q 1) / 10 := rfl
  have hl3 : carry q 3 = (q 2 + carry q 2) / 10 := rfl
  have hl4 : carry q 4 = (q 3 + carry q 3) / 10 := rfl
  have ht0 := (folded_carry_transition q L 0 ha.1 ha.2.2.2.1).2
  have ht1 := (folded_carry_transition q L 1 (by omega) ha.2.2.2.1).2
  have ht2 := (folded_carry_transition q L 2 (by omega) ha.2.2.2.1).2
  have ht3 := (folded_carry_transition q L 3 (by omega) ha.2.2.2.1).2
  simp only [Nat.sub_zero] at ht0
  rw [show L-1-1 = L-2 by omega] at ht1
  rw [show L-1-2 = L-3 by omega] at ht2
  rw [show L-1-3 = L-4 by omega] at ht3
  by_cases hz : carry q L = 0
  · have he0 := next_column_no_overflow q L 0 ha.1 ha.2.2.2.1 hz
    have he1 := next_column_no_overflow q L 1 (by omega) ha.2.2.2.1 hz
    have he2 := next_column_no_overflow q L 2 (by omega) ha.2.2.2.1 hz
    have he3 := next_column_no_overflow q L 3 (by omega) ha.2.2.2.1 hz
    simp only [Nat.sub_zero, Nat.zero_add] at he0
    rw [show carry q 0 = 0 by rfl, hz, h0] at he0
    rw [show L-1-1 = L-2 by omega, h1] at he1
    rw [show L-1-2 = L-3 by omega, h2] at he2
    rw [show L-1-3 = L-4 by omega, h3] at he3
    have hq0 : q 0 = 5 ∧ carry q 1 = 0 ∧ carry q (L-1) = 0 := by omega
    have hq1 : q 1 = 3 ∧ carry q 2 = 0 ∧ carry q (L-2) = 0 := by omega
    have hq2 : q 2 = 4 ∧ carry q 3 = 0 ∧ carry q (L-3) = 1 := by omega
    have hq3 : q 3 = 10 := by omega
    exact ⟨hz, by omega, hq0.1, hq1.1, hq2.1, hq3⟩
  · have hg : carry q L = 1 := by omega
    have he0 := next_column_overflow_outer q L ha.1 hg
    have he1 := next_column_overflow_interior q L 1 (by decide) (by omega) ha.2.2.2.1 hg
    have he2 := next_column_overflow_interior q L 2 (by decide) (by omega) ha.2.2.2.1 hg
    have he3 := next_column_overflow_interior q L 3 (by decide) (by omega) ha.2.2.2.1 hg
    rw [h0] at he0
    rw [show L-1+1 = L by omega, hg, h1] at he1
    rw [show L-2+1 = L-1 by omega, h2] at he2
    rw [show L-3+1 = L-2 by omega, h3] at he3
    have hq0 : q 0 = 9 := by omega
    have hq1 : q 1 = 16 ∧ carry q 2 = 1 ∧ carry q (L-1) = 1 := by omega
    have hq2 : (q 2 = 2 ∧ carry q 3 = 0 ∧ carry q (L-2) = 0) ∨
        (q 2 = 11 ∧ carry q 3 = 1 ∧ carry q (L-2) = 1) := by omega
    rcases hq2 with hsmall | hlarge <;> omega

theorem prefix_53410_inverse (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hp : PrefixFour (nextColumns q L) (nextWidth q L) 5 3 4 10) :
    carry q L = 0 ∧ PrefixFour q L 2 11 11 14 := by
  have hwide := four_prefix_width (nextColumns q L) (nextWidth q L)
    _ _ _ _ (NormalizationBridge.admissible_next q L ha) hp
    (by decide) (by decide) (by decide)
  have hwidth : nextWidth q L ≤ L+1 := by
    unfold nextWidth
    split <;> omega
  have hL : 6 ≤ L := by omega
  obtain ⟨_hN, h0, h1, h2, h3⟩ := hp
  have hb := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  have hq0b := ha.2.2.1 0 ha.1
  have hq1b := ha.2.2.1 1 (by omega)
  have hq2b := ha.2.2.1 2 (by omega)
  have hq3b := ha.2.2.1 3 (by omega)
  have hb1 := carry_bounded q L ha.2.2.1 (L-1) (by omega)
  have hb2 := carry_bounded q L ha.2.2.1 (L-2) (by omega)
  have hb3 := carry_bounded q L ha.2.2.1 (L-3) (by omega)
  have hb4 := carry_bounded q L ha.2.2.1 (L-4) (by omega)
  have hl1b := carry_bounded q L ha.2.2.1 1 (by omega)
  have hl2b := carry_bounded q L ha.2.2.1 2 (by omega)
  have hl3b := carry_bounded q L ha.2.2.1 3 (by omega)
  have hl4b := carry_bounded q L ha.2.2.1 4 (by omega)
  have hl1 : carry q 1 = q 0 / 10 := rfl
  have hl2 : carry q 2 = (q 1 + carry q 1) / 10 := rfl
  have hl3 : carry q 3 = (q 2 + carry q 2) / 10 := rfl
  have hl4 : carry q 4 = (q 3 + carry q 3) / 10 := rfl
  have ht0 := (folded_carry_transition q L 0 ha.1 ha.2.2.2.1).2
  have ht1 := (folded_carry_transition q L 1 (by omega) ha.2.2.2.1).2
  have ht2 := (folded_carry_transition q L 2 (by omega) ha.2.2.2.1).2
  have ht3 := (folded_carry_transition q L 3 (by omega) ha.2.2.2.1).2
  simp only [Nat.sub_zero] at ht0
  rw [show L-1-1 = L-2 by omega] at ht1
  rw [show L-1-2 = L-3 by omega] at ht2
  rw [show L-1-3 = L-4 by omega] at ht3
  by_cases hz : carry q L = 0
  · have he0 := next_column_no_overflow q L 0 ha.1 ha.2.2.2.1 hz
    have he1 := next_column_no_overflow q L 1 (by omega) ha.2.2.2.1 hz
    have he2 := next_column_no_overflow q L 2 (by omega) ha.2.2.2.1 hz
    have he3 := next_column_no_overflow q L 3 (by omega) ha.2.2.2.1 hz
    simp only [Nat.sub_zero, Nat.zero_add] at he0
    rw [show carry q 0 = 0 by rfl, hz, h0] at he0
    rw [show L-1-1 = L-2 by omega, h1] at he1
    rw [show L-1-2 = L-3 by omega, h2] at he2
    rw [show L-1-3 = L-4 by omega, h3] at he3
    have hq0 : q 0 = 2 ∧ carry q 1 = 0 ∧ carry q (L-1) = 1 := by omega
    have hq1 : q 1 = 11 ∧ carry q 2 = 1 ∧ carry q (L-2) = 1 := by omega
    have hq2 : q 2 = 11 ∧ carry q 3 = 1 ∧ carry q (L-3) = 1 := by omega
    have hq3 : q 3 = 14 := by omega
    exact ⟨hz, by omega, hq0.1, hq1.1, hq2.1, hq3⟩
  · have hg : carry q L = 1 := by omega
    have he0 := next_column_overflow_outer q L ha.1 hg
    have he1 := next_column_overflow_interior q L 1 (by decide) (by omega) ha.2.2.2.1 hg
    have he2 := next_column_overflow_interior q L 2 (by decide) (by omega) ha.2.2.2.1 hg
    have he3 := next_column_overflow_interior q L 3 (by decide) (by omega) ha.2.2.2.1 hg
    rw [h0] at he0
    rw [show L-1+1 = L by omega, hg, h1] at he1
    rw [show L-2+1 = L-1 by omega, h2] at he2
    rw [show L-3+1 = L-2 by omega, h3] at he3
    have hq0 : q 0 = 14 := by omega
    omega

theorem prefix_2111114_inverse (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hp : PrefixFour (nextColumns q L) (nextWidth q L) 2 11 11 14) :
    carry q L = 0 ∧ PrefixFour q L 1 5 15 16 := by
  have hwide := four_prefix_width (nextColumns q L) (nextWidth q L)
    _ _ _ _ (NormalizationBridge.admissible_next q L ha) hp
    (by decide) (by decide) (by decide)
  have hwidth : nextWidth q L ≤ L+1 := by
    unfold nextWidth
    split <;> omega
  have hL : 6 ≤ L := by omega
  obtain ⟨_hN, h0, h1, h2, h3⟩ := hp
  have hb := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  have hq0b := ha.2.2.1 0 ha.1
  have hq1b := ha.2.2.1 1 (by omega)
  have hq2b := ha.2.2.1 2 (by omega)
  have hq3b := ha.2.2.1 3 (by omega)
  have hb1 := carry_bounded q L ha.2.2.1 (L-1) (by omega)
  have hb2 := carry_bounded q L ha.2.2.1 (L-2) (by omega)
  have hb3 := carry_bounded q L ha.2.2.1 (L-3) (by omega)
  have hb4 := carry_bounded q L ha.2.2.1 (L-4) (by omega)
  have hl1b := carry_bounded q L ha.2.2.1 1 (by omega)
  have hl2b := carry_bounded q L ha.2.2.1 2 (by omega)
  have hl3b := carry_bounded q L ha.2.2.1 3 (by omega)
  have hl4b := carry_bounded q L ha.2.2.1 4 (by omega)
  have hl1 : carry q 1 = q 0 / 10 := rfl
  have hl2 : carry q 2 = (q 1 + carry q 1) / 10 := rfl
  have hl3 : carry q 3 = (q 2 + carry q 2) / 10 := rfl
  have hl4 : carry q 4 = (q 3 + carry q 3) / 10 := rfl
  have ht0 := (folded_carry_transition q L 0 ha.1 ha.2.2.2.1).2
  have ht1 := (folded_carry_transition q L 1 (by omega) ha.2.2.2.1).2
  have ht2 := (folded_carry_transition q L 2 (by omega) ha.2.2.2.1).2
  have ht3 := (folded_carry_transition q L 3 (by omega) ha.2.2.2.1).2
  simp only [Nat.sub_zero] at ht0
  rw [show L-1-1 = L-2 by omega] at ht1
  rw [show L-1-2 = L-3 by omega] at ht2
  rw [show L-1-3 = L-4 by omega] at ht3
  by_cases hz : carry q L = 0
  · have he0 := next_column_no_overflow q L 0 ha.1 ha.2.2.2.1 hz
    have he1 := next_column_no_overflow q L 1 (by omega) ha.2.2.2.1 hz
    have he2 := next_column_no_overflow q L 2 (by omega) ha.2.2.2.1 hz
    have he3 := next_column_no_overflow q L 3 (by omega) ha.2.2.2.1 hz
    simp only [Nat.sub_zero, Nat.zero_add] at he0
    rw [show carry q 0 = 0 by rfl, hz, h0] at he0
    rw [show L-1-1 = L-2 by omega, h1] at he1
    rw [show L-1-2 = L-3 by omega, h2] at he2
    rw [show L-1-3 = L-4 by omega, h3] at he3
    have hq0 : q 0 = 1 ∧ carry q 1 = 0 ∧ carry q (L-1) = 0 := by omega
    have hq1 : q 1 = 5 ∧ carry q 2 = 0 ∧ carry q (L-2) = 1 := by omega
    have hq2 : q 2 = 15 ∧ carry q 3 = 1 ∧ carry q (L-3) = 1 := by omega
    have hq3 : q 3 = 16 := by omega
    exact ⟨hz, by omega, hq0.1, hq1.1, hq2.1, hq3⟩
  · have hg : carry q L = 1 := by omega
    have he0 := next_column_overflow_outer q L ha.1 hg
    have he1 := next_column_overflow_interior q L 1 (by decide) (by omega) ha.2.2.2.1 hg
    have he2 := next_column_overflow_interior q L 2 (by decide) (by omega) ha.2.2.2.1 hg
    have he3 := next_column_overflow_interior q L 3 (by decide) (by omega) ha.2.2.2.1 hg
    rw [h0] at he0
    rw [show L-1+1 = L by omega, hg, h1] at he1
    rw [show L-2+1 = L-1 by omega, h2] at he2
    rw [show L-3+1 = L-2 by omega, h3] at he3
    have hq0 : q 0 = 11 := by omega
    have hq1 : q 1 = 18 ∧ carry q 2 = 1 ∧ carry q (L-1) = 1 := by omega
    have hq2 : (q 2 = 2 ∧ carry q 3 = 0 ∧ carry q (L-2) = 0) ∨
        (q 2 = 11 ∧ carry q 3 = 1 ∧ carry q (L-2) = 1) := by omega
    rcases hq2 with hsmall | hlarge <;> omega

private theorem canonical_pullback
    (a b c d a' b' c' d' : Nat)
    (hraw : ∀ (q : Nat → Nat) (W : Nat), Admissible W q →
      PrefixFour (nextColumns q W) (nextWidth q W) a b c d →
      carry q W = 0 ∧ PrefixFour q W a' b' c' d')
    (n : Nat) (e f : Nat → Nat) (W N : Nat)
    (hs : Canonical n e W) (ht : Canonical (step n) f N)
    (hp : PrefixFour (columnSum f N) N a b c d) :
    PrefixFour (columnSum e W) W a' b' c' d' := by
  let q := columnSum e W
  have ha : Admissible W q :=
    NormalizationBridge.canonical_admissible n e W hs
  obtain ⟨g,hg,hrep⟩ := representation_next n e q W hs (fun _ _ => rfl)
  obtain ⟨hw,hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step n) g f (nextWidth q W) N hg ht
  have hagree (i : Nat) (hi : i < N) :
      nextColumns q W i = columnSum f N i :=
    (hrep i (by omega)).symm.trans (hcols i (by omega))
  obtain ⟨hN,h0,h1,h2,h3⟩ := hp
  have hpr : PrefixFour (nextColumns q W) (nextWidth q W) a b c d := by
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · rw [hagree 0 (by omega)]
      exact h0
    · rw [hagree 1 (by omega)]
      exact h1
    · rw [hagree 2 (by omega)]
      exact h2
    · rw [hagree 3 (by omega)]
      exact h3
  exact (hraw q W ha hpr).2

theorem numeric_four_step_no_prefix
    (n : Nat) (hn : 0 < n) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n 4) d L) :
    ¬ PrefixFour (columnSum d L) L 10 6 9 0 := by
  intro hp
  obtain ⟨e0,W0,hcan0⟩ := canonical_exists n hn
  obtain ⟨e1,W1,hcan1⟩ := canonical_exists (orbit n 1) (orbit_positive n hn 1)
  obtain ⟨e2,W2,hcan2⟩ := canonical_exists (orbit n 2) (orbit_positive n hn 2)
  obtain ⟨e3,W3,hcan3⟩ := canonical_exists (orbit n 3) (orbit_positive n hn 3)
  have h3 := canonical_pullback 10 6 9 0 5 3 4 10 prefix_10690_inverse
    (orbit n 3) e3 d W3 L hcan3 hd hp
  have h2 := canonical_pullback 5 3 4 10 2 11 11 14 prefix_53410_inverse
    (orbit n 2) e2 e3 W2 W3 hcan2 hcan3 h3
  have h1 := canonical_pullback 2 11 11 14 1 5 15 16 prefix_2111114_inverse
    (orbit n 1) e1 e2 W1 W2 hcan1 hcan2 h2
  obtain ⟨hW,hzero,hfirst,hsecond,_hfourth⟩ := h1
  have hsupport := canonical_output_support n e0 e1 W0 W1
    hcan0 hcan1 (by omega) hzero
  rw [hfirst,hsecond] at hsupport
  unfold Support at hsupport
  omega

theorem numeric_after_four_no_prefix
    (n t : Nat) (hn : 0 < n) (ht : 4 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) :
    ¬ PrefixFour (columnSum d L) L 10 6 9 0 := by
  have hs : t-4+4 = t := by omega
  have he := LychrelCertificates.orbit_add n (t-4) 4
  rw [hs] at he
  have hcan : Canonical (orbit (orbit n (t-4)) 4) d L := by
    rw [← he]
    exact hd
  exact numeric_four_step_no_prefix (orbit n (t-4))
    (orbit_positive n hn _) d L hcan

theorem actual196_after_four_no_prefix
    (t : Nat) (ht : 4 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) :
    ¬ PrefixFour (columnSum d L) L 10 6 9 0 :=
  numeric_after_four_no_prefix 196 t (by decide) ht d L hd

#print axioms prefix_10690_inverse
#print axioms prefix_53410_inverse
#print axioms prefix_2111114_inverse
#print axioms numeric_four_step_no_prefix
#print axioms numeric_after_four_no_prefix
#print axioms actual196_after_four_no_prefix
end P196.Direct196Nongrowth.Prefix10690Ancestry
