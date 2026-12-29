import P196.Direct196Nongrowth.KFourOuterStepImage

/-!
Necessary true incoming ports for the surviving units4/leading1 arm.
The predecessor is arbitrary. Every small-width alias remains covered;
L>=3 is derived from the target's original sum-prefix.
SOURCE_ONLY_UNCOMPILED. This is not a whole K4 exclusion.
-/
namespace Direct196Nongrowth.KFourUnitFourIncomingCore
open Lychrel196 DecimalDigits FoldedDecimal
open SevenColumnKernel.PalindromeBridge
set_option autoImplicit false
set_option Elab.async false

private theorem scalar_first_ports
    (q c h a b : Nat) (hc : c ≤ 1) (hh : h ≤ 1)
    (hlo : 4 + 10 * c = q) (hhi : a + 10 = q + h)
    (hp : b + a = 4) : q = 14 ∧ c = 1 ∧ h = 0 ∧ b = 0 ∧ a = 4 := by
  have hc1 : c = 1 := by omega
  refine ⟨by omega, hc1, by omega, by omega, by omega⟩

private theorem scalar_zero_after_one
    (q c : Nat) (hc : c ≤ 1) (he : 10 * c = q + 1) :
    q = 9 ∧ c = 1 := by
  constructor <;> omega

private theorem scalar_high_nine
    (a c : Nat) (ha : a ≤ 9) (he : a = 9 + c) : c = 0 ∧ a = 9 := by
  constructor <;> omega

/-- Any canonical X->B edge with B's pair-sums5/4/9 and units4 has
the following exact width, growth, source-nine and reflected ports. -/
theorem unit_four_incoming_prefix
    (X B L W : Nat) (x b : Nat → Nat)
    (hX : Canonical X x L) (hB : Canonical B b W)
    (hStep : step X = B)
    (h0 : columnSum b W 0 = 5) (h1 : columnSum b W 1 = 4)
    (h2 : columnSum b W 2 = 9) (hUnit : b 0 = 4) :
    W = L + 1 ∧ 3 ≤ L ∧
    carry (columnSum x L) L = 1 ∧
    columnSum x L 0 = 14 ∧ columnSum x L 1 = 9 ∧ columnSum x L 2 = 9 ∧
    carry (columnSum x L) 1 = 1 ∧ carry (columnSum x L) 2 = 1 ∧
    carry (columnSum x L) 3 = 1 ∧
    carry (columnSum x L) (L - 1) = 0 ∧
    carry (columnSum x L) (L - 2) = 0 ∧
    carry (columnSum x L) (L - 3) = 0 ∧
    b (W - 1) = 1 ∧ b 1 = 0 ∧ b 2 = 0 ∧
    b (W - 2) = 4 ∧ b (W - 3) = 9 ∧ b (W - 4) = 9 := by
  have hWpos : 0 < W := hB.1
  have hW4 : 4 ≤ W := by
    by_cases h : 4 ≤ W
    · exact h
    · have hcases : W = 1 ∨ W = 2 ∨ W = 3 := by omega
      rcases hcases with rfl | rfl | rfl <;>
        simp only [columnSum, reflected, Nat.reduceSub] at h0 h1 h2 <;> omega
  have houter : b 0 + b (W - 1) = 5 := by
    simpa only [columnSum, reflected, Nat.sub_zero] using h0
  have hLead : b (W - 1) = 1 := by omega
  let q := columnSum x L
  have hGrow : carry q L = 1 := by
    rcases actual_overflow_cases x L hX.2.1 with hng | hg
    · rcases KFourOuterStepImage.nongrowing_outer_digits
        X B L W x b hX hB hStep hng with he | he <;> omega
    · exact hg
  have hNext : Canonical B (extended q L) (L + 1) := by
    rw [← hStep]
    exact canonical_next_overflow X x L hX hGrow
  obtain ⟨hWidth, hDigits⟩ := canonical_unique hNext hB
  have hL3 : 3 ≤ L := by omega
  have hqBound : ∀ i, i < L → q i ≤ 18 := columnSum_bounded x L hX.2.1
  have hcBound : ∀ i, i ≤ L → carry q i ≤ 1 := carry_bounded q L hqBound
  have hOut (i : Nat) (hi : i < L) : output q i = b i := by
    have he := hDigits i (by omega)
    simpa only [extended, if_pos hi] using he
  have hSym0 : q (L - 1) = q 0 := by
    simpa only [Nat.sub_zero] using (columnSum_symmetric x L 0 (by omega)).symm
  have hSym1 : q (L - 2) = q 1 := by
    have hi : L - 1 - 1 = L - 2 := by omega
    simpa only [hi] using (columnSum_symmetric x L 1 (by omega)).symm
  have hSym2 : q (L - 3) = q 2 := by
    have hi : L - 1 - 2 = L - 3 := by omega
    simpa only [hi] using (columnSum_symmetric x L 2 (by omega)).symm
  have hZero : carry q 0 = 0 := rfl
  have e0 := column_equation q 0
  simp only [Nat.reduceAdd, hZero, Nat.add_zero] at e0
  rw [hOut 0 (by omega), hUnit] at e0
  have eh0 := column_equation q (L - 1)
  rw [show L - 1 + 1 = L by omega, hGrow, hSym0] at eh0
  simp only [Nat.mul_one] at eh0
  have hp1 : b 1 + output q (L - 1) = 4 := by
    have he := h1
    simp only [columnSum, reflected] at he
    rw [show W - 1 - 1 = L - 1 by omega, ← hOut (L - 1) (by omega)] at he
    exact he
  obtain ⟨hq0, hc1, hh0, hb1, ho0⟩ := scalar_first_ports
    (q 0) (carry q 1) (carry q (L - 1)) (output q (L - 1)) (b 1)
    (hcBound 1 (by omega)) (hcBound (L - 1) (by omega)) e0 eh0 hp1
  have e1 := column_equation q 1
  simp only [Nat.reduceAdd] at e1
  rw [hOut 1 (by omega), hb1, hc1] at e1
  simp only [Nat.zero_add] at e1
  obtain ⟨hq1, hc2⟩ := scalar_zero_after_one (q 1) (carry q 2)
    (hcBound 2 (by omega)) e1
  have eh1 := column_equation q (L - 2)
  rw [show L - 2 + 1 = L - 1 by omega, hh0, hSym1, hq1] at eh1
  simp only [Nat.mul_zero, Nat.add_zero] at eh1
  obtain ⟨hh1, ho1⟩ := scalar_high_nine (output q (L - 2)) (carry q (L - 2))
    (output_bounded q (L - 2)) eh1
  have hp2 : b 2 + output q (L - 2) = 9 := by
    have he := h2
    simp only [columnSum, reflected] at he
    rw [show W - 1 - 2 = L - 2 by omega, ← hOut (L - 2) (by omega)] at he
    exact he
  have hb2 : b 2 = 0 := by rw [ho1] at hp2; omega
  have e2 := column_equation q 2
  simp only [Nat.reduceAdd] at e2
  rw [hOut 2 (by omega), hb2, hc2] at e2
  simp only [Nat.zero_add] at e2
  obtain ⟨hq2, hc3⟩ := scalar_zero_after_one (q 2) (carry q 3)
    (hcBound 3 (by omega)) e2
  have eh2 := column_equation q (L - 3)
  rw [show L - 3 + 1 = L - 2 by omega, hh1, hSym2, hq2] at eh2
  simp only [Nat.mul_zero, Nat.add_zero] at eh2
  obtain ⟨hh2, ho2⟩ := scalar_high_nine (output q (L - 3)) (carry q (L - 3))
    (output_bounded q (L - 3)) eh2
  have hbHigh1 : b (W - 2) = 4 := by
    have he := hOut (L - 1) (by omega)
    rw [ho0] at he
    simpa only [show W - 2 = L - 1 by omega] using he.symm
  have hbHigh2 : b (W - 3) = 9 := by
    have he := hOut (L - 2) (by omega)
    rw [ho1] at he
    simpa only [show W - 3 = L - 2 by omega] using he.symm
  have hbHigh3 : b (W - 4) = 9 := by
    have he := hOut (L - 3) (by omega)
    rw [ho2] at he
    simpa only [show W - 4 = L - 3 by omega] using he.symm
  exact ⟨hWidth.symm, hL3, hGrow, hq0, hq1, hq2, hc1, hc2, hc3,
    hh0, hh1, hh2, hLead, hb1, hb2, hbHigh1, hbHigh2, hbHigh3⟩

#print axioms unit_four_incoming_prefix
end Direct196Nongrowth.KFourUnitFourIncomingCore
