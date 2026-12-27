import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED.
This finite arithmetic implication aggregates the SAME six retained bits.
The supplied restrictions imply a necessary seventeen-mask cover.
No converse, actual occurrence, predecessor completion, or temporal closure
is asserted. The physical restrictions are separate supplier obligations.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapOldestSeventeenMaskCover

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem retained_six_bits_seventeen_mask_cover
    (sa sb sc sd se sf : Nat)
    (hsa : sa = 0)
    (hsb : sb ≤ 1) (hsc : sc ≤ 1) (hsd : sd ≤ 1)
    (hse : se ≤ 1) (hsf : sf ≤ 1)
    (hearly : sb = 1 → sc = 0 ∧ sd = 0)
    (htail : sb = 0 → sc = 0 → sd = 0 → se + sf ≤ 1)
    (hdouble : sc = 1 → sd = 1 → sb = 0 ∧ se = 0) :
    sa + 2*sb + 4*sc + 8*sd + 16*se + 32*sf = 0 ∨
    sa + 2*sb + 4*sc + 8*sd + 16*se + 32*sf = 2 ∨
    sa + 2*sb + 4*sc + 8*sd + 16*se + 32*sf = 4 ∨
    sa + 2*sb + 4*sc + 8*sd + 16*se + 32*sf = 8 ∨
    sa + 2*sb + 4*sc + 8*sd + 16*se + 32*sf = 12 ∨
    sa + 2*sb + 4*sc + 8*sd + 16*se + 32*sf = 16 ∨
    sa + 2*sb + 4*sc + 8*sd + 16*se + 32*sf = 18 ∨
    sa + 2*sb + 4*sc + 8*sd + 16*se + 32*sf = 20 ∨
    sa + 2*sb + 4*sc + 8*sd + 16*se + 32*sf = 24 ∨
    sa + 2*sb + 4*sc + 8*sd + 16*se + 32*sf = 32 ∨
    sa + 2*sb + 4*sc + 8*sd + 16*se + 32*sf = 34 ∨
    sa + 2*sb + 4*sc + 8*sd + 16*se + 32*sf = 36 ∨
    sa + 2*sb + 4*sc + 8*sd + 16*se + 32*sf = 40 ∨
    sa + 2*sb + 4*sc + 8*sd + 16*se + 32*sf = 44 ∨
    sa + 2*sb + 4*sc + 8*sd + 16*se + 32*sf = 50 ∨
    sa + 2*sb + 4*sc + 8*sd + 16*se + 32*sf = 52 ∨
    sa + 2*sb + 4*sc + 8*sd + 16*se + 32*sf = 56 := by
  have eCases : se = 0 ∨ se = 1 := by omega
  have fCases : sf = 0 ∨ sf = 1 := by omega
  by_cases hb : sb = 0
  · by_cases hc : sc = 0
    · by_cases hd : sd = 0
      · have hsum := htail hb hc hd
        clear hearly htail hdouble
        rcases eCases with he | he <;> rcases fCases with hf | hf <;> omega
      · have hd1 : sd = 1 := by omega
        clear hearly htail hdouble
        rcases eCases with he | he <;> rcases fCases with hf | hf <;> omega
    · have hc1 : sc = 1 := by omega
      by_cases hd : sd = 0
      · clear hearly htail hdouble
        rcases eCases with he | he <;> rcases fCases with hf | hf <;> omega
      · have hd1 : sd = 1 := by omega
        obtain ⟨hb0,he0⟩ := hdouble hc1 hd1
        clear hearly htail hdouble
        rcases fCases with hf | hf <;> omega
  · have hb1 : sb = 1 := by omega
    obtain ⟨hc0,hd0⟩ := hearly hb1
    clear hearly htail hdouble
    rcases eCases with he | he <;> rcases fCases with hf | hf <;> omega

#print axioms retained_six_bits_seventeen_mask_cover

end P196.Actual196NongrowthAdjacency.ZeroGapOldestSeventeenMaskCover
