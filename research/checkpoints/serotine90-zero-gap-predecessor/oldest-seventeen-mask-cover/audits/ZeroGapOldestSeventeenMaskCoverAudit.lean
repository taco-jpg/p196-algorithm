import P196.Actual196NongrowthAdjacency.ZeroGapOldestSeventeenMaskCover

namespace P196Research179.OldestSeventeenMaskCoverAudit

open P196.Actual196NongrowthAdjacency.ZeroGapOldestSeventeenMaskCover

set_option autoImplicit false
set_option Elab.async false

theorem full_type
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
    sa + 2*sb + 4*sc + 8*sd + 16*se + 32*sf = 56 :=
  retained_six_bits_seventeen_mask_cover sa sb sc sd se sf hsa hsb hsc hsd hse hsf hearly htail hdouble

#print axioms full_type

end P196Research179.OldestSeventeenMaskCoverAudit
