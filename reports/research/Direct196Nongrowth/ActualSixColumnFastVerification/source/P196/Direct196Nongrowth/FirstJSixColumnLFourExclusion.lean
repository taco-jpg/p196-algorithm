import P196.Direct196Nongrowth.FirstJSixColumnLowTailCertificate

/-! Actual196 exclusion reusing the existing78-node rank certificate.
No new rank tree or predecessor calculation is introduced. -/
namespace Direct196Nongrowth.FirstJSixColumnLFourExclusion
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000

private theorem rank_L_four :
    lookup FirstJSixColumnLowTailCertificate.rankTree [7,13,12,11,14,4] = some 2 := by
  decide

theorem numeric196_after53_no_L_four
    (t : Nat) (ht : 53 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) :
    wordPrefix (columnSum d L) 6 ≠ [7,13,12,11,14,4] := by
  intro heq
  have hRank : lookup FirstJSixColumnLowTailCertificate.rankTree
      (wordPrefix (columnSum d L) 6) = some 2 := by
    rw [heq]
    exact rank_L_four
  have hTime := Actual196VariableWidthRank.numeric196_time_le_rank
    FirstJSixColumnLowTailCertificate.rankTree 6 (by omega) (by omega)
    FirstJSixColumnLowTailCertificate.checked_rows
    t (by omega) d L hd 2 hRank
  omega

end Direct196Nongrowth.FirstJSixColumnLFourExclusion
