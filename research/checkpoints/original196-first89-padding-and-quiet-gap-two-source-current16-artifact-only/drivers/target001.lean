import P196.OriginalCountObserver.FirstHit89ZeroPaddingBoundary

namespace P196.OriginalCountObserver.FirstHit89ZeroPaddingBoundaryAudit

open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalArithmeticGuard (V)
open P196.OriginalCountObserver.ThirdModElevenAliasExclusion
open P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine
open P196.OriginalCountObserver.HistoryTenBadSafeAncestry (SafePredecessors)

open P196.OriginalCountObserver.FirstHit89ZeroPaddingBoundary

set_option autoImplicit false
set_option Elab.async false

theorem first_padded_shape_bad :
    ModElevenReady (paddedWord 1) ∧
    (paddedWord 1).pairs.length = 7 ∧
    width (paddedWord 1) = 15 ∧
    BadWord (width (paddedWord 1)) (columns (paddedWord 1)) :=
  P196.OriginalCountObserver.FirstHit89ZeroPaddingBoundary.first_padded_shape_bad

theorem first_padded_history_five : ModElevenHistory 5 (paddedWord 1) :=
  P196.OriginalCountObserver.FirstHit89ZeroPaddingBoundary.first_padded_history_five

theorem first_padded_safe_five : SafePredecessors 5 (paddedWord 1) :=
  P196.OriginalCountObserver.FirstHit89ZeroPaddingBoundary.first_padded_safe_five

theorem first_padded_no_six : ¬ ModElevenHistory 6 (paddedWord 1) :=
  P196.OriginalCountObserver.FirstHit89ZeroPaddingBoundary.first_padded_no_six

theorem first_padded_no_ten : ¬ ModElevenHistory 10 (paddedWord 1) :=
  P196.OriginalCountObserver.FirstHit89ZeroPaddingBoundary.first_padded_no_ten

#print axioms P196.OriginalCountObserver.FirstHit89ZeroPaddingBoundaryAudit.first_padded_shape_bad
#print axioms P196.OriginalCountObserver.FirstHit89ZeroPaddingBoundaryAudit.first_padded_history_five
#print axioms P196.OriginalCountObserver.FirstHit89ZeroPaddingBoundaryAudit.first_padded_safe_five
#print axioms P196.OriginalCountObserver.FirstHit89ZeroPaddingBoundaryAudit.first_padded_no_six
#print axioms P196.OriginalCountObserver.FirstHit89ZeroPaddingBoundaryAudit.first_padded_no_ten

end P196.OriginalCountObserver.FirstHit89ZeroPaddingBoundaryAudit
