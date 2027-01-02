import P196.OriginalCountObserver.HistoryTenBadSafeAncestry

namespace P196.OriginalCountObserver.HistoryTenBadSafeAncestryAudit

open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalArithmeticGuard (V)
open P196.OriginalCountObserver.ThirdModElevenAliasExclusion
open P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine
open P196.OriginalCountObserver.HistoryTenBadSafeAncestry

set_option autoImplicit false

theorem target_ready : Ready target := by
  exact P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_ready

theorem target_bad : BadWord (width target) (columns target) := by
  exact P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_bad

theorem target_no_safe_five : ¬ SafePredecessors 5 target := by
  exact P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_no_safe_five

theorem target_safe_depth_bound (n : Nat)
    (h : SafePredecessors n target) : n ≤ 4 := by
  exact P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_safe_depth_bound n h

theorem target_no_safe_ten : ¬ SafePredecessors 10 target := by
  exact P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_no_safe_ten

theorem target_has_safe_four : SafePredecessors 4 target := by
  exact P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_has_safe_four

theorem target_safe_depth_exact :
    SafePredecessors 4 target ∧
      ∀ n : Nat, SafePredecessors n target → n ≤ 4 := by
  exact P196.OriginalCountObserver.HistoryTenBadSafeAncestry.target_safe_depth_exact

#print axioms target_ready
#print axioms target_bad
#print axioms target_no_safe_five
#print axioms target_safe_depth_bound
#print axioms target_no_safe_ten
#print axioms target_has_safe_four
#print axioms target_safe_depth_exact

end P196.OriginalCountObserver.HistoryTenBadSafeAncestryAudit
