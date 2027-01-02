import P196.OriginalCountObserver.HistoryTenBadSingletonFirstHit

namespace P196.OriginalCountObserver.HistoryTenBadSingletonFirstHitAudit

open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open Agent107.FoldedTransducer.FirstCountFourModEleven
open P196.OriginalArithmeticGuard
open P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine
open P196.OriginalCountObserver.HistoryTenBadSafeAncestry
open P196.OriginalCountObserver.HistoryTenBadSingleton
open P196.OriginalCountObserver.FixedDepthTwoImageProjection
open P196.OriginalCountObserver.HistoryTenBadSingletonFirstHit

set_option autoImplicit false

theorem literal196_target_last_five_not_all_safe
    (k : Nat) (hk : 10 ≤ k)
    (he : foldPrefix (iterPairs seed196Columns 3 k).1
      (iterPairs seed196Columns 3 k).2 = target) :
    ¬ (∀ j : Nat, k - 5 ≤ j → j < k →
      ¬ BadWord (iterPairs seed196Columns 3 j).1
        (iterPairs seed196Columns 3 j).2) := by
  exact P196.OriginalCountObserver.HistoryTenBadSingletonFirstHit.literal196_target_last_five_not_all_safe k hk he

theorem literal196_full_class_not_first_bad
    (k : Nat) (hk : 10 ≤ k)
    (he : fullRawSignature
      (foldPrefix (iterPairs seed196Columns 3 k).1
        (iterPairs seed196Columns 3 k).2) = fullRawSignature badTarget) :
    ¬ (BadWord (iterPairs seed196Columns 3 k).1
        (iterPairs seed196Columns 3 k).2 ∧
      ∀ j : Nat, j < k →
        ¬ BadWord (iterPairs seed196Columns 3 j).1
          (iterPairs seed196Columns 3 j).2) := by
  exact P196.OriginalCountObserver.HistoryTenBadSingletonFirstHit.literal196_full_class_not_first_bad k hk he

#print axioms literal196_target_last_five_not_all_safe
#print axioms literal196_full_class_not_first_bad

end P196.OriginalCountObserver.HistoryTenBadSingletonFirstHitAudit
