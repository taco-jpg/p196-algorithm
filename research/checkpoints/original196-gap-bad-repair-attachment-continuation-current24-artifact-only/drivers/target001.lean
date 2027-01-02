import P196.OriginalCountObserver.FixedHistoryBackwardGap

open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine

example : ∀ n : Nat, ∃ w : Word, ModElevenHistory n w ∧
    ∀ p : Word, ModElevenHistory n p → stepWord p ≠ w :=
  @P196.OriginalCountObserver.FixedHistoryBackwardGap.fixed_depth_missing_parent

#print axioms P196.OriginalCountObserver.FixedHistoryBackwardGap.fixed_depth_missing_parent
