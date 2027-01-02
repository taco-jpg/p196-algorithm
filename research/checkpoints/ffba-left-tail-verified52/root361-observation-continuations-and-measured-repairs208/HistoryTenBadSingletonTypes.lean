import P196.OriginalCountObserver.HistoryTenBadSingleton

namespace P196.OriginalCountObserver.HistoryTenBadSingletonAudit

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalCountObserver.CorrelatedPredecessors
open P196.OriginalCountObserver.RawPrefixProjection
open P196.OriginalCountObserver.FixedDepthTwoBase
open P196.OriginalCountObserver.FixedDepthTwoImageProjection
open P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine
open P196.OriginalArithmeticGuard (V)


open P196.OriginalCountObserver.HistoryTenBadSingleton

theorem bad_target_ready : Ready badTarget := by
  exact P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_ready

theorem bad_target_width : width badTarget = 17 := by
  exact P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_width

theorem bad_target_mod_nine : V badTarget % 9 = 1 := by
  exact P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_mod_nine

theorem bad_target_bad : BadWord (width badTarget) (columns badTarget) := by
  exact P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_bad

theorem bad_target_full_fibre_singleton (w : Word) (hw : Ready w)
    (he : fullRawSignature w = fullRawSignature badTarget) :
    w = badTarget := by
  exact P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_full_fibre_singleton w hw he

theorem bad_target_history : ModElevenHistory 10 badTarget := by
  exact P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_history

theorem bad_target_coordinates :
    badTarget.pairs.length = 8 ∧ badTarget.center = some 0 := by
  exact P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_coordinates

theorem bad_target_canonical_realization :
    ∃ (n : Nat) (d : Nat → Nat), Canonical n d 17 ∧
      ∀ i, i < 17 → columnSum d 17 i = columns badTarget i := by
  exact P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_canonical_realization

theorem h10_bad_singleton_width_seventeen :
    ∃ w : Word, ModElevenHistory 10 w ∧
      width w = 17 ∧ BadWord (width w) (columns w) ∧
      w.pairs.length = 8 ∧ w.center = some 0 ∧
      ∀ v : Word, Ready v →
        fullRawSignature v = fullRawSignature w → v = w := by
  exact P196.OriginalCountObserver.HistoryTenBadSingleton.h10_bad_singleton_width_seventeen

theorem not_h10_singleton_safety_at_width_seventeen :
    ¬ (∀ w : Word, ModElevenHistory 10 w → width w = 17 →
      (∀ v : Word, ModElevenHistory 10 v →
        fullRawSignature v = fullRawSignature w → v = w) →
      ¬ BadWord (width w) (columns w)) := by
  exact P196.OriginalCountObserver.HistoryTenBadSingleton.not_h10_singleton_safety_at_width_seventeen

theorem bad_target_base_fibre_singleton (w : Word) (hw : Ready w)
    (hn : w.pairs.length = 8)
    (hb : observation fullBase w = observation fullBase badTarget) :
    w = badTarget := by
  exact P196.OriginalCountObserver.HistoryTenBadSingleton.bad_target_base_fibre_singleton w hw hn hb

#print axioms bad_target_ready
#print axioms bad_target_width
#print axioms bad_target_mod_nine
#print axioms bad_target_bad
#print axioms bad_target_full_fibre_singleton
#print axioms bad_target_history
#print axioms bad_target_coordinates
#print axioms bad_target_canonical_realization
#print axioms h10_bad_singleton_width_seventeen
#print axioms not_h10_singleton_safety_at_width_seventeen
#print axioms bad_target_base_fibre_singleton

end P196.OriginalCountObserver.HistoryTenBadSingletonAudit
