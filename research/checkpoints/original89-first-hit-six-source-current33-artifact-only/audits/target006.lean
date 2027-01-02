import P196.OriginalCountObserver.FirstHit89FibreSeparation

namespace P196.OriginalCountObserver.FirstHit89FibreSeparationAudit

open Agent107.FoldedTransducer Agent107.FoldedDFA
open P196.OriginalForwardImage
open P196.OriginalCountObserver.CorrelatedPredecessors
open P196.OriginalCountObserver.CorrelatedPredecessorEquality
open P196.OriginalCountObserver.WeightedPrefixComputation
open P196.OriginalCountObserver.RawPrefixProjection
open P196.OriginalCountObserver.FixedDepthTwoImageProjection
open P196.OriginalCountObserver.FirstHit89
open P196.OriginalCountObserver.FirstHit89FibreCertificate (weakWords full_signature_implies_four)


theorem four_word_filter (w : Word) (hw : w ∈ weakWords)
    (he : fullRawSignature w = fullRawSignature hitTarget) : w = hitTarget := by
  exact P196.OriginalCountObserver.FirstHit89FibreSeparation.four_word_filter w hw he

theorem hit_target_full_fibre_singleton (w : Word)
    (hw : Agent104.DFASafety.FinitePrefixCertificate.Ready w)
    (he : fullRawSignature w = fullRawSignature hitTarget) : w = hitTarget := by
  exact P196.OriginalCountObserver.FirstHit89FibreSeparation.hit_target_full_fibre_singleton w hw he

#print axioms four_word_filter
#print axioms hit_target_full_fibre_singleton

end P196.OriginalCountObserver.FirstHit89FibreSeparationAudit

namespace P196.OriginalCountObserver.FirstHit89SingletonObstructionAudit

open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine
open P196.OriginalCountObserver.HistoryTenBadSafeAncestry (SafePredecessors)
open P196.OriginalCountObserver.FixedDepthTwoImageProjection
open P196.OriginalCountObserver.FirstHit89
open P196.OriginalCountObserver.FirstHit89FibreSeparation


theorem first_hit_counterexample :
    Lychrel196.Palindrome (Lychrel196.orbit 89 24) ∧
    (∀ k : Nat, k < 24 → ¬ Lychrel196.Palindrome (Lychrel196.orbit 89 k)) ∧
    ModElevenHistory 10 hitTarget ∧ SafePredecessors 5 hitTarget ∧
    BadWord (width hitTarget) (columns hitTarget) ∧
    hitTarget.pairs.length = 6 ∧ hitTarget.center = some 0 ∧
    ∀ v : Word, Ready v →
      fullRawSignature v = fullRawSignature hitTarget → v = hitTarget := by
  exact P196.OriginalCountObserver.FirstHit89SingletonObstruction.first_hit_counterexample

theorem canonical_first_hit_counterexample
    (d q : Nat → Nat) (L : Nat)
    (hCan : Canonical 89 d L)
    (hRep : ∀ i, i < L → columnSum d L i = q i) :
    let w := foldPrefix (iterPairs q L 23).1 (iterPairs q L 23).2
    ModElevenHistory 10 w ∧ SafePredecessors 5 w ∧
      BadWord (width w) (columns w) ∧
      ∀ v : Word, Ready v → fullRawSignature v = fullRawSignature w → v = w := by
  exact P196.OriginalCountObserver.FirstHit89SingletonObstruction.canonical_first_hit_counterexample d q L hCan hRep

theorem not_safe_history_singleton_safety :
    ¬ (∀ w : Word, ModElevenHistory 10 w → SafePredecessors 5 w →
      (∀ v : Word, ModElevenHistory 10 v →
        fullRawSignature v = fullRawSignature w → v = w) →
      ¬ BadWord (width w) (columns w)) := by
  exact P196.OriginalCountObserver.FirstHit89SingletonObstruction.not_safe_history_singleton_safety

#print axioms first_hit_counterexample
#print axioms canonical_first_hit_counterexample
#print axioms not_safe_history_singleton_safety

end P196.OriginalCountObserver.FirstHit89SingletonObstructionAudit
