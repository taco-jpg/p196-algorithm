import P196.OriginalCountObserver.QuietGapZeroTailGuardObstruction

namespace P196.OriginalCountObserver.QuietGapZeroTailGuardObstructionAudit

open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalCountObserver.CorrelatedPredecessors
open P196.OriginalCountObserver.CorrelatedPredecessorEquality
open P196.OriginalCountObserver.WeightedPrefixComputation
open P196.OriginalCountObserver.RawPrefixProjection
open P196.OriginalCountObserver.FixedDepthTwoImageProjection
open P196.OriginalCountObserver.StageThirtyThreeCompactMachine
  (physical residueObserver full_base_refines_residue)

open P196.OriginalCountObserver.QuietGapZeroTailGuardObstruction

set_option autoImplicit false
set_option Elab.async false

theorem checked_parents_same_complete_prefix :
    prefixObservation fullBase fullBase competingParent =
      prefixObservation fullBase fullBase (paddedParent 4) :=
  P196.OriginalCountObserver.QuietGapZeroTailGuardObstruction.parents_same_complete_prefix

theorem checked_parents_same_inner_observation :
    observation inner competingParent = observation inner (paddedParent 4) :=
  P196.OriginalCountObserver.QuietGapZeroTailGuardObstruction.parents_same_inner_observation

theorem checked_parents_ready_and_original_edges :
    Ready (paddedParent 4) ∧ Ready competingParent ∧
      stepWord (paddedParent 4) = targetWord ∧
      stepWord competingParent = competingWord :=
  P196.OriginalCountObserver.QuietGapZeroTailGuardObstruction.parents_ready_and_original_edges

theorem checked_parent_and_successor_counts :
    (paddedParent 4).pairs.length = 17 ∧ competingParent.pairs.length = 17 ∧
      targetWord.pairs.length = 17 ∧ competingWord.pairs.length = 17 :=
  P196.OriginalCountObserver.QuietGapZeroTailGuardObstruction.parent_and_successor_counts

theorem checked_successors_same_full_base :
    observation fullBase competingWord = observation fullBase targetWord :=
  P196.OriginalCountObserver.QuietGapZeroTailGuardObstruction.successors_same_full_base

theorem checked_successors_same_carry_and_image :
    CarryParityFactor.prefixState targetWord = 0 ∧
      CarryParityFactor.prefixState competingWord = 0 ∧
      observation imageObserver targetWord = ((26 : Fin 481), some 0) ∧
      observation imageObserver competingWord = ((26 : Fin 481), some 0) :=
  P196.OriginalCountObserver.QuietGapZeroTailGuardObstruction.successors_same_carry_and_image

theorem checked_distinct_original_successors :
    competingWord ≠ targetWord :=
  P196.OriginalCountObserver.QuietGapZeroTailGuardObstruction.distinct_original_successors

theorem checked_separating_original_parent :
    Ready separatingParent ∧ stepWord separatingParent = targetWord ∧
      separatingParent.pairs.length = 17 ∧
      observation residueObserver separatingParent = ((5 : Fin 11), none) :=
  P196.OriginalCountObserver.QuietGapZeroTailGuardObstruction.separating_original_parent

theorem checked_successors_raw_signatures_different :
    fullRawSignature competingWord ≠ fullRawSignature targetWord :=
  P196.OriginalCountObserver.QuietGapZeroTailGuardObstruction.successors_raw_signatures_different

theorem checked_no_uniform_single_parent_guard :
    ¬ (∀ (k : Nat) (q : Word), Ready q →
      q.pairs.length = (paddedParent k).pairs.length →
      observation inner q = observation inner (paddedParent k) →
      (stepWord q).pairs.length = (stepWord (paddedParent k)).pairs.length →
      observation fullBase (stepWord q) =
        observation fullBase (stepWord (paddedParent k)) →
      CarryParityFactor.prefixState (stepWord q) =
        CarryParityFactor.prefixState (stepWord (paddedParent k)) →
      q = paddedParent k) :=
  P196.OriginalCountObserver.QuietGapZeroTailGuardObstruction.no_uniform_single_parent_guard

#print axioms P196.OriginalCountObserver.QuietGapZeroTailGuardObstructionAudit.checked_parents_same_complete_prefix
#print axioms P196.OriginalCountObserver.QuietGapZeroTailGuardObstructionAudit.checked_parents_same_inner_observation
#print axioms P196.OriginalCountObserver.QuietGapZeroTailGuardObstructionAudit.checked_parents_ready_and_original_edges
#print axioms P196.OriginalCountObserver.QuietGapZeroTailGuardObstructionAudit.checked_parent_and_successor_counts
#print axioms P196.OriginalCountObserver.QuietGapZeroTailGuardObstructionAudit.checked_successors_same_full_base
#print axioms P196.OriginalCountObserver.QuietGapZeroTailGuardObstructionAudit.checked_successors_same_carry_and_image
#print axioms P196.OriginalCountObserver.QuietGapZeroTailGuardObstructionAudit.checked_distinct_original_successors
#print axioms P196.OriginalCountObserver.QuietGapZeroTailGuardObstructionAudit.checked_separating_original_parent
#print axioms P196.OriginalCountObserver.QuietGapZeroTailGuardObstructionAudit.checked_successors_raw_signatures_different
#print axioms P196.OriginalCountObserver.QuietGapZeroTailGuardObstructionAudit.checked_no_uniform_single_parent_guard

end P196.OriginalCountObserver.QuietGapZeroTailGuardObstructionAudit
