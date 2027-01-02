import P196.OriginalCountObserver.QuietGapJointParentGuardObstruction

namespace P196.OriginalCountObserver.QuietGapJointParentGuardObstructionAudit

open Agent107.FoldedTransducer Agent107.FoldedDFA
open P196.OriginalForwardImage (PairPath)
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalCountObserver.CorrelatedPredecessors
open P196.OriginalCountObserver.CorrelatedPredecessorEquality
open P196.OriginalCountObserver.WeightedPrefixComputation
open P196.OriginalCountObserver.RawPrefixProjection
open P196.OriginalCountObserver.FixedDepthTwoImageProjection
open P196.OriginalCountObserver.StageThirtyThreeCompactMachine
  (physical residueObserver full_base_refines_residue)
open P196.OriginalCountObserver.FirstHit89QuietGapFamily (family)
open P196.OriginalCountObserver.QuietGapResidueParentGuard (residueParent)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

open P196.OriginalCountObserver.QuietGapJointParentGuardObstruction

theorem checked_original_joint_edges (k : Nat) :
    (Ready (oddAnchor k) ∧ stepWord (oddAnchor k) = family (4+k)) ∧
    (Ready (oddAlternative k) ∧ stepWord (oddAlternative k) = alternative k) ∧
    (Ready (evenAlternative k) ∧ stepWord (evenAlternative k) = alternative k) ∧
    (Ready (separatingParent k) ∧
      stepWord (separatingParent k) = family (4+k)) :=
  @P196.OriginalCountObserver.QuietGapJointParentGuardObstruction.original_joint_edges k

theorem checked_joint_parent_observations (k : Nat) :
    observation inner (oddAlternative k) = observation inner (oddAnchor k) ∧
    observation inner (evenAlternative k) =
      observation inner (residueParent (4+k)) :=
  @P196.OriginalCountObserver.QuietGapJointParentGuardObstruction.joint_parent_observations k

theorem checked_exact_counts_and_centers (k : Nat) :
    (oddAnchor k).pairs.length = 17+k ∧
    (oddAlternative k).pairs.length = 17+k ∧
    (evenAlternative k).pairs.length = 17+k ∧
    (alternative k).pairs.length = 17+k ∧
    (oddAlternative k).center = some 0 ∧
    (evenAlternative k).center = none ∧
    (alternative k).center = some 0 :=
  @P196.OriginalCountObserver.QuietGapJointParentGuardObstruction.exact_counts_and_centers k

theorem checked_successor_base_and_carry (k : Nat) :
    observation fullBase (alternative k) =
      observation fullBase (family (4+k)) ∧
    CarryParityFactor.prefixState (alternative k) =
      CarryParityFactor.prefixState (family (4+k)) :=
  @P196.OriginalCountObserver.QuietGapJointParentGuardObstruction.successor_base_and_carry k

theorem checked_separating_parent_complete_prefix (k : Nat) :
    PrefixCertificate fullBase fullBase
      (separatingParent k).pairs separatingLayer ∧
    PairPath (initial 1) (separatingParent k).pairs (family (4+k)).pairs
      ⟨1,0,0,0,true⟩ :=
  @P196.OriginalCountObserver.QuietGapJointParentGuardObstruction.separating_parent_complete_prefix k

theorem checked_raw_signatures_distinct (k : Nat) :
    fullRawSignature (alternative k) ≠ fullRawSignature (family (4+k)) :=
  @P196.OriginalCountObserver.QuietGapJointParentGuardObstruction.raw_signatures_distinct k

theorem checked_original_successors_distinct (k : Nat) :
    alternative k ≠ family (4+k) :=
  @P196.OriginalCountObserver.QuietGapJointParentGuardObstruction.original_successors_distinct k

theorem checked_all_padding_joint_guard_obstruction (k : Nat) :
    ∃ q r : Word,
      Ready q ∧ Ready r ∧
      q.pairs.length = 17+k ∧ r.pairs.length = 17+k ∧
      observation inner q = observation inner (oddAnchor k) ∧
      observation inner r = observation inner (residueParent (4+k)) ∧
      stepWord q = stepWord r ∧
      observation fullBase (stepWord q) =
        observation fullBase (family (4+k)) ∧
      CarryParityFactor.prefixState (stepWord q) =
        CarryParityFactor.prefixState (family (4+k)) ∧
      stepWord q ≠ family (4+k) ∧
      fullRawSignature (stepWord q) ≠ fullRawSignature (family (4+k)) :=
  @P196.OriginalCountObserver.QuietGapJointParentGuardObstruction.all_padding_joint_guard_obstruction k

#print axioms P196.OriginalCountObserver.QuietGapJointParentGuardObstructionAudit.checked_original_joint_edges
#print axioms P196.OriginalCountObserver.QuietGapJointParentGuardObstructionAudit.checked_joint_parent_observations
#print axioms P196.OriginalCountObserver.QuietGapJointParentGuardObstructionAudit.checked_exact_counts_and_centers
#print axioms P196.OriginalCountObserver.QuietGapJointParentGuardObstructionAudit.checked_successor_base_and_carry
#print axioms P196.OriginalCountObserver.QuietGapJointParentGuardObstructionAudit.checked_separating_parent_complete_prefix
#print axioms P196.OriginalCountObserver.QuietGapJointParentGuardObstructionAudit.checked_raw_signatures_distinct
#print axioms P196.OriginalCountObserver.QuietGapJointParentGuardObstructionAudit.checked_original_successors_distinct
#print axioms P196.OriginalCountObserver.QuietGapJointParentGuardObstructionAudit.checked_all_padding_joint_guard_obstruction

end P196.OriginalCountObserver.QuietGapJointParentGuardObstructionAudit
