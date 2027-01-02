import P196.OriginalCountObserver.QuietGapResidueParentGuard

namespace P196.OriginalCountObserver.QuietGapResidueParentGuardAudit

open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalCountObserver.CorrelatedPredecessors
open P196.OriginalCountObserver.FixedDepthTwoImageProjection
open P196.OriginalCountObserver.StageThirtyThreeCompactMachine (residueObserver)
open P196.OriginalCountObserver.FirstHit89QuietGapFamily (family)
open P196.OriginalCountObserver.QuietGapResidueParentGuard

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem checked_residue_parent_edge (k : Nat) :
    Ready (residueParent k) ∧ stepWord (residueParent k) = family k :=
  @P196.OriginalCountObserver.QuietGapResidueParentGuard.residue_parent_edge k

theorem checked_residue_parent_count (k : Nat) :
    (residueParent k).pairs.length = 13 + k :=
  @P196.OriginalCountObserver.QuietGapResidueParentGuard.residue_parent_count k

theorem checked_residue_parent_observation (k : Nat) :
    observation residueObserver (residueParent k) =
      (parentResidue k, none) :=
  @P196.OriginalCountObserver.QuietGapResidueParentGuard.residue_parent_observation k

theorem checked_parent_residue_zero :
    parentResidue 0 = (⟨5, by decide⟩ : Fin 11) :=
  @P196.OriginalCountObserver.QuietGapResidueParentGuard.parent_residue_zero

theorem checked_parent_residue_one :
    parentResidue 1 = (⟨6, by decide⟩ : Fin 11) :=
  @P196.OriginalCountObserver.QuietGapResidueParentGuard.parent_residue_one

theorem checked_parent_residue_period_two (k : Nat) :
    parentResidue (k + 2) = parentResidue k :=
  @P196.OriginalCountObserver.QuietGapResidueParentGuard.parent_residue_period_two k

theorem checked_full_raw_residue_parent (k : Nat) (v : Word)
    (he : fullRawSignature v = fullRawSignature (family k)) :
    ∃ r : Word, Ready r ∧ v = stepWord r ∧
      r.pairs.length = 13 + k ∧
      observation residueObserver r = (parentResidue k, none) :=
  @P196.OriginalCountObserver.QuietGapResidueParentGuard.full_raw_residue_parent k v he

#print axioms P196.OriginalCountObserver.QuietGapResidueParentGuardAudit.checked_residue_parent_edge
#print axioms P196.OriginalCountObserver.QuietGapResidueParentGuardAudit.checked_residue_parent_observation
#print axioms P196.OriginalCountObserver.QuietGapResidueParentGuardAudit.checked_parent_residue_period_two
#print axioms P196.OriginalCountObserver.QuietGapResidueParentGuardAudit.checked_full_raw_residue_parent

end P196.OriginalCountObserver.QuietGapResidueParentGuardAudit
