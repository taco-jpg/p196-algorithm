import P196.OriginalCountObserver.QuietGapSignatureBadCell

namespace P196.OriginalCountObserver.QuietGapSignatureBadCellAudit

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalCountObserver.CorrelatedPredecessors
open P196.OriginalCountObserver.FixedDepthTwoImageProjection
open P196.OriginalCountObserver.FirstHit89QuietGapFamily
open P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine
open P196.OriginalCountObserver.QuietGapSignatureBadCell

theorem check_base_observation_family_cell_bad :
    ∀ (k : Nat) (v : Word), Ready v →
      observation fullBase v = observation fullBase (family k) →
      BadWord (width v) (columns v) :=
  base_observation_family_cell_bad

theorem check_full_raw_family_cell_bad :
    ∀ (k : Nat) (v : Word), Ready v →
      fullRawSignature v = fullRawSignature (family k) →
      BadWord (width v) (columns v) :=
  full_raw_family_cell_bad

example (v : Word) :
    outsideFamilyCells v ↔
      ∀ k : Nat, fullRawSignature v ≠ fullRawSignature (family k) := Iff.rfl

theorem check_family_cell_has_safe_external_predecessor :
    ∀ k : Nat, ∃ p : Word, ModElevenReady p ∧
      ¬ BadWord (width p) (columns p) ∧
      outsideFamilyCells p ∧ stepWord p = family k :=
  family_cell_has_safe_external_predecessor

theorem check_family_cell_complement_not_forward_closed :
    ¬ (∀ v : Word, Ready v → outsideFamilyCells v →
      outsideFamilyCells (stepWord v)) :=
  family_cell_complement_not_forward_closed

end P196.OriginalCountObserver.QuietGapSignatureBadCellAudit

#print axioms P196.OriginalCountObserver.QuietGapSignatureBadCellAudit.check_base_observation_family_cell_bad
#print axioms P196.OriginalCountObserver.QuietGapSignatureBadCellAudit.check_full_raw_family_cell_bad
#print axioms P196.OriginalCountObserver.QuietGapSignatureBadCellAudit.check_family_cell_has_safe_external_predecessor
#print axioms P196.OriginalCountObserver.QuietGapSignatureBadCellAudit.check_family_cell_complement_not_forward_closed
