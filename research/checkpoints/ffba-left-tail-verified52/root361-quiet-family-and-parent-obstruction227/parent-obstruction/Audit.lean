import P196.OriginalCountObserver.QuietGapParentObstruction

namespace P196.OriginalCountObserver.QuietGapParentObstructionAudit

open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage
open P196.OriginalArithmeticGuard (V)
open P196.OriginalCountObserver.CorrelatedPredecessors (observation)
open P196.OriginalCountObserver.FixedDepthTwoImageProjection (BaseSize fullBase)


open P196.OriginalCountObserver.QuietGapParentObstruction

set_option autoImplicit false

theorem grandparents_ready_and_mod11 :
    Ready grandparent ∧ Ready competingGrandparent ∧
      V grandparent % 11 = 0 ∧ V competingGrandparent % 11 = 0 :=
  P196.OriginalCountObserver.QuietGapParentObstruction.grandparents_ready_and_mod11

theorem original_edges :
    stepWord grandparent = chosenParent ∧
      stepWord competingGrandparent = competingParent :=
  P196.OriginalCountObserver.QuietGapParentObstruction.original_edges

theorem grandparents_same_count_and_base :
    grandparent.pairs.length = 13 ∧
      competingGrandparent.pairs.length = 13 ∧
      observation fullBase grandparent =
        observation fullBase competingGrandparent :=
  P196.OriginalCountObserver.QuietGapParentObstruction.grandparents_same_count_and_base

theorem distinct_forward_images :
    stepWord competingGrandparent ≠ stepWord grandparent :=
  P196.OriginalCountObserver.QuietGapParentObstruction.distinct_forward_images

theorem no_counted_base_forward_collapse :
    ¬ (∀ r : Word, Ready r →
      r.pairs.length = grandparent.pairs.length →
      observation fullBase r = observation fullBase grandparent →
      stepWord r = chosenParent) :=
  P196.OriginalCountObserver.QuietGapParentObstruction.no_counted_base_forward_collapse

#print axioms P196.OriginalCountObserver.QuietGapParentObstructionAudit.grandparents_ready_and_mod11
#print axioms P196.OriginalCountObserver.QuietGapParentObstructionAudit.original_edges
#print axioms P196.OriginalCountObserver.QuietGapParentObstructionAudit.grandparents_same_count_and_base
#print axioms P196.OriginalCountObserver.QuietGapParentObstructionAudit.distinct_forward_images
#print axioms P196.OriginalCountObserver.QuietGapParentObstructionAudit.no_counted_base_forward_collapse

end P196.OriginalCountObserver.QuietGapParentObstructionAudit
