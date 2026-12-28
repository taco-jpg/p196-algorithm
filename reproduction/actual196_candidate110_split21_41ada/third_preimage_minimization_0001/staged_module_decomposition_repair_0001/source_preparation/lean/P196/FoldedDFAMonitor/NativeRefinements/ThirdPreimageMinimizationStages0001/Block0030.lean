import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Reflection

/-! Staged source decomposition of the exact saved Third certificate.
This module is uncompiled. It asserts no runtime or memory improvement. -/

namespace Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace StagedCertificate

private theorem transition_mask_cell_0480 :
    checkedNatRange transitionMaskCheck 7680 16 = true := by
  rfl

private theorem transition_mask_cell_0481 :
    checkedNatRange transitionMaskCheck 7696 16 = true := by
  rfl

private theorem transition_mask_cell_0482 :
    checkedNatRange transitionMaskCheck 7712 16 = true := by
  rfl

private theorem transition_mask_cell_0483 :
    checkedNatRange transitionMaskCheck 7728 16 = true := by
  rfl

private theorem transition_mask_cell_0484 :
    checkedNatRange transitionMaskCheck 7744 16 = true := by
  rfl

private theorem transition_mask_cell_0485 :
    checkedNatRange transitionMaskCheck 7760 16 = true := by
  rfl

private theorem transition_mask_cell_0486 :
    checkedNatRange transitionMaskCheck 7776 16 = true := by
  rfl

private theorem transition_mask_cell_0487 :
    checkedNatRange transitionMaskCheck 7792 16 = true := by
  rfl

private theorem transition_mask_cell_0488 :
    checkedNatRange transitionMaskCheck 7808 16 = true := by
  rfl

private theorem transition_mask_cell_0489 :
    checkedNatRange transitionMaskCheck 7824 16 = true := by
  rfl

private theorem transition_mask_cell_0490 :
    checkedNatRange transitionMaskCheck 7840 16 = true := by
  rfl

private theorem transition_mask_cell_0491 :
    checkedNatRange transitionMaskCheck 7856 16 = true := by
  rfl

private theorem transition_mask_cell_0492 :
    checkedNatRange transitionMaskCheck 7872 5 = true := by
  rfl

theorem transition_mask_block_0030 :
    ∀ i : Fin 197, transitionMaskRow (7680 + i.val) := by
  exact checkedRows_sound 7680 197
    (checkedNatRange_append transitionMaskCheck 96 7680 101
      (checkedNatRange_append transitionMaskCheck 48 7680 48
      (checkedNatRange_append transitionMaskCheck 16 7680 32
      transition_mask_cell_0480
      (checkedNatRange_append transitionMaskCheck 16 7696 16
      transition_mask_cell_0481
      transition_mask_cell_0482))
      (checkedNatRange_append transitionMaskCheck 16 7728 32
      transition_mask_cell_0483
      (checkedNatRange_append transitionMaskCheck 16 7744 16
      transition_mask_cell_0484
      transition_mask_cell_0485)))
      (checkedNatRange_append transitionMaskCheck 48 7776 53
      (checkedNatRange_append transitionMaskCheck 16 7776 32
      transition_mask_cell_0486
      (checkedNatRange_append transitionMaskCheck 16 7792 16
      transition_mask_cell_0487
      transition_mask_cell_0488))
      (checkedNatRange_append transitionMaskCheck 32 7824 21
      (checkedNatRange_append transitionMaskCheck 16 7824 16
      transition_mask_cell_0489
      transition_mask_cell_0490)
      (checkedNatRange_append transitionMaskCheck 16 7856 5
      transition_mask_cell_0491
      transition_mask_cell_0492))))
#check transition_mask_block_0030

#print axioms Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001.StagedCertificate.transition_mask_block_0030

end StagedCertificate

end Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
