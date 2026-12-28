import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Reflection

/-! Staged source decomposition of the exact saved Third certificate.
This module is uncompiled. It asserts no runtime or memory improvement. -/

namespace Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace StagedCertificate

private theorem transition_mask_cell_0096 :
    checkedNatRange transitionMaskCheck 1536 16 = true := by
  rfl

private theorem transition_mask_cell_0097 :
    checkedNatRange transitionMaskCheck 1552 16 = true := by
  rfl

private theorem transition_mask_cell_0098 :
    checkedNatRange transitionMaskCheck 1568 16 = true := by
  rfl

private theorem transition_mask_cell_0099 :
    checkedNatRange transitionMaskCheck 1584 16 = true := by
  rfl

private theorem transition_mask_cell_0100 :
    checkedNatRange transitionMaskCheck 1600 16 = true := by
  rfl

private theorem transition_mask_cell_0101 :
    checkedNatRange transitionMaskCheck 1616 16 = true := by
  rfl

private theorem transition_mask_cell_0102 :
    checkedNatRange transitionMaskCheck 1632 16 = true := by
  rfl

private theorem transition_mask_cell_0103 :
    checkedNatRange transitionMaskCheck 1648 16 = true := by
  rfl

private theorem transition_mask_cell_0104 :
    checkedNatRange transitionMaskCheck 1664 16 = true := by
  rfl

private theorem transition_mask_cell_0105 :
    checkedNatRange transitionMaskCheck 1680 16 = true := by
  rfl

private theorem transition_mask_cell_0106 :
    checkedNatRange transitionMaskCheck 1696 16 = true := by
  rfl

private theorem transition_mask_cell_0107 :
    checkedNatRange transitionMaskCheck 1712 16 = true := by
  rfl

private theorem transition_mask_cell_0108 :
    checkedNatRange transitionMaskCheck 1728 16 = true := by
  rfl

private theorem transition_mask_cell_0109 :
    checkedNatRange transitionMaskCheck 1744 16 = true := by
  rfl

private theorem transition_mask_cell_0110 :
    checkedNatRange transitionMaskCheck 1760 16 = true := by
  rfl

private theorem transition_mask_cell_0111 :
    checkedNatRange transitionMaskCheck 1776 16 = true := by
  rfl

theorem transition_mask_block_0006 :
    ∀ i : Fin 256, transitionMaskRow (1536 + i.val) := by
  exact checkedRows_sound 1536 256
    (checkedNatRange_append transitionMaskCheck 128 1536 128
      (checkedNatRange_append transitionMaskCheck 64 1536 64
      (checkedNatRange_append transitionMaskCheck 32 1536 32
      (checkedNatRange_append transitionMaskCheck 16 1536 16
      transition_mask_cell_0096
      transition_mask_cell_0097)
      (checkedNatRange_append transitionMaskCheck 16 1568 16
      transition_mask_cell_0098
      transition_mask_cell_0099))
      (checkedNatRange_append transitionMaskCheck 32 1600 32
      (checkedNatRange_append transitionMaskCheck 16 1600 16
      transition_mask_cell_0100
      transition_mask_cell_0101)
      (checkedNatRange_append transitionMaskCheck 16 1632 16
      transition_mask_cell_0102
      transition_mask_cell_0103)))
      (checkedNatRange_append transitionMaskCheck 64 1664 64
      (checkedNatRange_append transitionMaskCheck 32 1664 32
      (checkedNatRange_append transitionMaskCheck 16 1664 16
      transition_mask_cell_0104
      transition_mask_cell_0105)
      (checkedNatRange_append transitionMaskCheck 16 1696 16
      transition_mask_cell_0106
      transition_mask_cell_0107))
      (checkedNatRange_append transitionMaskCheck 32 1728 32
      (checkedNatRange_append transitionMaskCheck 16 1728 16
      transition_mask_cell_0108
      transition_mask_cell_0109)
      (checkedNatRange_append transitionMaskCheck 16 1760 16
      transition_mask_cell_0110
      transition_mask_cell_0111))))
#check transition_mask_block_0006

#print axioms Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001.StagedCertificate.transition_mask_block_0006

end StagedCertificate

end Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
