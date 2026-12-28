import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Reflection

/-! Staged source decomposition of the exact saved Third certificate.
This module is uncompiled. It asserts no runtime or memory improvement. -/

namespace Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace StagedCertificate

private theorem transition_mask_cell_0224 :
    checkedNatRange transitionMaskCheck 3584 16 = true := by
  rfl

private theorem transition_mask_cell_0225 :
    checkedNatRange transitionMaskCheck 3600 16 = true := by
  rfl

private theorem transition_mask_cell_0226 :
    checkedNatRange transitionMaskCheck 3616 16 = true := by
  rfl

private theorem transition_mask_cell_0227 :
    checkedNatRange transitionMaskCheck 3632 16 = true := by
  rfl

private theorem transition_mask_cell_0228 :
    checkedNatRange transitionMaskCheck 3648 16 = true := by
  rfl

private theorem transition_mask_cell_0229 :
    checkedNatRange transitionMaskCheck 3664 16 = true := by
  rfl

private theorem transition_mask_cell_0230 :
    checkedNatRange transitionMaskCheck 3680 16 = true := by
  rfl

private theorem transition_mask_cell_0231 :
    checkedNatRange transitionMaskCheck 3696 16 = true := by
  rfl

private theorem transition_mask_cell_0232 :
    checkedNatRange transitionMaskCheck 3712 16 = true := by
  rfl

private theorem transition_mask_cell_0233 :
    checkedNatRange transitionMaskCheck 3728 16 = true := by
  rfl

private theorem transition_mask_cell_0234 :
    checkedNatRange transitionMaskCheck 3744 16 = true := by
  rfl

private theorem transition_mask_cell_0235 :
    checkedNatRange transitionMaskCheck 3760 16 = true := by
  rfl

private theorem transition_mask_cell_0236 :
    checkedNatRange transitionMaskCheck 3776 16 = true := by
  rfl

private theorem transition_mask_cell_0237 :
    checkedNatRange transitionMaskCheck 3792 16 = true := by
  rfl

private theorem transition_mask_cell_0238 :
    checkedNatRange transitionMaskCheck 3808 16 = true := by
  rfl

private theorem transition_mask_cell_0239 :
    checkedNatRange transitionMaskCheck 3824 16 = true := by
  rfl

theorem transition_mask_block_0014 :
    ∀ i : Fin 256, transitionMaskRow (3584 + i.val) := by
  exact checkedRows_sound 3584 256
    (checkedNatRange_append transitionMaskCheck 128 3584 128
      (checkedNatRange_append transitionMaskCheck 64 3584 64
      (checkedNatRange_append transitionMaskCheck 32 3584 32
      (checkedNatRange_append transitionMaskCheck 16 3584 16
      transition_mask_cell_0224
      transition_mask_cell_0225)
      (checkedNatRange_append transitionMaskCheck 16 3616 16
      transition_mask_cell_0226
      transition_mask_cell_0227))
      (checkedNatRange_append transitionMaskCheck 32 3648 32
      (checkedNatRange_append transitionMaskCheck 16 3648 16
      transition_mask_cell_0228
      transition_mask_cell_0229)
      (checkedNatRange_append transitionMaskCheck 16 3680 16
      transition_mask_cell_0230
      transition_mask_cell_0231)))
      (checkedNatRange_append transitionMaskCheck 64 3712 64
      (checkedNatRange_append transitionMaskCheck 32 3712 32
      (checkedNatRange_append transitionMaskCheck 16 3712 16
      transition_mask_cell_0232
      transition_mask_cell_0233)
      (checkedNatRange_append transitionMaskCheck 16 3744 16
      transition_mask_cell_0234
      transition_mask_cell_0235))
      (checkedNatRange_append transitionMaskCheck 32 3776 32
      (checkedNatRange_append transitionMaskCheck 16 3776 16
      transition_mask_cell_0236
      transition_mask_cell_0237)
      (checkedNatRange_append transitionMaskCheck 16 3808 16
      transition_mask_cell_0238
      transition_mask_cell_0239))))
#check transition_mask_block_0014

#print axioms Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001.StagedCertificate.transition_mask_block_0014

end StagedCertificate

end Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
