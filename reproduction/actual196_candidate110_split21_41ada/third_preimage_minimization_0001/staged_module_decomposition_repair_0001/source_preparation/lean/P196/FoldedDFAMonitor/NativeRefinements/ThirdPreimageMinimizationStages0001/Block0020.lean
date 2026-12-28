import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Reflection

/-! Staged source decomposition of the exact saved Third certificate.
This module is uncompiled. It asserts no runtime or memory improvement. -/

namespace Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace StagedCertificate

private theorem transition_mask_cell_0320 :
    checkedNatRange transitionMaskCheck 5120 16 = true := by
  rfl

private theorem transition_mask_cell_0321 :
    checkedNatRange transitionMaskCheck 5136 16 = true := by
  rfl

private theorem transition_mask_cell_0322 :
    checkedNatRange transitionMaskCheck 5152 16 = true := by
  rfl

private theorem transition_mask_cell_0323 :
    checkedNatRange transitionMaskCheck 5168 16 = true := by
  rfl

private theorem transition_mask_cell_0324 :
    checkedNatRange transitionMaskCheck 5184 16 = true := by
  rfl

private theorem transition_mask_cell_0325 :
    checkedNatRange transitionMaskCheck 5200 16 = true := by
  rfl

private theorem transition_mask_cell_0326 :
    checkedNatRange transitionMaskCheck 5216 16 = true := by
  rfl

private theorem transition_mask_cell_0327 :
    checkedNatRange transitionMaskCheck 5232 16 = true := by
  rfl

private theorem transition_mask_cell_0328 :
    checkedNatRange transitionMaskCheck 5248 16 = true := by
  rfl

private theorem transition_mask_cell_0329 :
    checkedNatRange transitionMaskCheck 5264 16 = true := by
  rfl

private theorem transition_mask_cell_0330 :
    checkedNatRange transitionMaskCheck 5280 16 = true := by
  rfl

private theorem transition_mask_cell_0331 :
    checkedNatRange transitionMaskCheck 5296 16 = true := by
  rfl

private theorem transition_mask_cell_0332 :
    checkedNatRange transitionMaskCheck 5312 16 = true := by
  rfl

private theorem transition_mask_cell_0333 :
    checkedNatRange transitionMaskCheck 5328 16 = true := by
  rfl

private theorem transition_mask_cell_0334 :
    checkedNatRange transitionMaskCheck 5344 16 = true := by
  rfl

private theorem transition_mask_cell_0335 :
    checkedNatRange transitionMaskCheck 5360 16 = true := by
  rfl

theorem transition_mask_block_0020 :
    ∀ i : Fin 256, transitionMaskRow (5120 + i.val) := by
  exact checkedRows_sound 5120 256
    (checkedNatRange_append transitionMaskCheck 128 5120 128
      (checkedNatRange_append transitionMaskCheck 64 5120 64
      (checkedNatRange_append transitionMaskCheck 32 5120 32
      (checkedNatRange_append transitionMaskCheck 16 5120 16
      transition_mask_cell_0320
      transition_mask_cell_0321)
      (checkedNatRange_append transitionMaskCheck 16 5152 16
      transition_mask_cell_0322
      transition_mask_cell_0323))
      (checkedNatRange_append transitionMaskCheck 32 5184 32
      (checkedNatRange_append transitionMaskCheck 16 5184 16
      transition_mask_cell_0324
      transition_mask_cell_0325)
      (checkedNatRange_append transitionMaskCheck 16 5216 16
      transition_mask_cell_0326
      transition_mask_cell_0327)))
      (checkedNatRange_append transitionMaskCheck 64 5248 64
      (checkedNatRange_append transitionMaskCheck 32 5248 32
      (checkedNatRange_append transitionMaskCheck 16 5248 16
      transition_mask_cell_0328
      transition_mask_cell_0329)
      (checkedNatRange_append transitionMaskCheck 16 5280 16
      transition_mask_cell_0330
      transition_mask_cell_0331))
      (checkedNatRange_append transitionMaskCheck 32 5312 32
      (checkedNatRange_append transitionMaskCheck 16 5312 16
      transition_mask_cell_0332
      transition_mask_cell_0333)
      (checkedNatRange_append transitionMaskCheck 16 5344 16
      transition_mask_cell_0334
      transition_mask_cell_0335))))
#check transition_mask_block_0020

#print axioms Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001.StagedCertificate.transition_mask_block_0020

end StagedCertificate

end Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
