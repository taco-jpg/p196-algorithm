import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Reflection

/-! Staged source decomposition of the exact saved Third certificate.
This module is uncompiled. It asserts no runtime or memory improvement. -/

namespace Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace StagedCertificate

private theorem transition_mask_cell_0336 :
    checkedNatRange transitionMaskCheck 5376 16 = true := by
  rfl

private theorem transition_mask_cell_0337 :
    checkedNatRange transitionMaskCheck 5392 16 = true := by
  rfl

private theorem transition_mask_cell_0338 :
    checkedNatRange transitionMaskCheck 5408 16 = true := by
  rfl

private theorem transition_mask_cell_0339 :
    checkedNatRange transitionMaskCheck 5424 16 = true := by
  rfl

private theorem transition_mask_cell_0340 :
    checkedNatRange transitionMaskCheck 5440 16 = true := by
  rfl

private theorem transition_mask_cell_0341 :
    checkedNatRange transitionMaskCheck 5456 16 = true := by
  rfl

private theorem transition_mask_cell_0342 :
    checkedNatRange transitionMaskCheck 5472 16 = true := by
  rfl

private theorem transition_mask_cell_0343 :
    checkedNatRange transitionMaskCheck 5488 16 = true := by
  rfl

private theorem transition_mask_cell_0344 :
    checkedNatRange transitionMaskCheck 5504 16 = true := by
  rfl

private theorem transition_mask_cell_0345 :
    checkedNatRange transitionMaskCheck 5520 16 = true := by
  rfl

private theorem transition_mask_cell_0346 :
    checkedNatRange transitionMaskCheck 5536 16 = true := by
  rfl

private theorem transition_mask_cell_0347 :
    checkedNatRange transitionMaskCheck 5552 16 = true := by
  rfl

private theorem transition_mask_cell_0348 :
    checkedNatRange transitionMaskCheck 5568 16 = true := by
  rfl

private theorem transition_mask_cell_0349 :
    checkedNatRange transitionMaskCheck 5584 16 = true := by
  rfl

private theorem transition_mask_cell_0350 :
    checkedNatRange transitionMaskCheck 5600 16 = true := by
  rfl

private theorem transition_mask_cell_0351 :
    checkedNatRange transitionMaskCheck 5616 16 = true := by
  rfl

theorem transition_mask_block_0021 :
    ∀ i : Fin 256, transitionMaskRow (5376 + i.val) := by
  exact checkedRows_sound 5376 256
    (checkedNatRange_append transitionMaskCheck 128 5376 128
      (checkedNatRange_append transitionMaskCheck 64 5376 64
      (checkedNatRange_append transitionMaskCheck 32 5376 32
      (checkedNatRange_append transitionMaskCheck 16 5376 16
      transition_mask_cell_0336
      transition_mask_cell_0337)
      (checkedNatRange_append transitionMaskCheck 16 5408 16
      transition_mask_cell_0338
      transition_mask_cell_0339))
      (checkedNatRange_append transitionMaskCheck 32 5440 32
      (checkedNatRange_append transitionMaskCheck 16 5440 16
      transition_mask_cell_0340
      transition_mask_cell_0341)
      (checkedNatRange_append transitionMaskCheck 16 5472 16
      transition_mask_cell_0342
      transition_mask_cell_0343)))
      (checkedNatRange_append transitionMaskCheck 64 5504 64
      (checkedNatRange_append transitionMaskCheck 32 5504 32
      (checkedNatRange_append transitionMaskCheck 16 5504 16
      transition_mask_cell_0344
      transition_mask_cell_0345)
      (checkedNatRange_append transitionMaskCheck 16 5536 16
      transition_mask_cell_0346
      transition_mask_cell_0347))
      (checkedNatRange_append transitionMaskCheck 32 5568 32
      (checkedNatRange_append transitionMaskCheck 16 5568 16
      transition_mask_cell_0348
      transition_mask_cell_0349)
      (checkedNatRange_append transitionMaskCheck 16 5600 16
      transition_mask_cell_0350
      transition_mask_cell_0351))))
#check transition_mask_block_0021

#print axioms Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001.StagedCertificate.transition_mask_block_0021

end StagedCertificate

end Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
