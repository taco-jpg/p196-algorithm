import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Reflection

/-! Staged source decomposition of the exact saved Third certificate.
This module is uncompiled. It asserts no runtime or memory improvement. -/

namespace Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace StagedCertificate

private theorem transition_mask_cell_0368 :
    checkedNatRange transitionMaskCheck 5888 16 = true := by
  rfl

private theorem transition_mask_cell_0369 :
    checkedNatRange transitionMaskCheck 5904 16 = true := by
  rfl

private theorem transition_mask_cell_0370 :
    checkedNatRange transitionMaskCheck 5920 16 = true := by
  rfl

private theorem transition_mask_cell_0371 :
    checkedNatRange transitionMaskCheck 5936 16 = true := by
  rfl

private theorem transition_mask_cell_0372 :
    checkedNatRange transitionMaskCheck 5952 16 = true := by
  rfl

private theorem transition_mask_cell_0373 :
    checkedNatRange transitionMaskCheck 5968 16 = true := by
  rfl

private theorem transition_mask_cell_0374 :
    checkedNatRange transitionMaskCheck 5984 16 = true := by
  rfl

private theorem transition_mask_cell_0375 :
    checkedNatRange transitionMaskCheck 6000 16 = true := by
  rfl

private theorem transition_mask_cell_0376 :
    checkedNatRange transitionMaskCheck 6016 16 = true := by
  rfl

private theorem transition_mask_cell_0377 :
    checkedNatRange transitionMaskCheck 6032 16 = true := by
  rfl

private theorem transition_mask_cell_0378 :
    checkedNatRange transitionMaskCheck 6048 16 = true := by
  rfl

private theorem transition_mask_cell_0379 :
    checkedNatRange transitionMaskCheck 6064 16 = true := by
  rfl

private theorem transition_mask_cell_0380 :
    checkedNatRange transitionMaskCheck 6080 16 = true := by
  rfl

private theorem transition_mask_cell_0381 :
    checkedNatRange transitionMaskCheck 6096 16 = true := by
  rfl

private theorem transition_mask_cell_0382 :
    checkedNatRange transitionMaskCheck 6112 16 = true := by
  rfl

private theorem transition_mask_cell_0383 :
    checkedNatRange transitionMaskCheck 6128 16 = true := by
  rfl

theorem transition_mask_block_0023 :
    ∀ i : Fin 256, transitionMaskRow (5888 + i.val) := by
  exact checkedRows_sound 5888 256
    (checkedNatRange_append transitionMaskCheck 128 5888 128
      (checkedNatRange_append transitionMaskCheck 64 5888 64
      (checkedNatRange_append transitionMaskCheck 32 5888 32
      (checkedNatRange_append transitionMaskCheck 16 5888 16
      transition_mask_cell_0368
      transition_mask_cell_0369)
      (checkedNatRange_append transitionMaskCheck 16 5920 16
      transition_mask_cell_0370
      transition_mask_cell_0371))
      (checkedNatRange_append transitionMaskCheck 32 5952 32
      (checkedNatRange_append transitionMaskCheck 16 5952 16
      transition_mask_cell_0372
      transition_mask_cell_0373)
      (checkedNatRange_append transitionMaskCheck 16 5984 16
      transition_mask_cell_0374
      transition_mask_cell_0375)))
      (checkedNatRange_append transitionMaskCheck 64 6016 64
      (checkedNatRange_append transitionMaskCheck 32 6016 32
      (checkedNatRange_append transitionMaskCheck 16 6016 16
      transition_mask_cell_0376
      transition_mask_cell_0377)
      (checkedNatRange_append transitionMaskCheck 16 6048 16
      transition_mask_cell_0378
      transition_mask_cell_0379))
      (checkedNatRange_append transitionMaskCheck 32 6080 32
      (checkedNatRange_append transitionMaskCheck 16 6080 16
      transition_mask_cell_0380
      transition_mask_cell_0381)
      (checkedNatRange_append transitionMaskCheck 16 6112 16
      transition_mask_cell_0382
      transition_mask_cell_0383))))
#check transition_mask_block_0023

#print axioms Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001.StagedCertificate.transition_mask_block_0023

end StagedCertificate

end Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
