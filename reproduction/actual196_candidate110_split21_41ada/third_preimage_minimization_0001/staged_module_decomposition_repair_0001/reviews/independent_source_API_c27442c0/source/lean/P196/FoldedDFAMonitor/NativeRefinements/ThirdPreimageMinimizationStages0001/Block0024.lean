import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Reflection

/-! Staged source decomposition of the exact saved Third certificate.
This module is uncompiled. It asserts no runtime or memory improvement. -/

namespace Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace StagedCertificate

private theorem transition_mask_cell_0384 :
    checkedNatRange transitionMaskCheck 6144 16 = true := by
  rfl

private theorem transition_mask_cell_0385 :
    checkedNatRange transitionMaskCheck 6160 16 = true := by
  rfl

private theorem transition_mask_cell_0386 :
    checkedNatRange transitionMaskCheck 6176 16 = true := by
  rfl

private theorem transition_mask_cell_0387 :
    checkedNatRange transitionMaskCheck 6192 16 = true := by
  rfl

private theorem transition_mask_cell_0388 :
    checkedNatRange transitionMaskCheck 6208 16 = true := by
  rfl

private theorem transition_mask_cell_0389 :
    checkedNatRange transitionMaskCheck 6224 16 = true := by
  rfl

private theorem transition_mask_cell_0390 :
    checkedNatRange transitionMaskCheck 6240 16 = true := by
  rfl

private theorem transition_mask_cell_0391 :
    checkedNatRange transitionMaskCheck 6256 16 = true := by
  rfl

private theorem transition_mask_cell_0392 :
    checkedNatRange transitionMaskCheck 6272 16 = true := by
  rfl

private theorem transition_mask_cell_0393 :
    checkedNatRange transitionMaskCheck 6288 16 = true := by
  rfl

private theorem transition_mask_cell_0394 :
    checkedNatRange transitionMaskCheck 6304 16 = true := by
  rfl

private theorem transition_mask_cell_0395 :
    checkedNatRange transitionMaskCheck 6320 16 = true := by
  rfl

private theorem transition_mask_cell_0396 :
    checkedNatRange transitionMaskCheck 6336 16 = true := by
  rfl

private theorem transition_mask_cell_0397 :
    checkedNatRange transitionMaskCheck 6352 16 = true := by
  rfl

private theorem transition_mask_cell_0398 :
    checkedNatRange transitionMaskCheck 6368 16 = true := by
  rfl

private theorem transition_mask_cell_0399 :
    checkedNatRange transitionMaskCheck 6384 16 = true := by
  rfl

theorem transition_mask_block_0024 :
    ∀ i : Fin 256, transitionMaskRow (6144 + i.val) := by
  exact checkedRows_sound 6144 256
    (checkedNatRange_append transitionMaskCheck 128 6144 128
      (checkedNatRange_append transitionMaskCheck 64 6144 64
      (checkedNatRange_append transitionMaskCheck 32 6144 32
      (checkedNatRange_append transitionMaskCheck 16 6144 16
      transition_mask_cell_0384
      transition_mask_cell_0385)
      (checkedNatRange_append transitionMaskCheck 16 6176 16
      transition_mask_cell_0386
      transition_mask_cell_0387))
      (checkedNatRange_append transitionMaskCheck 32 6208 32
      (checkedNatRange_append transitionMaskCheck 16 6208 16
      transition_mask_cell_0388
      transition_mask_cell_0389)
      (checkedNatRange_append transitionMaskCheck 16 6240 16
      transition_mask_cell_0390
      transition_mask_cell_0391)))
      (checkedNatRange_append transitionMaskCheck 64 6272 64
      (checkedNatRange_append transitionMaskCheck 32 6272 32
      (checkedNatRange_append transitionMaskCheck 16 6272 16
      transition_mask_cell_0392
      transition_mask_cell_0393)
      (checkedNatRange_append transitionMaskCheck 16 6304 16
      transition_mask_cell_0394
      transition_mask_cell_0395))
      (checkedNatRange_append transitionMaskCheck 32 6336 32
      (checkedNatRange_append transitionMaskCheck 16 6336 16
      transition_mask_cell_0396
      transition_mask_cell_0397)
      (checkedNatRange_append transitionMaskCheck 16 6368 16
      transition_mask_cell_0398
      transition_mask_cell_0399))))
#check transition_mask_block_0024

#print axioms Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001.StagedCertificate.transition_mask_block_0024

end StagedCertificate

end Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
