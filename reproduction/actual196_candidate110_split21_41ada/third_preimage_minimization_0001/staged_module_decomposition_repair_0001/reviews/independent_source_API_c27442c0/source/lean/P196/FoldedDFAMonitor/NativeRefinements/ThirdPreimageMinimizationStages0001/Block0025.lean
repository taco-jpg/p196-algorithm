import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Reflection

/-! Staged source decomposition of the exact saved Third certificate.
This module is uncompiled. It asserts no runtime or memory improvement. -/

namespace Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace StagedCertificate

private theorem transition_mask_cell_0400 :
    checkedNatRange transitionMaskCheck 6400 16 = true := by
  rfl

private theorem transition_mask_cell_0401 :
    checkedNatRange transitionMaskCheck 6416 16 = true := by
  rfl

private theorem transition_mask_cell_0402 :
    checkedNatRange transitionMaskCheck 6432 16 = true := by
  rfl

private theorem transition_mask_cell_0403 :
    checkedNatRange transitionMaskCheck 6448 16 = true := by
  rfl

private theorem transition_mask_cell_0404 :
    checkedNatRange transitionMaskCheck 6464 16 = true := by
  rfl

private theorem transition_mask_cell_0405 :
    checkedNatRange transitionMaskCheck 6480 16 = true := by
  rfl

private theorem transition_mask_cell_0406 :
    checkedNatRange transitionMaskCheck 6496 16 = true := by
  rfl

private theorem transition_mask_cell_0407 :
    checkedNatRange transitionMaskCheck 6512 16 = true := by
  rfl

private theorem transition_mask_cell_0408 :
    checkedNatRange transitionMaskCheck 6528 16 = true := by
  rfl

private theorem transition_mask_cell_0409 :
    checkedNatRange transitionMaskCheck 6544 16 = true := by
  rfl

private theorem transition_mask_cell_0410 :
    checkedNatRange transitionMaskCheck 6560 16 = true := by
  rfl

private theorem transition_mask_cell_0411 :
    checkedNatRange transitionMaskCheck 6576 16 = true := by
  rfl

private theorem transition_mask_cell_0412 :
    checkedNatRange transitionMaskCheck 6592 16 = true := by
  rfl

private theorem transition_mask_cell_0413 :
    checkedNatRange transitionMaskCheck 6608 16 = true := by
  rfl

private theorem transition_mask_cell_0414 :
    checkedNatRange transitionMaskCheck 6624 16 = true := by
  rfl

private theorem transition_mask_cell_0415 :
    checkedNatRange transitionMaskCheck 6640 16 = true := by
  rfl

theorem transition_mask_block_0025 :
    ∀ i : Fin 256, transitionMaskRow (6400 + i.val) := by
  exact checkedRows_sound 6400 256
    (checkedNatRange_append transitionMaskCheck 128 6400 128
      (checkedNatRange_append transitionMaskCheck 64 6400 64
      (checkedNatRange_append transitionMaskCheck 32 6400 32
      (checkedNatRange_append transitionMaskCheck 16 6400 16
      transition_mask_cell_0400
      transition_mask_cell_0401)
      (checkedNatRange_append transitionMaskCheck 16 6432 16
      transition_mask_cell_0402
      transition_mask_cell_0403))
      (checkedNatRange_append transitionMaskCheck 32 6464 32
      (checkedNatRange_append transitionMaskCheck 16 6464 16
      transition_mask_cell_0404
      transition_mask_cell_0405)
      (checkedNatRange_append transitionMaskCheck 16 6496 16
      transition_mask_cell_0406
      transition_mask_cell_0407)))
      (checkedNatRange_append transitionMaskCheck 64 6528 64
      (checkedNatRange_append transitionMaskCheck 32 6528 32
      (checkedNatRange_append transitionMaskCheck 16 6528 16
      transition_mask_cell_0408
      transition_mask_cell_0409)
      (checkedNatRange_append transitionMaskCheck 16 6560 16
      transition_mask_cell_0410
      transition_mask_cell_0411))
      (checkedNatRange_append transitionMaskCheck 32 6592 32
      (checkedNatRange_append transitionMaskCheck 16 6592 16
      transition_mask_cell_0412
      transition_mask_cell_0413)
      (checkedNatRange_append transitionMaskCheck 16 6624 16
      transition_mask_cell_0414
      transition_mask_cell_0415))))
#check transition_mask_block_0025

#print axioms Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001.StagedCertificate.transition_mask_block_0025

end StagedCertificate

end Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
