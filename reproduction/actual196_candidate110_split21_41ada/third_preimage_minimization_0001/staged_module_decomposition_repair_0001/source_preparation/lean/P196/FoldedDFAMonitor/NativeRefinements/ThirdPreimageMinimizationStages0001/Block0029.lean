import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Reflection

/-! Staged source decomposition of the exact saved Third certificate.
This module is uncompiled. It asserts no runtime or memory improvement. -/

namespace Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace StagedCertificate

private theorem transition_mask_cell_0464 :
    checkedNatRange transitionMaskCheck 7424 16 = true := by
  rfl

private theorem transition_mask_cell_0465 :
    checkedNatRange transitionMaskCheck 7440 16 = true := by
  rfl

private theorem transition_mask_cell_0466 :
    checkedNatRange transitionMaskCheck 7456 16 = true := by
  rfl

private theorem transition_mask_cell_0467 :
    checkedNatRange transitionMaskCheck 7472 16 = true := by
  rfl

private theorem transition_mask_cell_0468 :
    checkedNatRange transitionMaskCheck 7488 16 = true := by
  rfl

private theorem transition_mask_cell_0469 :
    checkedNatRange transitionMaskCheck 7504 16 = true := by
  rfl

private theorem transition_mask_cell_0470 :
    checkedNatRange transitionMaskCheck 7520 16 = true := by
  rfl

private theorem transition_mask_cell_0471 :
    checkedNatRange transitionMaskCheck 7536 16 = true := by
  rfl

private theorem transition_mask_cell_0472 :
    checkedNatRange transitionMaskCheck 7552 16 = true := by
  rfl

private theorem transition_mask_cell_0473 :
    checkedNatRange transitionMaskCheck 7568 16 = true := by
  rfl

private theorem transition_mask_cell_0474 :
    checkedNatRange transitionMaskCheck 7584 16 = true := by
  rfl

private theorem transition_mask_cell_0475 :
    checkedNatRange transitionMaskCheck 7600 16 = true := by
  rfl

private theorem transition_mask_cell_0476 :
    checkedNatRange transitionMaskCheck 7616 16 = true := by
  rfl

private theorem transition_mask_cell_0477 :
    checkedNatRange transitionMaskCheck 7632 16 = true := by
  rfl

private theorem transition_mask_cell_0478 :
    checkedNatRange transitionMaskCheck 7648 16 = true := by
  rfl

private theorem transition_mask_cell_0479 :
    checkedNatRange transitionMaskCheck 7664 16 = true := by
  rfl

theorem transition_mask_block_0029 :
    ∀ i : Fin 256, transitionMaskRow (7424 + i.val) := by
  exact checkedRows_sound 7424 256
    (checkedNatRange_append transitionMaskCheck 128 7424 128
      (checkedNatRange_append transitionMaskCheck 64 7424 64
      (checkedNatRange_append transitionMaskCheck 32 7424 32
      (checkedNatRange_append transitionMaskCheck 16 7424 16
      transition_mask_cell_0464
      transition_mask_cell_0465)
      (checkedNatRange_append transitionMaskCheck 16 7456 16
      transition_mask_cell_0466
      transition_mask_cell_0467))
      (checkedNatRange_append transitionMaskCheck 32 7488 32
      (checkedNatRange_append transitionMaskCheck 16 7488 16
      transition_mask_cell_0468
      transition_mask_cell_0469)
      (checkedNatRange_append transitionMaskCheck 16 7520 16
      transition_mask_cell_0470
      transition_mask_cell_0471)))
      (checkedNatRange_append transitionMaskCheck 64 7552 64
      (checkedNatRange_append transitionMaskCheck 32 7552 32
      (checkedNatRange_append transitionMaskCheck 16 7552 16
      transition_mask_cell_0472
      transition_mask_cell_0473)
      (checkedNatRange_append transitionMaskCheck 16 7584 16
      transition_mask_cell_0474
      transition_mask_cell_0475))
      (checkedNatRange_append transitionMaskCheck 32 7616 32
      (checkedNatRange_append transitionMaskCheck 16 7616 16
      transition_mask_cell_0476
      transition_mask_cell_0477)
      (checkedNatRange_append transitionMaskCheck 16 7648 16
      transition_mask_cell_0478
      transition_mask_cell_0479))))
#check transition_mask_block_0029

#print axioms Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001.StagedCertificate.transition_mask_block_0029

end StagedCertificate

end Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
