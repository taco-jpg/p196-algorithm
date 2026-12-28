import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Reflection

/-! Staged source decomposition of the exact saved Third certificate.
This module is uncompiled. It asserts no runtime or memory improvement. -/

namespace Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace StagedCertificate

private theorem transition_mask_cell_0416 :
    checkedNatRange transitionMaskCheck 6656 16 = true := by
  rfl

private theorem transition_mask_cell_0417 :
    checkedNatRange transitionMaskCheck 6672 16 = true := by
  rfl

private theorem transition_mask_cell_0418 :
    checkedNatRange transitionMaskCheck 6688 16 = true := by
  rfl

private theorem transition_mask_cell_0419 :
    checkedNatRange transitionMaskCheck 6704 16 = true := by
  rfl

private theorem transition_mask_cell_0420 :
    checkedNatRange transitionMaskCheck 6720 16 = true := by
  rfl

private theorem transition_mask_cell_0421 :
    checkedNatRange transitionMaskCheck 6736 16 = true := by
  rfl

private theorem transition_mask_cell_0422 :
    checkedNatRange transitionMaskCheck 6752 16 = true := by
  rfl

private theorem transition_mask_cell_0423 :
    checkedNatRange transitionMaskCheck 6768 16 = true := by
  rfl

private theorem transition_mask_cell_0424 :
    checkedNatRange transitionMaskCheck 6784 16 = true := by
  rfl

private theorem transition_mask_cell_0425 :
    checkedNatRange transitionMaskCheck 6800 16 = true := by
  rfl

private theorem transition_mask_cell_0426 :
    checkedNatRange transitionMaskCheck 6816 16 = true := by
  rfl

private theorem transition_mask_cell_0427 :
    checkedNatRange transitionMaskCheck 6832 16 = true := by
  rfl

private theorem transition_mask_cell_0428 :
    checkedNatRange transitionMaskCheck 6848 16 = true := by
  rfl

private theorem transition_mask_cell_0429 :
    checkedNatRange transitionMaskCheck 6864 16 = true := by
  rfl

private theorem transition_mask_cell_0430 :
    checkedNatRange transitionMaskCheck 6880 16 = true := by
  rfl

private theorem transition_mask_cell_0431 :
    checkedNatRange transitionMaskCheck 6896 16 = true := by
  rfl

theorem transition_mask_block_0026 :
    ∀ i : Fin 256, transitionMaskRow (6656 + i.val) := by
  exact checkedRows_sound 6656 256
    (checkedNatRange_append transitionMaskCheck 128 6656 128
      (checkedNatRange_append transitionMaskCheck 64 6656 64
      (checkedNatRange_append transitionMaskCheck 32 6656 32
      (checkedNatRange_append transitionMaskCheck 16 6656 16
      transition_mask_cell_0416
      transition_mask_cell_0417)
      (checkedNatRange_append transitionMaskCheck 16 6688 16
      transition_mask_cell_0418
      transition_mask_cell_0419))
      (checkedNatRange_append transitionMaskCheck 32 6720 32
      (checkedNatRange_append transitionMaskCheck 16 6720 16
      transition_mask_cell_0420
      transition_mask_cell_0421)
      (checkedNatRange_append transitionMaskCheck 16 6752 16
      transition_mask_cell_0422
      transition_mask_cell_0423)))
      (checkedNatRange_append transitionMaskCheck 64 6784 64
      (checkedNatRange_append transitionMaskCheck 32 6784 32
      (checkedNatRange_append transitionMaskCheck 16 6784 16
      transition_mask_cell_0424
      transition_mask_cell_0425)
      (checkedNatRange_append transitionMaskCheck 16 6816 16
      transition_mask_cell_0426
      transition_mask_cell_0427))
      (checkedNatRange_append transitionMaskCheck 32 6848 32
      (checkedNatRange_append transitionMaskCheck 16 6848 16
      transition_mask_cell_0428
      transition_mask_cell_0429)
      (checkedNatRange_append transitionMaskCheck 16 6880 16
      transition_mask_cell_0430
      transition_mask_cell_0431))))
#check transition_mask_block_0026

#print axioms Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001.StagedCertificate.transition_mask_block_0026

end StagedCertificate

end Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
