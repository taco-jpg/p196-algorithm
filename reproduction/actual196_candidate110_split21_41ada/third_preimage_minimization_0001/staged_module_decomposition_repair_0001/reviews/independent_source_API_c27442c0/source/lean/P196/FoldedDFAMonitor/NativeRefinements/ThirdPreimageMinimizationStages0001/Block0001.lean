import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Reflection

/-! Staged source decomposition of the exact saved Third certificate.
This module is uncompiled. It asserts no runtime or memory improvement. -/

namespace Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace StagedCertificate

private theorem transition_mask_cell_0016 :
    checkedNatRange transitionMaskCheck 256 16 = true := by
  rfl

private theorem transition_mask_cell_0017 :
    checkedNatRange transitionMaskCheck 272 16 = true := by
  rfl

private theorem transition_mask_cell_0018 :
    checkedNatRange transitionMaskCheck 288 16 = true := by
  rfl

private theorem transition_mask_cell_0019 :
    checkedNatRange transitionMaskCheck 304 16 = true := by
  rfl

private theorem transition_mask_cell_0020 :
    checkedNatRange transitionMaskCheck 320 16 = true := by
  rfl

private theorem transition_mask_cell_0021 :
    checkedNatRange transitionMaskCheck 336 16 = true := by
  rfl

private theorem transition_mask_cell_0022 :
    checkedNatRange transitionMaskCheck 352 16 = true := by
  rfl

private theorem transition_mask_cell_0023 :
    checkedNatRange transitionMaskCheck 368 16 = true := by
  rfl

private theorem transition_mask_cell_0024 :
    checkedNatRange transitionMaskCheck 384 16 = true := by
  rfl

private theorem transition_mask_cell_0025 :
    checkedNatRange transitionMaskCheck 400 16 = true := by
  rfl

private theorem transition_mask_cell_0026 :
    checkedNatRange transitionMaskCheck 416 16 = true := by
  rfl

private theorem transition_mask_cell_0027 :
    checkedNatRange transitionMaskCheck 432 16 = true := by
  rfl

private theorem transition_mask_cell_0028 :
    checkedNatRange transitionMaskCheck 448 16 = true := by
  rfl

private theorem transition_mask_cell_0029 :
    checkedNatRange transitionMaskCheck 464 16 = true := by
  rfl

private theorem transition_mask_cell_0030 :
    checkedNatRange transitionMaskCheck 480 16 = true := by
  rfl

private theorem transition_mask_cell_0031 :
    checkedNatRange transitionMaskCheck 496 16 = true := by
  rfl

theorem transition_mask_block_0001 :
    ∀ i : Fin 256, transitionMaskRow (256 + i.val) := by
  exact checkedRows_sound 256 256
    (checkedNatRange_append transitionMaskCheck 128 256 128
      (checkedNatRange_append transitionMaskCheck 64 256 64
      (checkedNatRange_append transitionMaskCheck 32 256 32
      (checkedNatRange_append transitionMaskCheck 16 256 16
      transition_mask_cell_0016
      transition_mask_cell_0017)
      (checkedNatRange_append transitionMaskCheck 16 288 16
      transition_mask_cell_0018
      transition_mask_cell_0019))
      (checkedNatRange_append transitionMaskCheck 32 320 32
      (checkedNatRange_append transitionMaskCheck 16 320 16
      transition_mask_cell_0020
      transition_mask_cell_0021)
      (checkedNatRange_append transitionMaskCheck 16 352 16
      transition_mask_cell_0022
      transition_mask_cell_0023)))
      (checkedNatRange_append transitionMaskCheck 64 384 64
      (checkedNatRange_append transitionMaskCheck 32 384 32
      (checkedNatRange_append transitionMaskCheck 16 384 16
      transition_mask_cell_0024
      transition_mask_cell_0025)
      (checkedNatRange_append transitionMaskCheck 16 416 16
      transition_mask_cell_0026
      transition_mask_cell_0027))
      (checkedNatRange_append transitionMaskCheck 32 448 32
      (checkedNatRange_append transitionMaskCheck 16 448 16
      transition_mask_cell_0028
      transition_mask_cell_0029)
      (checkedNatRange_append transitionMaskCheck 16 480 16
      transition_mask_cell_0030
      transition_mask_cell_0031))))
#check transition_mask_block_0001

#print axioms Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001.StagedCertificate.transition_mask_block_0001

end StagedCertificate

end Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
