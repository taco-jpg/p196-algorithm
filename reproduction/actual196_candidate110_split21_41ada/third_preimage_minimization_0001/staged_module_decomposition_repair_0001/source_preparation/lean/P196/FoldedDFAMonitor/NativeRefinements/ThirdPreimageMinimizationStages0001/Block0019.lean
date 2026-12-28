import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Reflection

/-! Staged source decomposition of the exact saved Third certificate.
This module is uncompiled. It asserts no runtime or memory improvement. -/

namespace Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace StagedCertificate

private theorem transition_mask_cell_0304 :
    checkedNatRange transitionMaskCheck 4864 16 = true := by
  rfl

private theorem transition_mask_cell_0305 :
    checkedNatRange transitionMaskCheck 4880 16 = true := by
  rfl

private theorem transition_mask_cell_0306 :
    checkedNatRange transitionMaskCheck 4896 16 = true := by
  rfl

private theorem transition_mask_cell_0307 :
    checkedNatRange transitionMaskCheck 4912 16 = true := by
  rfl

private theorem transition_mask_cell_0308 :
    checkedNatRange transitionMaskCheck 4928 16 = true := by
  rfl

private theorem transition_mask_cell_0309 :
    checkedNatRange transitionMaskCheck 4944 16 = true := by
  rfl

private theorem transition_mask_cell_0310 :
    checkedNatRange transitionMaskCheck 4960 16 = true := by
  rfl

private theorem transition_mask_cell_0311 :
    checkedNatRange transitionMaskCheck 4976 16 = true := by
  rfl

private theorem transition_mask_cell_0312 :
    checkedNatRange transitionMaskCheck 4992 16 = true := by
  rfl

private theorem transition_mask_cell_0313 :
    checkedNatRange transitionMaskCheck 5008 16 = true := by
  rfl

private theorem transition_mask_cell_0314 :
    checkedNatRange transitionMaskCheck 5024 16 = true := by
  rfl

private theorem transition_mask_cell_0315 :
    checkedNatRange transitionMaskCheck 5040 16 = true := by
  rfl

private theorem transition_mask_cell_0316 :
    checkedNatRange transitionMaskCheck 5056 16 = true := by
  rfl

private theorem transition_mask_cell_0317 :
    checkedNatRange transitionMaskCheck 5072 16 = true := by
  rfl

private theorem transition_mask_cell_0318 :
    checkedNatRange transitionMaskCheck 5088 16 = true := by
  rfl

private theorem transition_mask_cell_0319 :
    checkedNatRange transitionMaskCheck 5104 16 = true := by
  rfl

theorem transition_mask_block_0019 :
    ∀ i : Fin 256, transitionMaskRow (4864 + i.val) := by
  exact checkedRows_sound 4864 256
    (checkedNatRange_append transitionMaskCheck 128 4864 128
      (checkedNatRange_append transitionMaskCheck 64 4864 64
      (checkedNatRange_append transitionMaskCheck 32 4864 32
      (checkedNatRange_append transitionMaskCheck 16 4864 16
      transition_mask_cell_0304
      transition_mask_cell_0305)
      (checkedNatRange_append transitionMaskCheck 16 4896 16
      transition_mask_cell_0306
      transition_mask_cell_0307))
      (checkedNatRange_append transitionMaskCheck 32 4928 32
      (checkedNatRange_append transitionMaskCheck 16 4928 16
      transition_mask_cell_0308
      transition_mask_cell_0309)
      (checkedNatRange_append transitionMaskCheck 16 4960 16
      transition_mask_cell_0310
      transition_mask_cell_0311)))
      (checkedNatRange_append transitionMaskCheck 64 4992 64
      (checkedNatRange_append transitionMaskCheck 32 4992 32
      (checkedNatRange_append transitionMaskCheck 16 4992 16
      transition_mask_cell_0312
      transition_mask_cell_0313)
      (checkedNatRange_append transitionMaskCheck 16 5024 16
      transition_mask_cell_0314
      transition_mask_cell_0315))
      (checkedNatRange_append transitionMaskCheck 32 5056 32
      (checkedNatRange_append transitionMaskCheck 16 5056 16
      transition_mask_cell_0316
      transition_mask_cell_0317)
      (checkedNatRange_append transitionMaskCheck 16 5088 16
      transition_mask_cell_0318
      transition_mask_cell_0319))))
#check transition_mask_block_0019

#print axioms Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001.StagedCertificate.transition_mask_block_0019

end StagedCertificate

end Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
