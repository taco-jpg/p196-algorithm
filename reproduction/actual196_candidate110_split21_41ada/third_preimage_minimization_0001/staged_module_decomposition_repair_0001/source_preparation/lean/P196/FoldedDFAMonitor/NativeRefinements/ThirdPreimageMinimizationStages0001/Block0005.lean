import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Reflection

/-! Staged source decomposition of the exact saved Third certificate.
This module is uncompiled. It asserts no runtime or memory improvement. -/

namespace Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace StagedCertificate

private theorem transition_mask_cell_0080 :
    checkedNatRange transitionMaskCheck 1280 16 = true := by
  rfl

private theorem transition_mask_cell_0081 :
    checkedNatRange transitionMaskCheck 1296 16 = true := by
  rfl

private theorem transition_mask_cell_0082 :
    checkedNatRange transitionMaskCheck 1312 16 = true := by
  rfl

private theorem transition_mask_cell_0083 :
    checkedNatRange transitionMaskCheck 1328 16 = true := by
  rfl

private theorem transition_mask_cell_0084 :
    checkedNatRange transitionMaskCheck 1344 16 = true := by
  rfl

private theorem transition_mask_cell_0085 :
    checkedNatRange transitionMaskCheck 1360 16 = true := by
  rfl

private theorem transition_mask_cell_0086 :
    checkedNatRange transitionMaskCheck 1376 16 = true := by
  rfl

private theorem transition_mask_cell_0087 :
    checkedNatRange transitionMaskCheck 1392 16 = true := by
  rfl

private theorem transition_mask_cell_0088 :
    checkedNatRange transitionMaskCheck 1408 16 = true := by
  rfl

private theorem transition_mask_cell_0089 :
    checkedNatRange transitionMaskCheck 1424 16 = true := by
  rfl

private theorem transition_mask_cell_0090 :
    checkedNatRange transitionMaskCheck 1440 16 = true := by
  rfl

private theorem transition_mask_cell_0091 :
    checkedNatRange transitionMaskCheck 1456 16 = true := by
  rfl

private theorem transition_mask_cell_0092 :
    checkedNatRange transitionMaskCheck 1472 16 = true := by
  rfl

private theorem transition_mask_cell_0093 :
    checkedNatRange transitionMaskCheck 1488 16 = true := by
  rfl

private theorem transition_mask_cell_0094 :
    checkedNatRange transitionMaskCheck 1504 16 = true := by
  rfl

private theorem transition_mask_cell_0095 :
    checkedNatRange transitionMaskCheck 1520 16 = true := by
  rfl

theorem transition_mask_block_0005 :
    ∀ i : Fin 256, transitionMaskRow (1280 + i.val) := by
  exact checkedRows_sound 1280 256
    (checkedNatRange_append transitionMaskCheck 128 1280 128
      (checkedNatRange_append transitionMaskCheck 64 1280 64
      (checkedNatRange_append transitionMaskCheck 32 1280 32
      (checkedNatRange_append transitionMaskCheck 16 1280 16
      transition_mask_cell_0080
      transition_mask_cell_0081)
      (checkedNatRange_append transitionMaskCheck 16 1312 16
      transition_mask_cell_0082
      transition_mask_cell_0083))
      (checkedNatRange_append transitionMaskCheck 32 1344 32
      (checkedNatRange_append transitionMaskCheck 16 1344 16
      transition_mask_cell_0084
      transition_mask_cell_0085)
      (checkedNatRange_append transitionMaskCheck 16 1376 16
      transition_mask_cell_0086
      transition_mask_cell_0087)))
      (checkedNatRange_append transitionMaskCheck 64 1408 64
      (checkedNatRange_append transitionMaskCheck 32 1408 32
      (checkedNatRange_append transitionMaskCheck 16 1408 16
      transition_mask_cell_0088
      transition_mask_cell_0089)
      (checkedNatRange_append transitionMaskCheck 16 1440 16
      transition_mask_cell_0090
      transition_mask_cell_0091))
      (checkedNatRange_append transitionMaskCheck 32 1472 32
      (checkedNatRange_append transitionMaskCheck 16 1472 16
      transition_mask_cell_0092
      transition_mask_cell_0093)
      (checkedNatRange_append transitionMaskCheck 16 1504 16
      transition_mask_cell_0094
      transition_mask_cell_0095))))
#check transition_mask_block_0005

#print axioms Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001.StagedCertificate.transition_mask_block_0005

end StagedCertificate

end Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
