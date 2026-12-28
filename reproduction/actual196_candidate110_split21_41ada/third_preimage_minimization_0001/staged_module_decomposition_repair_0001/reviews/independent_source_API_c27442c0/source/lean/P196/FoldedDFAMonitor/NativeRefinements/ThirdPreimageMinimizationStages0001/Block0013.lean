import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Reflection

/-! Staged source decomposition of the exact saved Third certificate.
This module is uncompiled. It asserts no runtime or memory improvement. -/

namespace Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace StagedCertificate

private theorem transition_mask_cell_0208 :
    checkedNatRange transitionMaskCheck 3328 16 = true := by
  rfl

private theorem transition_mask_cell_0209 :
    checkedNatRange transitionMaskCheck 3344 16 = true := by
  rfl

private theorem transition_mask_cell_0210 :
    checkedNatRange transitionMaskCheck 3360 16 = true := by
  rfl

private theorem transition_mask_cell_0211 :
    checkedNatRange transitionMaskCheck 3376 16 = true := by
  rfl

private theorem transition_mask_cell_0212 :
    checkedNatRange transitionMaskCheck 3392 16 = true := by
  rfl

private theorem transition_mask_cell_0213 :
    checkedNatRange transitionMaskCheck 3408 16 = true := by
  rfl

private theorem transition_mask_cell_0214 :
    checkedNatRange transitionMaskCheck 3424 16 = true := by
  rfl

private theorem transition_mask_cell_0215 :
    checkedNatRange transitionMaskCheck 3440 16 = true := by
  rfl

private theorem transition_mask_cell_0216 :
    checkedNatRange transitionMaskCheck 3456 16 = true := by
  rfl

private theorem transition_mask_cell_0217 :
    checkedNatRange transitionMaskCheck 3472 16 = true := by
  rfl

private theorem transition_mask_cell_0218 :
    checkedNatRange transitionMaskCheck 3488 16 = true := by
  rfl

private theorem transition_mask_cell_0219 :
    checkedNatRange transitionMaskCheck 3504 16 = true := by
  rfl

private theorem transition_mask_cell_0220 :
    checkedNatRange transitionMaskCheck 3520 16 = true := by
  rfl

private theorem transition_mask_cell_0221 :
    checkedNatRange transitionMaskCheck 3536 16 = true := by
  rfl

private theorem transition_mask_cell_0222 :
    checkedNatRange transitionMaskCheck 3552 16 = true := by
  rfl

private theorem transition_mask_cell_0223 :
    checkedNatRange transitionMaskCheck 3568 16 = true := by
  rfl

theorem transition_mask_block_0013 :
    ∀ i : Fin 256, transitionMaskRow (3328 + i.val) := by
  exact checkedRows_sound 3328 256
    (checkedNatRange_append transitionMaskCheck 128 3328 128
      (checkedNatRange_append transitionMaskCheck 64 3328 64
      (checkedNatRange_append transitionMaskCheck 32 3328 32
      (checkedNatRange_append transitionMaskCheck 16 3328 16
      transition_mask_cell_0208
      transition_mask_cell_0209)
      (checkedNatRange_append transitionMaskCheck 16 3360 16
      transition_mask_cell_0210
      transition_mask_cell_0211))
      (checkedNatRange_append transitionMaskCheck 32 3392 32
      (checkedNatRange_append transitionMaskCheck 16 3392 16
      transition_mask_cell_0212
      transition_mask_cell_0213)
      (checkedNatRange_append transitionMaskCheck 16 3424 16
      transition_mask_cell_0214
      transition_mask_cell_0215)))
      (checkedNatRange_append transitionMaskCheck 64 3456 64
      (checkedNatRange_append transitionMaskCheck 32 3456 32
      (checkedNatRange_append transitionMaskCheck 16 3456 16
      transition_mask_cell_0216
      transition_mask_cell_0217)
      (checkedNatRange_append transitionMaskCheck 16 3488 16
      transition_mask_cell_0218
      transition_mask_cell_0219))
      (checkedNatRange_append transitionMaskCheck 32 3520 32
      (checkedNatRange_append transitionMaskCheck 16 3520 16
      transition_mask_cell_0220
      transition_mask_cell_0221)
      (checkedNatRange_append transitionMaskCheck 16 3552 16
      transition_mask_cell_0222
      transition_mask_cell_0223))))
#check transition_mask_block_0013

#print axioms Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001.StagedCertificate.transition_mask_block_0013

end StagedCertificate

end Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
