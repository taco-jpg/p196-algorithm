import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Reflection

/-! Staged source decomposition of the exact saved Third certificate.
This module is uncompiled. It asserts no runtime or memory improvement. -/

namespace Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace StagedCertificate

private theorem transition_mask_cell_0448 :
    checkedNatRange transitionMaskCheck 7168 16 = true := by
  rfl

private theorem transition_mask_cell_0449 :
    checkedNatRange transitionMaskCheck 7184 16 = true := by
  rfl

private theorem transition_mask_cell_0450 :
    checkedNatRange transitionMaskCheck 7200 16 = true := by
  rfl

private theorem transition_mask_cell_0451 :
    checkedNatRange transitionMaskCheck 7216 16 = true := by
  rfl

private theorem transition_mask_cell_0452 :
    checkedNatRange transitionMaskCheck 7232 16 = true := by
  rfl

private theorem transition_mask_cell_0453 :
    checkedNatRange transitionMaskCheck 7248 16 = true := by
  rfl

private theorem transition_mask_cell_0454 :
    checkedNatRange transitionMaskCheck 7264 16 = true := by
  rfl

private theorem transition_mask_cell_0455 :
    checkedNatRange transitionMaskCheck 7280 16 = true := by
  rfl

private theorem transition_mask_cell_0456 :
    checkedNatRange transitionMaskCheck 7296 16 = true := by
  rfl

private theorem transition_mask_cell_0457 :
    checkedNatRange transitionMaskCheck 7312 16 = true := by
  rfl

private theorem transition_mask_cell_0458 :
    checkedNatRange transitionMaskCheck 7328 16 = true := by
  rfl

private theorem transition_mask_cell_0459 :
    checkedNatRange transitionMaskCheck 7344 16 = true := by
  rfl

private theorem transition_mask_cell_0460 :
    checkedNatRange transitionMaskCheck 7360 16 = true := by
  rfl

private theorem transition_mask_cell_0461 :
    checkedNatRange transitionMaskCheck 7376 16 = true := by
  rfl

private theorem transition_mask_cell_0462 :
    checkedNatRange transitionMaskCheck 7392 16 = true := by
  rfl

private theorem transition_mask_cell_0463 :
    checkedNatRange transitionMaskCheck 7408 16 = true := by
  rfl

theorem transition_mask_block_0028 :
    ∀ i : Fin 256, transitionMaskRow (7168 + i.val) := by
  exact checkedRows_sound 7168 256
    (checkedNatRange_append transitionMaskCheck 128 7168 128
      (checkedNatRange_append transitionMaskCheck 64 7168 64
      (checkedNatRange_append transitionMaskCheck 32 7168 32
      (checkedNatRange_append transitionMaskCheck 16 7168 16
      transition_mask_cell_0448
      transition_mask_cell_0449)
      (checkedNatRange_append transitionMaskCheck 16 7200 16
      transition_mask_cell_0450
      transition_mask_cell_0451))
      (checkedNatRange_append transitionMaskCheck 32 7232 32
      (checkedNatRange_append transitionMaskCheck 16 7232 16
      transition_mask_cell_0452
      transition_mask_cell_0453)
      (checkedNatRange_append transitionMaskCheck 16 7264 16
      transition_mask_cell_0454
      transition_mask_cell_0455)))
      (checkedNatRange_append transitionMaskCheck 64 7296 64
      (checkedNatRange_append transitionMaskCheck 32 7296 32
      (checkedNatRange_append transitionMaskCheck 16 7296 16
      transition_mask_cell_0456
      transition_mask_cell_0457)
      (checkedNatRange_append transitionMaskCheck 16 7328 16
      transition_mask_cell_0458
      transition_mask_cell_0459))
      (checkedNatRange_append transitionMaskCheck 32 7360 32
      (checkedNatRange_append transitionMaskCheck 16 7360 16
      transition_mask_cell_0460
      transition_mask_cell_0461)
      (checkedNatRange_append transitionMaskCheck 16 7392 16
      transition_mask_cell_0462
      transition_mask_cell_0463))))
#check transition_mask_block_0028

#print axioms Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001.StagedCertificate.transition_mask_block_0028

end StagedCertificate

end Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
