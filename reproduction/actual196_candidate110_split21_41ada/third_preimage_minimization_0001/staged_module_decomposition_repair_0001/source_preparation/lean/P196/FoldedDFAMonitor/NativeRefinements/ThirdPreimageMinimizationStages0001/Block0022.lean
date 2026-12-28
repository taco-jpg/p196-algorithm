import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Reflection

/-! Staged source decomposition of the exact saved Third certificate.
This module is uncompiled. It asserts no runtime or memory improvement. -/

namespace Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace StagedCertificate

private theorem transition_mask_cell_0352 :
    checkedNatRange transitionMaskCheck 5632 16 = true := by
  rfl

private theorem transition_mask_cell_0353 :
    checkedNatRange transitionMaskCheck 5648 16 = true := by
  rfl

private theorem transition_mask_cell_0354 :
    checkedNatRange transitionMaskCheck 5664 16 = true := by
  rfl

private theorem transition_mask_cell_0355 :
    checkedNatRange transitionMaskCheck 5680 16 = true := by
  rfl

private theorem transition_mask_cell_0356 :
    checkedNatRange transitionMaskCheck 5696 16 = true := by
  rfl

private theorem transition_mask_cell_0357 :
    checkedNatRange transitionMaskCheck 5712 16 = true := by
  rfl

private theorem transition_mask_cell_0358 :
    checkedNatRange transitionMaskCheck 5728 16 = true := by
  rfl

private theorem transition_mask_cell_0359 :
    checkedNatRange transitionMaskCheck 5744 16 = true := by
  rfl

private theorem transition_mask_cell_0360 :
    checkedNatRange transitionMaskCheck 5760 16 = true := by
  rfl

private theorem transition_mask_cell_0361 :
    checkedNatRange transitionMaskCheck 5776 16 = true := by
  rfl

private theorem transition_mask_cell_0362 :
    checkedNatRange transitionMaskCheck 5792 16 = true := by
  rfl

private theorem transition_mask_cell_0363 :
    checkedNatRange transitionMaskCheck 5808 16 = true := by
  rfl

private theorem transition_mask_cell_0364 :
    checkedNatRange transitionMaskCheck 5824 16 = true := by
  rfl

private theorem transition_mask_cell_0365 :
    checkedNatRange transitionMaskCheck 5840 16 = true := by
  rfl

private theorem transition_mask_cell_0366 :
    checkedNatRange transitionMaskCheck 5856 16 = true := by
  rfl

private theorem transition_mask_cell_0367 :
    checkedNatRange transitionMaskCheck 5872 16 = true := by
  rfl

theorem transition_mask_block_0022 :
    ∀ i : Fin 256, transitionMaskRow (5632 + i.val) := by
  exact checkedRows_sound 5632 256
    (checkedNatRange_append transitionMaskCheck 128 5632 128
      (checkedNatRange_append transitionMaskCheck 64 5632 64
      (checkedNatRange_append transitionMaskCheck 32 5632 32
      (checkedNatRange_append transitionMaskCheck 16 5632 16
      transition_mask_cell_0352
      transition_mask_cell_0353)
      (checkedNatRange_append transitionMaskCheck 16 5664 16
      transition_mask_cell_0354
      transition_mask_cell_0355))
      (checkedNatRange_append transitionMaskCheck 32 5696 32
      (checkedNatRange_append transitionMaskCheck 16 5696 16
      transition_mask_cell_0356
      transition_mask_cell_0357)
      (checkedNatRange_append transitionMaskCheck 16 5728 16
      transition_mask_cell_0358
      transition_mask_cell_0359)))
      (checkedNatRange_append transitionMaskCheck 64 5760 64
      (checkedNatRange_append transitionMaskCheck 32 5760 32
      (checkedNatRange_append transitionMaskCheck 16 5760 16
      transition_mask_cell_0360
      transition_mask_cell_0361)
      (checkedNatRange_append transitionMaskCheck 16 5792 16
      transition_mask_cell_0362
      transition_mask_cell_0363))
      (checkedNatRange_append transitionMaskCheck 32 5824 32
      (checkedNatRange_append transitionMaskCheck 16 5824 16
      transition_mask_cell_0364
      transition_mask_cell_0365)
      (checkedNatRange_append transitionMaskCheck 16 5856 16
      transition_mask_cell_0366
      transition_mask_cell_0367))))
#check transition_mask_block_0022

#print axioms Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001.StagedCertificate.transition_mask_block_0022

end StagedCertificate

end Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
