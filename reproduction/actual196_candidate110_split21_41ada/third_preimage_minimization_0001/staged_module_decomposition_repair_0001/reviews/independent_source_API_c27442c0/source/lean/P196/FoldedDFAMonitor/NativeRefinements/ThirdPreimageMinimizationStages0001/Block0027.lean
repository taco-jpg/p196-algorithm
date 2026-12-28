import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Reflection

/-! Staged source decomposition of the exact saved Third certificate.
This module is uncompiled. It asserts no runtime or memory improvement. -/

namespace Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace StagedCertificate

private theorem transition_mask_cell_0432 :
    checkedNatRange transitionMaskCheck 6912 16 = true := by
  rfl

private theorem transition_mask_cell_0433 :
    checkedNatRange transitionMaskCheck 6928 16 = true := by
  rfl

private theorem transition_mask_cell_0434 :
    checkedNatRange transitionMaskCheck 6944 16 = true := by
  rfl

private theorem transition_mask_cell_0435 :
    checkedNatRange transitionMaskCheck 6960 16 = true := by
  rfl

private theorem transition_mask_cell_0436 :
    checkedNatRange transitionMaskCheck 6976 16 = true := by
  rfl

private theorem transition_mask_cell_0437 :
    checkedNatRange transitionMaskCheck 6992 16 = true := by
  rfl

private theorem transition_mask_cell_0438 :
    checkedNatRange transitionMaskCheck 7008 16 = true := by
  rfl

private theorem transition_mask_cell_0439 :
    checkedNatRange transitionMaskCheck 7024 16 = true := by
  rfl

private theorem transition_mask_cell_0440 :
    checkedNatRange transitionMaskCheck 7040 16 = true := by
  rfl

private theorem transition_mask_cell_0441 :
    checkedNatRange transitionMaskCheck 7056 16 = true := by
  rfl

private theorem transition_mask_cell_0442 :
    checkedNatRange transitionMaskCheck 7072 16 = true := by
  rfl

private theorem transition_mask_cell_0443 :
    checkedNatRange transitionMaskCheck 7088 16 = true := by
  rfl

private theorem transition_mask_cell_0444 :
    checkedNatRange transitionMaskCheck 7104 16 = true := by
  rfl

private theorem transition_mask_cell_0445 :
    checkedNatRange transitionMaskCheck 7120 16 = true := by
  rfl

private theorem transition_mask_cell_0446 :
    checkedNatRange transitionMaskCheck 7136 16 = true := by
  rfl

private theorem transition_mask_cell_0447 :
    checkedNatRange transitionMaskCheck 7152 16 = true := by
  rfl

theorem transition_mask_block_0027 :
    ∀ i : Fin 256, transitionMaskRow (6912 + i.val) := by
  exact checkedRows_sound 6912 256
    (checkedNatRange_append transitionMaskCheck 128 6912 128
      (checkedNatRange_append transitionMaskCheck 64 6912 64
      (checkedNatRange_append transitionMaskCheck 32 6912 32
      (checkedNatRange_append transitionMaskCheck 16 6912 16
      transition_mask_cell_0432
      transition_mask_cell_0433)
      (checkedNatRange_append transitionMaskCheck 16 6944 16
      transition_mask_cell_0434
      transition_mask_cell_0435))
      (checkedNatRange_append transitionMaskCheck 32 6976 32
      (checkedNatRange_append transitionMaskCheck 16 6976 16
      transition_mask_cell_0436
      transition_mask_cell_0437)
      (checkedNatRange_append transitionMaskCheck 16 7008 16
      transition_mask_cell_0438
      transition_mask_cell_0439)))
      (checkedNatRange_append transitionMaskCheck 64 7040 64
      (checkedNatRange_append transitionMaskCheck 32 7040 32
      (checkedNatRange_append transitionMaskCheck 16 7040 16
      transition_mask_cell_0440
      transition_mask_cell_0441)
      (checkedNatRange_append transitionMaskCheck 16 7072 16
      transition_mask_cell_0442
      transition_mask_cell_0443))
      (checkedNatRange_append transitionMaskCheck 32 7104 32
      (checkedNatRange_append transitionMaskCheck 16 7104 16
      transition_mask_cell_0444
      transition_mask_cell_0445)
      (checkedNatRange_append transitionMaskCheck 16 7136 16
      transition_mask_cell_0446
      transition_mask_cell_0447))))
#check transition_mask_block_0027

#print axioms Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001.StagedCertificate.transition_mask_block_0027

end StagedCertificate

end Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
