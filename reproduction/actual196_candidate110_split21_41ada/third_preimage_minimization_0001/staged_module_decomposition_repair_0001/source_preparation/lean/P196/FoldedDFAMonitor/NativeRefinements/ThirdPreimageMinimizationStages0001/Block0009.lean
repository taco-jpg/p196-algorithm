import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Reflection

/-! Staged source decomposition of the exact saved Third certificate.
This module is uncompiled. It asserts no runtime or memory improvement. -/

namespace Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace StagedCertificate

private theorem transition_mask_cell_0144 :
    checkedNatRange transitionMaskCheck 2304 16 = true := by
  rfl

private theorem transition_mask_cell_0145 :
    checkedNatRange transitionMaskCheck 2320 16 = true := by
  rfl

private theorem transition_mask_cell_0146 :
    checkedNatRange transitionMaskCheck 2336 16 = true := by
  rfl

private theorem transition_mask_cell_0147 :
    checkedNatRange transitionMaskCheck 2352 16 = true := by
  rfl

private theorem transition_mask_cell_0148 :
    checkedNatRange transitionMaskCheck 2368 16 = true := by
  rfl

private theorem transition_mask_cell_0149 :
    checkedNatRange transitionMaskCheck 2384 16 = true := by
  rfl

private theorem transition_mask_cell_0150 :
    checkedNatRange transitionMaskCheck 2400 16 = true := by
  rfl

private theorem transition_mask_cell_0151 :
    checkedNatRange transitionMaskCheck 2416 16 = true := by
  rfl

private theorem transition_mask_cell_0152 :
    checkedNatRange transitionMaskCheck 2432 16 = true := by
  rfl

private theorem transition_mask_cell_0153 :
    checkedNatRange transitionMaskCheck 2448 16 = true := by
  rfl

private theorem transition_mask_cell_0154 :
    checkedNatRange transitionMaskCheck 2464 16 = true := by
  rfl

private theorem transition_mask_cell_0155 :
    checkedNatRange transitionMaskCheck 2480 16 = true := by
  rfl

private theorem transition_mask_cell_0156 :
    checkedNatRange transitionMaskCheck 2496 16 = true := by
  rfl

private theorem transition_mask_cell_0157 :
    checkedNatRange transitionMaskCheck 2512 16 = true := by
  rfl

private theorem transition_mask_cell_0158 :
    checkedNatRange transitionMaskCheck 2528 16 = true := by
  rfl

private theorem transition_mask_cell_0159 :
    checkedNatRange transitionMaskCheck 2544 16 = true := by
  rfl

theorem transition_mask_block_0009 :
    ∀ i : Fin 256, transitionMaskRow (2304 + i.val) := by
  exact checkedRows_sound 2304 256
    (checkedNatRange_append transitionMaskCheck 128 2304 128
      (checkedNatRange_append transitionMaskCheck 64 2304 64
      (checkedNatRange_append transitionMaskCheck 32 2304 32
      (checkedNatRange_append transitionMaskCheck 16 2304 16
      transition_mask_cell_0144
      transition_mask_cell_0145)
      (checkedNatRange_append transitionMaskCheck 16 2336 16
      transition_mask_cell_0146
      transition_mask_cell_0147))
      (checkedNatRange_append transitionMaskCheck 32 2368 32
      (checkedNatRange_append transitionMaskCheck 16 2368 16
      transition_mask_cell_0148
      transition_mask_cell_0149)
      (checkedNatRange_append transitionMaskCheck 16 2400 16
      transition_mask_cell_0150
      transition_mask_cell_0151)))
      (checkedNatRange_append transitionMaskCheck 64 2432 64
      (checkedNatRange_append transitionMaskCheck 32 2432 32
      (checkedNatRange_append transitionMaskCheck 16 2432 16
      transition_mask_cell_0152
      transition_mask_cell_0153)
      (checkedNatRange_append transitionMaskCheck 16 2464 16
      transition_mask_cell_0154
      transition_mask_cell_0155))
      (checkedNatRange_append transitionMaskCheck 32 2496 32
      (checkedNatRange_append transitionMaskCheck 16 2496 16
      transition_mask_cell_0156
      transition_mask_cell_0157)
      (checkedNatRange_append transitionMaskCheck 16 2528 16
      transition_mask_cell_0158
      transition_mask_cell_0159))))
#check transition_mask_block_0009

#print axioms Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001.StagedCertificate.transition_mask_block_0009

end StagedCertificate

end Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
