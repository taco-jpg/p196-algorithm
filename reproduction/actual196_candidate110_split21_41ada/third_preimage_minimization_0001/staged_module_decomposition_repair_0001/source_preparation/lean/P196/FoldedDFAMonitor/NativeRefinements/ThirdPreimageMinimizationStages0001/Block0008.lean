import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Reflection

/-! Staged source decomposition of the exact saved Third certificate.
This module is uncompiled. It asserts no runtime or memory improvement. -/

namespace Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace StagedCertificate

private theorem transition_mask_cell_0128 :
    checkedNatRange transitionMaskCheck 2048 16 = true := by
  rfl

private theorem transition_mask_cell_0129 :
    checkedNatRange transitionMaskCheck 2064 16 = true := by
  rfl

private theorem transition_mask_cell_0130 :
    checkedNatRange transitionMaskCheck 2080 16 = true := by
  rfl

private theorem transition_mask_cell_0131 :
    checkedNatRange transitionMaskCheck 2096 16 = true := by
  rfl

private theorem transition_mask_cell_0132 :
    checkedNatRange transitionMaskCheck 2112 16 = true := by
  rfl

private theorem transition_mask_cell_0133 :
    checkedNatRange transitionMaskCheck 2128 16 = true := by
  rfl

private theorem transition_mask_cell_0134 :
    checkedNatRange transitionMaskCheck 2144 16 = true := by
  rfl

private theorem transition_mask_cell_0135 :
    checkedNatRange transitionMaskCheck 2160 16 = true := by
  rfl

private theorem transition_mask_cell_0136 :
    checkedNatRange transitionMaskCheck 2176 16 = true := by
  rfl

private theorem transition_mask_cell_0137 :
    checkedNatRange transitionMaskCheck 2192 16 = true := by
  rfl

private theorem transition_mask_cell_0138 :
    checkedNatRange transitionMaskCheck 2208 16 = true := by
  rfl

private theorem transition_mask_cell_0139 :
    checkedNatRange transitionMaskCheck 2224 16 = true := by
  rfl

private theorem transition_mask_cell_0140 :
    checkedNatRange transitionMaskCheck 2240 16 = true := by
  rfl

private theorem transition_mask_cell_0141 :
    checkedNatRange transitionMaskCheck 2256 16 = true := by
  rfl

private theorem transition_mask_cell_0142 :
    checkedNatRange transitionMaskCheck 2272 16 = true := by
  rfl

private theorem transition_mask_cell_0143 :
    checkedNatRange transitionMaskCheck 2288 16 = true := by
  rfl

theorem transition_mask_block_0008 :
    ∀ i : Fin 256, transitionMaskRow (2048 + i.val) := by
  exact checkedRows_sound 2048 256
    (checkedNatRange_append transitionMaskCheck 128 2048 128
      (checkedNatRange_append transitionMaskCheck 64 2048 64
      (checkedNatRange_append transitionMaskCheck 32 2048 32
      (checkedNatRange_append transitionMaskCheck 16 2048 16
      transition_mask_cell_0128
      transition_mask_cell_0129)
      (checkedNatRange_append transitionMaskCheck 16 2080 16
      transition_mask_cell_0130
      transition_mask_cell_0131))
      (checkedNatRange_append transitionMaskCheck 32 2112 32
      (checkedNatRange_append transitionMaskCheck 16 2112 16
      transition_mask_cell_0132
      transition_mask_cell_0133)
      (checkedNatRange_append transitionMaskCheck 16 2144 16
      transition_mask_cell_0134
      transition_mask_cell_0135)))
      (checkedNatRange_append transitionMaskCheck 64 2176 64
      (checkedNatRange_append transitionMaskCheck 32 2176 32
      (checkedNatRange_append transitionMaskCheck 16 2176 16
      transition_mask_cell_0136
      transition_mask_cell_0137)
      (checkedNatRange_append transitionMaskCheck 16 2208 16
      transition_mask_cell_0138
      transition_mask_cell_0139))
      (checkedNatRange_append transitionMaskCheck 32 2240 32
      (checkedNatRange_append transitionMaskCheck 16 2240 16
      transition_mask_cell_0140
      transition_mask_cell_0141)
      (checkedNatRange_append transitionMaskCheck 16 2272 16
      transition_mask_cell_0142
      transition_mask_cell_0143))))
#check transition_mask_block_0008

#print axioms Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001.StagedCertificate.transition_mask_block_0008

end StagedCertificate

end Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
