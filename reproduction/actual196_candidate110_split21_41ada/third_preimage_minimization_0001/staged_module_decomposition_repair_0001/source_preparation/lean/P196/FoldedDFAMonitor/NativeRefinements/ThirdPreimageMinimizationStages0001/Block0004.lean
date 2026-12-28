import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Reflection

/-! Staged source decomposition of the exact saved Third certificate.
This module is uncompiled. It asserts no runtime or memory improvement. -/

namespace Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace StagedCertificate

private theorem transition_mask_cell_0064 :
    checkedNatRange transitionMaskCheck 1024 16 = true := by
  rfl

private theorem transition_mask_cell_0065 :
    checkedNatRange transitionMaskCheck 1040 16 = true := by
  rfl

private theorem transition_mask_cell_0066 :
    checkedNatRange transitionMaskCheck 1056 16 = true := by
  rfl

private theorem transition_mask_cell_0067 :
    checkedNatRange transitionMaskCheck 1072 16 = true := by
  rfl

private theorem transition_mask_cell_0068 :
    checkedNatRange transitionMaskCheck 1088 16 = true := by
  rfl

private theorem transition_mask_cell_0069 :
    checkedNatRange transitionMaskCheck 1104 16 = true := by
  rfl

private theorem transition_mask_cell_0070 :
    checkedNatRange transitionMaskCheck 1120 16 = true := by
  rfl

private theorem transition_mask_cell_0071 :
    checkedNatRange transitionMaskCheck 1136 16 = true := by
  rfl

private theorem transition_mask_cell_0072 :
    checkedNatRange transitionMaskCheck 1152 16 = true := by
  rfl

private theorem transition_mask_cell_0073 :
    checkedNatRange transitionMaskCheck 1168 16 = true := by
  rfl

private theorem transition_mask_cell_0074 :
    checkedNatRange transitionMaskCheck 1184 16 = true := by
  rfl

private theorem transition_mask_cell_0075 :
    checkedNatRange transitionMaskCheck 1200 16 = true := by
  rfl

private theorem transition_mask_cell_0076 :
    checkedNatRange transitionMaskCheck 1216 16 = true := by
  rfl

private theorem transition_mask_cell_0077 :
    checkedNatRange transitionMaskCheck 1232 16 = true := by
  rfl

private theorem transition_mask_cell_0078 :
    checkedNatRange transitionMaskCheck 1248 16 = true := by
  rfl

private theorem transition_mask_cell_0079 :
    checkedNatRange transitionMaskCheck 1264 16 = true := by
  rfl

theorem transition_mask_block_0004 :
    ∀ i : Fin 256, transitionMaskRow (1024 + i.val) := by
  exact checkedRows_sound 1024 256
    (checkedNatRange_append transitionMaskCheck 128 1024 128
      (checkedNatRange_append transitionMaskCheck 64 1024 64
      (checkedNatRange_append transitionMaskCheck 32 1024 32
      (checkedNatRange_append transitionMaskCheck 16 1024 16
      transition_mask_cell_0064
      transition_mask_cell_0065)
      (checkedNatRange_append transitionMaskCheck 16 1056 16
      transition_mask_cell_0066
      transition_mask_cell_0067))
      (checkedNatRange_append transitionMaskCheck 32 1088 32
      (checkedNatRange_append transitionMaskCheck 16 1088 16
      transition_mask_cell_0068
      transition_mask_cell_0069)
      (checkedNatRange_append transitionMaskCheck 16 1120 16
      transition_mask_cell_0070
      transition_mask_cell_0071)))
      (checkedNatRange_append transitionMaskCheck 64 1152 64
      (checkedNatRange_append transitionMaskCheck 32 1152 32
      (checkedNatRange_append transitionMaskCheck 16 1152 16
      transition_mask_cell_0072
      transition_mask_cell_0073)
      (checkedNatRange_append transitionMaskCheck 16 1184 16
      transition_mask_cell_0074
      transition_mask_cell_0075))
      (checkedNatRange_append transitionMaskCheck 32 1216 32
      (checkedNatRange_append transitionMaskCheck 16 1216 16
      transition_mask_cell_0076
      transition_mask_cell_0077)
      (checkedNatRange_append transitionMaskCheck 16 1248 16
      transition_mask_cell_0078
      transition_mask_cell_0079))))
#check transition_mask_block_0004

#print axioms Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001.StagedCertificate.transition_mask_block_0004

end StagedCertificate

end Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
