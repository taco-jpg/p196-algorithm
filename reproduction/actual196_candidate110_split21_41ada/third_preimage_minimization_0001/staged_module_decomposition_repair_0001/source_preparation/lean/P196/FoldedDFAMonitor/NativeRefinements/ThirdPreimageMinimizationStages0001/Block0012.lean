import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Reflection

/-! Staged source decomposition of the exact saved Third certificate.
This module is uncompiled. It asserts no runtime or memory improvement. -/

namespace Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace StagedCertificate

private theorem transition_mask_cell_0192 :
    checkedNatRange transitionMaskCheck 3072 16 = true := by
  rfl

private theorem transition_mask_cell_0193 :
    checkedNatRange transitionMaskCheck 3088 16 = true := by
  rfl

private theorem transition_mask_cell_0194 :
    checkedNatRange transitionMaskCheck 3104 16 = true := by
  rfl

private theorem transition_mask_cell_0195 :
    checkedNatRange transitionMaskCheck 3120 16 = true := by
  rfl

private theorem transition_mask_cell_0196 :
    checkedNatRange transitionMaskCheck 3136 16 = true := by
  rfl

private theorem transition_mask_cell_0197 :
    checkedNatRange transitionMaskCheck 3152 16 = true := by
  rfl

private theorem transition_mask_cell_0198 :
    checkedNatRange transitionMaskCheck 3168 16 = true := by
  rfl

private theorem transition_mask_cell_0199 :
    checkedNatRange transitionMaskCheck 3184 16 = true := by
  rfl

private theorem transition_mask_cell_0200 :
    checkedNatRange transitionMaskCheck 3200 16 = true := by
  rfl

private theorem transition_mask_cell_0201 :
    checkedNatRange transitionMaskCheck 3216 16 = true := by
  rfl

private theorem transition_mask_cell_0202 :
    checkedNatRange transitionMaskCheck 3232 16 = true := by
  rfl

private theorem transition_mask_cell_0203 :
    checkedNatRange transitionMaskCheck 3248 16 = true := by
  rfl

private theorem transition_mask_cell_0204 :
    checkedNatRange transitionMaskCheck 3264 16 = true := by
  rfl

private theorem transition_mask_cell_0205 :
    checkedNatRange transitionMaskCheck 3280 16 = true := by
  rfl

private theorem transition_mask_cell_0206 :
    checkedNatRange transitionMaskCheck 3296 16 = true := by
  rfl

private theorem transition_mask_cell_0207 :
    checkedNatRange transitionMaskCheck 3312 16 = true := by
  rfl

theorem transition_mask_block_0012 :
    ∀ i : Fin 256, transitionMaskRow (3072 + i.val) := by
  exact checkedRows_sound 3072 256
    (checkedNatRange_append transitionMaskCheck 128 3072 128
      (checkedNatRange_append transitionMaskCheck 64 3072 64
      (checkedNatRange_append transitionMaskCheck 32 3072 32
      (checkedNatRange_append transitionMaskCheck 16 3072 16
      transition_mask_cell_0192
      transition_mask_cell_0193)
      (checkedNatRange_append transitionMaskCheck 16 3104 16
      transition_mask_cell_0194
      transition_mask_cell_0195))
      (checkedNatRange_append transitionMaskCheck 32 3136 32
      (checkedNatRange_append transitionMaskCheck 16 3136 16
      transition_mask_cell_0196
      transition_mask_cell_0197)
      (checkedNatRange_append transitionMaskCheck 16 3168 16
      transition_mask_cell_0198
      transition_mask_cell_0199)))
      (checkedNatRange_append transitionMaskCheck 64 3200 64
      (checkedNatRange_append transitionMaskCheck 32 3200 32
      (checkedNatRange_append transitionMaskCheck 16 3200 16
      transition_mask_cell_0200
      transition_mask_cell_0201)
      (checkedNatRange_append transitionMaskCheck 16 3232 16
      transition_mask_cell_0202
      transition_mask_cell_0203))
      (checkedNatRange_append transitionMaskCheck 32 3264 32
      (checkedNatRange_append transitionMaskCheck 16 3264 16
      transition_mask_cell_0204
      transition_mask_cell_0205)
      (checkedNatRange_append transitionMaskCheck 16 3296 16
      transition_mask_cell_0206
      transition_mask_cell_0207))))
#check transition_mask_block_0012

#print axioms Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001.StagedCertificate.transition_mask_block_0012

end StagedCertificate

end Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
