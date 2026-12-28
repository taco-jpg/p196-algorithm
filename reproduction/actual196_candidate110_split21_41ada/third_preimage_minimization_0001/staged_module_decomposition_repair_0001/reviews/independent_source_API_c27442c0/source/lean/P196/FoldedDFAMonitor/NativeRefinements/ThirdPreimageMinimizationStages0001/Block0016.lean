import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Reflection

/-! Staged source decomposition of the exact saved Third certificate.
This module is uncompiled. It asserts no runtime or memory improvement. -/

namespace Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace StagedCertificate

private theorem transition_mask_cell_0256 :
    checkedNatRange transitionMaskCheck 4096 16 = true := by
  rfl

private theorem transition_mask_cell_0257 :
    checkedNatRange transitionMaskCheck 4112 16 = true := by
  rfl

private theorem transition_mask_cell_0258 :
    checkedNatRange transitionMaskCheck 4128 16 = true := by
  rfl

private theorem transition_mask_cell_0259 :
    checkedNatRange transitionMaskCheck 4144 16 = true := by
  rfl

private theorem transition_mask_cell_0260 :
    checkedNatRange transitionMaskCheck 4160 16 = true := by
  rfl

private theorem transition_mask_cell_0261 :
    checkedNatRange transitionMaskCheck 4176 16 = true := by
  rfl

private theorem transition_mask_cell_0262 :
    checkedNatRange transitionMaskCheck 4192 16 = true := by
  rfl

private theorem transition_mask_cell_0263 :
    checkedNatRange transitionMaskCheck 4208 16 = true := by
  rfl

private theorem transition_mask_cell_0264 :
    checkedNatRange transitionMaskCheck 4224 16 = true := by
  rfl

private theorem transition_mask_cell_0265 :
    checkedNatRange transitionMaskCheck 4240 16 = true := by
  rfl

private theorem transition_mask_cell_0266 :
    checkedNatRange transitionMaskCheck 4256 16 = true := by
  rfl

private theorem transition_mask_cell_0267 :
    checkedNatRange transitionMaskCheck 4272 16 = true := by
  rfl

private theorem transition_mask_cell_0268 :
    checkedNatRange transitionMaskCheck 4288 16 = true := by
  rfl

private theorem transition_mask_cell_0269 :
    checkedNatRange transitionMaskCheck 4304 16 = true := by
  rfl

private theorem transition_mask_cell_0270 :
    checkedNatRange transitionMaskCheck 4320 16 = true := by
  rfl

private theorem transition_mask_cell_0271 :
    checkedNatRange transitionMaskCheck 4336 16 = true := by
  rfl

theorem transition_mask_block_0016 :
    ∀ i : Fin 256, transitionMaskRow (4096 + i.val) := by
  exact checkedRows_sound 4096 256
    (checkedNatRange_append transitionMaskCheck 128 4096 128
      (checkedNatRange_append transitionMaskCheck 64 4096 64
      (checkedNatRange_append transitionMaskCheck 32 4096 32
      (checkedNatRange_append transitionMaskCheck 16 4096 16
      transition_mask_cell_0256
      transition_mask_cell_0257)
      (checkedNatRange_append transitionMaskCheck 16 4128 16
      transition_mask_cell_0258
      transition_mask_cell_0259))
      (checkedNatRange_append transitionMaskCheck 32 4160 32
      (checkedNatRange_append transitionMaskCheck 16 4160 16
      transition_mask_cell_0260
      transition_mask_cell_0261)
      (checkedNatRange_append transitionMaskCheck 16 4192 16
      transition_mask_cell_0262
      transition_mask_cell_0263)))
      (checkedNatRange_append transitionMaskCheck 64 4224 64
      (checkedNatRange_append transitionMaskCheck 32 4224 32
      (checkedNatRange_append transitionMaskCheck 16 4224 16
      transition_mask_cell_0264
      transition_mask_cell_0265)
      (checkedNatRange_append transitionMaskCheck 16 4256 16
      transition_mask_cell_0266
      transition_mask_cell_0267))
      (checkedNatRange_append transitionMaskCheck 32 4288 32
      (checkedNatRange_append transitionMaskCheck 16 4288 16
      transition_mask_cell_0268
      transition_mask_cell_0269)
      (checkedNatRange_append transitionMaskCheck 16 4320 16
      transition_mask_cell_0270
      transition_mask_cell_0271))))
#check transition_mask_block_0016

#print axioms Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001.StagedCertificate.transition_mask_block_0016

end StagedCertificate

end Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
