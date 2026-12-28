import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Reflection

/-! Staged source decomposition of the exact saved Third certificate.
This module is uncompiled. It asserts no runtime or memory improvement. -/

namespace Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace StagedCertificate

private theorem transition_mask_cell_0240 :
    checkedNatRange transitionMaskCheck 3840 16 = true := by
  rfl

private theorem transition_mask_cell_0241 :
    checkedNatRange transitionMaskCheck 3856 16 = true := by
  rfl

private theorem transition_mask_cell_0242 :
    checkedNatRange transitionMaskCheck 3872 16 = true := by
  rfl

private theorem transition_mask_cell_0243 :
    checkedNatRange transitionMaskCheck 3888 16 = true := by
  rfl

private theorem transition_mask_cell_0244 :
    checkedNatRange transitionMaskCheck 3904 16 = true := by
  rfl

private theorem transition_mask_cell_0245 :
    checkedNatRange transitionMaskCheck 3920 16 = true := by
  rfl

private theorem transition_mask_cell_0246 :
    checkedNatRange transitionMaskCheck 3936 16 = true := by
  rfl

private theorem transition_mask_cell_0247 :
    checkedNatRange transitionMaskCheck 3952 16 = true := by
  rfl

private theorem transition_mask_cell_0248 :
    checkedNatRange transitionMaskCheck 3968 16 = true := by
  rfl

private theorem transition_mask_cell_0249 :
    checkedNatRange transitionMaskCheck 3984 16 = true := by
  rfl

private theorem transition_mask_cell_0250 :
    checkedNatRange transitionMaskCheck 4000 16 = true := by
  rfl

private theorem transition_mask_cell_0251 :
    checkedNatRange transitionMaskCheck 4016 16 = true := by
  rfl

private theorem transition_mask_cell_0252 :
    checkedNatRange transitionMaskCheck 4032 16 = true := by
  rfl

private theorem transition_mask_cell_0253 :
    checkedNatRange transitionMaskCheck 4048 16 = true := by
  rfl

private theorem transition_mask_cell_0254 :
    checkedNatRange transitionMaskCheck 4064 16 = true := by
  rfl

private theorem transition_mask_cell_0255 :
    checkedNatRange transitionMaskCheck 4080 16 = true := by
  rfl

theorem transition_mask_block_0015 :
    ∀ i : Fin 256, transitionMaskRow (3840 + i.val) := by
  exact checkedRows_sound 3840 256
    (checkedNatRange_append transitionMaskCheck 128 3840 128
      (checkedNatRange_append transitionMaskCheck 64 3840 64
      (checkedNatRange_append transitionMaskCheck 32 3840 32
      (checkedNatRange_append transitionMaskCheck 16 3840 16
      transition_mask_cell_0240
      transition_mask_cell_0241)
      (checkedNatRange_append transitionMaskCheck 16 3872 16
      transition_mask_cell_0242
      transition_mask_cell_0243))
      (checkedNatRange_append transitionMaskCheck 32 3904 32
      (checkedNatRange_append transitionMaskCheck 16 3904 16
      transition_mask_cell_0244
      transition_mask_cell_0245)
      (checkedNatRange_append transitionMaskCheck 16 3936 16
      transition_mask_cell_0246
      transition_mask_cell_0247)))
      (checkedNatRange_append transitionMaskCheck 64 3968 64
      (checkedNatRange_append transitionMaskCheck 32 3968 32
      (checkedNatRange_append transitionMaskCheck 16 3968 16
      transition_mask_cell_0248
      transition_mask_cell_0249)
      (checkedNatRange_append transitionMaskCheck 16 4000 16
      transition_mask_cell_0250
      transition_mask_cell_0251))
      (checkedNatRange_append transitionMaskCheck 32 4032 32
      (checkedNatRange_append transitionMaskCheck 16 4032 16
      transition_mask_cell_0252
      transition_mask_cell_0253)
      (checkedNatRange_append transitionMaskCheck 16 4064 16
      transition_mask_cell_0254
      transition_mask_cell_0255))))
#check transition_mask_block_0015

#print axioms Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001.StagedCertificate.transition_mask_block_0015

end StagedCertificate

end Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
