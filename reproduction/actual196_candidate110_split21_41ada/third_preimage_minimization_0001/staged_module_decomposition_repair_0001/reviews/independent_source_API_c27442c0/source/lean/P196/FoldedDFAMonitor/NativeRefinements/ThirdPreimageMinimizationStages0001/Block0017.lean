import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Reflection

/-! Staged source decomposition of the exact saved Third certificate.
This module is uncompiled. It asserts no runtime or memory improvement. -/

namespace Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace StagedCertificate

private theorem transition_mask_cell_0272 :
    checkedNatRange transitionMaskCheck 4352 16 = true := by
  rfl

private theorem transition_mask_cell_0273 :
    checkedNatRange transitionMaskCheck 4368 16 = true := by
  rfl

private theorem transition_mask_cell_0274 :
    checkedNatRange transitionMaskCheck 4384 16 = true := by
  rfl

private theorem transition_mask_cell_0275 :
    checkedNatRange transitionMaskCheck 4400 16 = true := by
  rfl

private theorem transition_mask_cell_0276 :
    checkedNatRange transitionMaskCheck 4416 16 = true := by
  rfl

private theorem transition_mask_cell_0277 :
    checkedNatRange transitionMaskCheck 4432 16 = true := by
  rfl

private theorem transition_mask_cell_0278 :
    checkedNatRange transitionMaskCheck 4448 16 = true := by
  rfl

private theorem transition_mask_cell_0279 :
    checkedNatRange transitionMaskCheck 4464 16 = true := by
  rfl

private theorem transition_mask_cell_0280 :
    checkedNatRange transitionMaskCheck 4480 16 = true := by
  rfl

private theorem transition_mask_cell_0281 :
    checkedNatRange transitionMaskCheck 4496 16 = true := by
  rfl

private theorem transition_mask_cell_0282 :
    checkedNatRange transitionMaskCheck 4512 16 = true := by
  rfl

private theorem transition_mask_cell_0283 :
    checkedNatRange transitionMaskCheck 4528 16 = true := by
  rfl

private theorem transition_mask_cell_0284 :
    checkedNatRange transitionMaskCheck 4544 16 = true := by
  rfl

private theorem transition_mask_cell_0285 :
    checkedNatRange transitionMaskCheck 4560 16 = true := by
  rfl

private theorem transition_mask_cell_0286 :
    checkedNatRange transitionMaskCheck 4576 16 = true := by
  rfl

private theorem transition_mask_cell_0287 :
    checkedNatRange transitionMaskCheck 4592 16 = true := by
  rfl

theorem transition_mask_block_0017 :
    ∀ i : Fin 256, transitionMaskRow (4352 + i.val) := by
  exact checkedRows_sound 4352 256
    (checkedNatRange_append transitionMaskCheck 128 4352 128
      (checkedNatRange_append transitionMaskCheck 64 4352 64
      (checkedNatRange_append transitionMaskCheck 32 4352 32
      (checkedNatRange_append transitionMaskCheck 16 4352 16
      transition_mask_cell_0272
      transition_mask_cell_0273)
      (checkedNatRange_append transitionMaskCheck 16 4384 16
      transition_mask_cell_0274
      transition_mask_cell_0275))
      (checkedNatRange_append transitionMaskCheck 32 4416 32
      (checkedNatRange_append transitionMaskCheck 16 4416 16
      transition_mask_cell_0276
      transition_mask_cell_0277)
      (checkedNatRange_append transitionMaskCheck 16 4448 16
      transition_mask_cell_0278
      transition_mask_cell_0279)))
      (checkedNatRange_append transitionMaskCheck 64 4480 64
      (checkedNatRange_append transitionMaskCheck 32 4480 32
      (checkedNatRange_append transitionMaskCheck 16 4480 16
      transition_mask_cell_0280
      transition_mask_cell_0281)
      (checkedNatRange_append transitionMaskCheck 16 4512 16
      transition_mask_cell_0282
      transition_mask_cell_0283))
      (checkedNatRange_append transitionMaskCheck 32 4544 32
      (checkedNatRange_append transitionMaskCheck 16 4544 16
      transition_mask_cell_0284
      transition_mask_cell_0285)
      (checkedNatRange_append transitionMaskCheck 16 4576 16
      transition_mask_cell_0286
      transition_mask_cell_0287))))
#check transition_mask_block_0017

#print axioms Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001.StagedCertificate.transition_mask_block_0017

end StagedCertificate

end Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
