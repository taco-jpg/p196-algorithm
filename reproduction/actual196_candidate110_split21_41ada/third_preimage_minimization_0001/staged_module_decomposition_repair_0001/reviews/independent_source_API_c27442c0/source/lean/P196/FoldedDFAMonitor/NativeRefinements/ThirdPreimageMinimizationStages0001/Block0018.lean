import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Reflection

/-! Staged source decomposition of the exact saved Third certificate.
This module is uncompiled. It asserts no runtime or memory improvement. -/

namespace Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace StagedCertificate

private theorem transition_mask_cell_0288 :
    checkedNatRange transitionMaskCheck 4608 16 = true := by
  rfl

private theorem transition_mask_cell_0289 :
    checkedNatRange transitionMaskCheck 4624 16 = true := by
  rfl

private theorem transition_mask_cell_0290 :
    checkedNatRange transitionMaskCheck 4640 16 = true := by
  rfl

private theorem transition_mask_cell_0291 :
    checkedNatRange transitionMaskCheck 4656 16 = true := by
  rfl

private theorem transition_mask_cell_0292 :
    checkedNatRange transitionMaskCheck 4672 16 = true := by
  rfl

private theorem transition_mask_cell_0293 :
    checkedNatRange transitionMaskCheck 4688 16 = true := by
  rfl

private theorem transition_mask_cell_0294 :
    checkedNatRange transitionMaskCheck 4704 16 = true := by
  rfl

private theorem transition_mask_cell_0295 :
    checkedNatRange transitionMaskCheck 4720 16 = true := by
  rfl

private theorem transition_mask_cell_0296 :
    checkedNatRange transitionMaskCheck 4736 16 = true := by
  rfl

private theorem transition_mask_cell_0297 :
    checkedNatRange transitionMaskCheck 4752 16 = true := by
  rfl

private theorem transition_mask_cell_0298 :
    checkedNatRange transitionMaskCheck 4768 16 = true := by
  rfl

private theorem transition_mask_cell_0299 :
    checkedNatRange transitionMaskCheck 4784 16 = true := by
  rfl

private theorem transition_mask_cell_0300 :
    checkedNatRange transitionMaskCheck 4800 16 = true := by
  rfl

private theorem transition_mask_cell_0301 :
    checkedNatRange transitionMaskCheck 4816 16 = true := by
  rfl

private theorem transition_mask_cell_0302 :
    checkedNatRange transitionMaskCheck 4832 16 = true := by
  rfl

private theorem transition_mask_cell_0303 :
    checkedNatRange transitionMaskCheck 4848 16 = true := by
  rfl

theorem transition_mask_block_0018 :
    ∀ i : Fin 256, transitionMaskRow (4608 + i.val) := by
  exact checkedRows_sound 4608 256
    (checkedNatRange_append transitionMaskCheck 128 4608 128
      (checkedNatRange_append transitionMaskCheck 64 4608 64
      (checkedNatRange_append transitionMaskCheck 32 4608 32
      (checkedNatRange_append transitionMaskCheck 16 4608 16
      transition_mask_cell_0288
      transition_mask_cell_0289)
      (checkedNatRange_append transitionMaskCheck 16 4640 16
      transition_mask_cell_0290
      transition_mask_cell_0291))
      (checkedNatRange_append transitionMaskCheck 32 4672 32
      (checkedNatRange_append transitionMaskCheck 16 4672 16
      transition_mask_cell_0292
      transition_mask_cell_0293)
      (checkedNatRange_append transitionMaskCheck 16 4704 16
      transition_mask_cell_0294
      transition_mask_cell_0295)))
      (checkedNatRange_append transitionMaskCheck 64 4736 64
      (checkedNatRange_append transitionMaskCheck 32 4736 32
      (checkedNatRange_append transitionMaskCheck 16 4736 16
      transition_mask_cell_0296
      transition_mask_cell_0297)
      (checkedNatRange_append transitionMaskCheck 16 4768 16
      transition_mask_cell_0298
      transition_mask_cell_0299))
      (checkedNatRange_append transitionMaskCheck 32 4800 32
      (checkedNatRange_append transitionMaskCheck 16 4800 16
      transition_mask_cell_0300
      transition_mask_cell_0301)
      (checkedNatRange_append transitionMaskCheck 16 4832 16
      transition_mask_cell_0302
      transition_mask_cell_0303))))
#check transition_mask_block_0018

#print axioms Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001.StagedCertificate.transition_mask_block_0018

end StagedCertificate

end Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
