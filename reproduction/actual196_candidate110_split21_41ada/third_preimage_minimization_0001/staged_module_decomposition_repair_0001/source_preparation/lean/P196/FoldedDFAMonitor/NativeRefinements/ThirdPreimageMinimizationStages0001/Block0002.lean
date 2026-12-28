import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Reflection

/-! Staged source decomposition of the exact saved Third certificate.
This module is uncompiled. It asserts no runtime or memory improvement. -/

namespace Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace StagedCertificate

private theorem transition_mask_cell_0032 :
    checkedNatRange transitionMaskCheck 512 16 = true := by
  rfl

private theorem transition_mask_cell_0033 :
    checkedNatRange transitionMaskCheck 528 16 = true := by
  rfl

private theorem transition_mask_cell_0034 :
    checkedNatRange transitionMaskCheck 544 16 = true := by
  rfl

private theorem transition_mask_cell_0035 :
    checkedNatRange transitionMaskCheck 560 16 = true := by
  rfl

private theorem transition_mask_cell_0036 :
    checkedNatRange transitionMaskCheck 576 16 = true := by
  rfl

private theorem transition_mask_cell_0037 :
    checkedNatRange transitionMaskCheck 592 16 = true := by
  rfl

private theorem transition_mask_cell_0038 :
    checkedNatRange transitionMaskCheck 608 16 = true := by
  rfl

private theorem transition_mask_cell_0039 :
    checkedNatRange transitionMaskCheck 624 16 = true := by
  rfl

private theorem transition_mask_cell_0040 :
    checkedNatRange transitionMaskCheck 640 16 = true := by
  rfl

private theorem transition_mask_cell_0041 :
    checkedNatRange transitionMaskCheck 656 16 = true := by
  rfl

private theorem transition_mask_cell_0042 :
    checkedNatRange transitionMaskCheck 672 16 = true := by
  rfl

private theorem transition_mask_cell_0043 :
    checkedNatRange transitionMaskCheck 688 16 = true := by
  rfl

private theorem transition_mask_cell_0044 :
    checkedNatRange transitionMaskCheck 704 16 = true := by
  rfl

private theorem transition_mask_cell_0045 :
    checkedNatRange transitionMaskCheck 720 16 = true := by
  rfl

private theorem transition_mask_cell_0046 :
    checkedNatRange transitionMaskCheck 736 16 = true := by
  rfl

private theorem transition_mask_cell_0047 :
    checkedNatRange transitionMaskCheck 752 16 = true := by
  rfl

theorem transition_mask_block_0002 :
    ∀ i : Fin 256, transitionMaskRow (512 + i.val) := by
  exact checkedRows_sound 512 256
    (checkedNatRange_append transitionMaskCheck 128 512 128
      (checkedNatRange_append transitionMaskCheck 64 512 64
      (checkedNatRange_append transitionMaskCheck 32 512 32
      (checkedNatRange_append transitionMaskCheck 16 512 16
      transition_mask_cell_0032
      transition_mask_cell_0033)
      (checkedNatRange_append transitionMaskCheck 16 544 16
      transition_mask_cell_0034
      transition_mask_cell_0035))
      (checkedNatRange_append transitionMaskCheck 32 576 32
      (checkedNatRange_append transitionMaskCheck 16 576 16
      transition_mask_cell_0036
      transition_mask_cell_0037)
      (checkedNatRange_append transitionMaskCheck 16 608 16
      transition_mask_cell_0038
      transition_mask_cell_0039)))
      (checkedNatRange_append transitionMaskCheck 64 640 64
      (checkedNatRange_append transitionMaskCheck 32 640 32
      (checkedNatRange_append transitionMaskCheck 16 640 16
      transition_mask_cell_0040
      transition_mask_cell_0041)
      (checkedNatRange_append transitionMaskCheck 16 672 16
      transition_mask_cell_0042
      transition_mask_cell_0043))
      (checkedNatRange_append transitionMaskCheck 32 704 32
      (checkedNatRange_append transitionMaskCheck 16 704 16
      transition_mask_cell_0044
      transition_mask_cell_0045)
      (checkedNatRange_append transitionMaskCheck 16 736 16
      transition_mask_cell_0046
      transition_mask_cell_0047))))
#check transition_mask_block_0002

#print axioms Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001.StagedCertificate.transition_mask_block_0002

end StagedCertificate

end Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
