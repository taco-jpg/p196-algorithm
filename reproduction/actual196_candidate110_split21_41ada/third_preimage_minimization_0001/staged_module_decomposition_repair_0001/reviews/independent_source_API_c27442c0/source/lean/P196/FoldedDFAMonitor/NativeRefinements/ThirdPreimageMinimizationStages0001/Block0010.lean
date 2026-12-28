import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Reflection

/-! Staged source decomposition of the exact saved Third certificate.
This module is uncompiled. It asserts no runtime or memory improvement. -/

namespace Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace StagedCertificate

private theorem transition_mask_cell_0160 :
    checkedNatRange transitionMaskCheck 2560 16 = true := by
  rfl

private theorem transition_mask_cell_0161 :
    checkedNatRange transitionMaskCheck 2576 16 = true := by
  rfl

private theorem transition_mask_cell_0162 :
    checkedNatRange transitionMaskCheck 2592 16 = true := by
  rfl

private theorem transition_mask_cell_0163 :
    checkedNatRange transitionMaskCheck 2608 16 = true := by
  rfl

private theorem transition_mask_cell_0164 :
    checkedNatRange transitionMaskCheck 2624 16 = true := by
  rfl

private theorem transition_mask_cell_0165 :
    checkedNatRange transitionMaskCheck 2640 16 = true := by
  rfl

private theorem transition_mask_cell_0166 :
    checkedNatRange transitionMaskCheck 2656 16 = true := by
  rfl

private theorem transition_mask_cell_0167 :
    checkedNatRange transitionMaskCheck 2672 16 = true := by
  rfl

private theorem transition_mask_cell_0168 :
    checkedNatRange transitionMaskCheck 2688 16 = true := by
  rfl

private theorem transition_mask_cell_0169 :
    checkedNatRange transitionMaskCheck 2704 16 = true := by
  rfl

private theorem transition_mask_cell_0170 :
    checkedNatRange transitionMaskCheck 2720 16 = true := by
  rfl

private theorem transition_mask_cell_0171 :
    checkedNatRange transitionMaskCheck 2736 16 = true := by
  rfl

private theorem transition_mask_cell_0172 :
    checkedNatRange transitionMaskCheck 2752 16 = true := by
  rfl

private theorem transition_mask_cell_0173 :
    checkedNatRange transitionMaskCheck 2768 16 = true := by
  rfl

private theorem transition_mask_cell_0174 :
    checkedNatRange transitionMaskCheck 2784 16 = true := by
  rfl

private theorem transition_mask_cell_0175 :
    checkedNatRange transitionMaskCheck 2800 16 = true := by
  rfl

theorem transition_mask_block_0010 :
    ∀ i : Fin 256, transitionMaskRow (2560 + i.val) := by
  exact checkedRows_sound 2560 256
    (checkedNatRange_append transitionMaskCheck 128 2560 128
      (checkedNatRange_append transitionMaskCheck 64 2560 64
      (checkedNatRange_append transitionMaskCheck 32 2560 32
      (checkedNatRange_append transitionMaskCheck 16 2560 16
      transition_mask_cell_0160
      transition_mask_cell_0161)
      (checkedNatRange_append transitionMaskCheck 16 2592 16
      transition_mask_cell_0162
      transition_mask_cell_0163))
      (checkedNatRange_append transitionMaskCheck 32 2624 32
      (checkedNatRange_append transitionMaskCheck 16 2624 16
      transition_mask_cell_0164
      transition_mask_cell_0165)
      (checkedNatRange_append transitionMaskCheck 16 2656 16
      transition_mask_cell_0166
      transition_mask_cell_0167)))
      (checkedNatRange_append transitionMaskCheck 64 2688 64
      (checkedNatRange_append transitionMaskCheck 32 2688 32
      (checkedNatRange_append transitionMaskCheck 16 2688 16
      transition_mask_cell_0168
      transition_mask_cell_0169)
      (checkedNatRange_append transitionMaskCheck 16 2720 16
      transition_mask_cell_0170
      transition_mask_cell_0171))
      (checkedNatRange_append transitionMaskCheck 32 2752 32
      (checkedNatRange_append transitionMaskCheck 16 2752 16
      transition_mask_cell_0172
      transition_mask_cell_0173)
      (checkedNatRange_append transitionMaskCheck 16 2784 16
      transition_mask_cell_0174
      transition_mask_cell_0175))))
#check transition_mask_block_0010

#print axioms Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001.StagedCertificate.transition_mask_block_0010

end StagedCertificate

end Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
