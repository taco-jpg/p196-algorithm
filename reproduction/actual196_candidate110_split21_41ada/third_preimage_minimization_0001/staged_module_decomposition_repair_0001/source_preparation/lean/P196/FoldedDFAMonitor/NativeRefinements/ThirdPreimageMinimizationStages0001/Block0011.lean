import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Reflection

/-! Staged source decomposition of the exact saved Third certificate.
This module is uncompiled. It asserts no runtime or memory improvement. -/

namespace Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace StagedCertificate

private theorem transition_mask_cell_0176 :
    checkedNatRange transitionMaskCheck 2816 16 = true := by
  rfl

private theorem transition_mask_cell_0177 :
    checkedNatRange transitionMaskCheck 2832 16 = true := by
  rfl

private theorem transition_mask_cell_0178 :
    checkedNatRange transitionMaskCheck 2848 16 = true := by
  rfl

private theorem transition_mask_cell_0179 :
    checkedNatRange transitionMaskCheck 2864 16 = true := by
  rfl

private theorem transition_mask_cell_0180 :
    checkedNatRange transitionMaskCheck 2880 16 = true := by
  rfl

private theorem transition_mask_cell_0181 :
    checkedNatRange transitionMaskCheck 2896 16 = true := by
  rfl

private theorem transition_mask_cell_0182 :
    checkedNatRange transitionMaskCheck 2912 16 = true := by
  rfl

private theorem transition_mask_cell_0183 :
    checkedNatRange transitionMaskCheck 2928 16 = true := by
  rfl

private theorem transition_mask_cell_0184 :
    checkedNatRange transitionMaskCheck 2944 16 = true := by
  rfl

private theorem transition_mask_cell_0185 :
    checkedNatRange transitionMaskCheck 2960 16 = true := by
  rfl

private theorem transition_mask_cell_0186 :
    checkedNatRange transitionMaskCheck 2976 16 = true := by
  rfl

private theorem transition_mask_cell_0187 :
    checkedNatRange transitionMaskCheck 2992 16 = true := by
  rfl

private theorem transition_mask_cell_0188 :
    checkedNatRange transitionMaskCheck 3008 16 = true := by
  rfl

private theorem transition_mask_cell_0189 :
    checkedNatRange transitionMaskCheck 3024 16 = true := by
  rfl

private theorem transition_mask_cell_0190 :
    checkedNatRange transitionMaskCheck 3040 16 = true := by
  rfl

private theorem transition_mask_cell_0191 :
    checkedNatRange transitionMaskCheck 3056 16 = true := by
  rfl

theorem transition_mask_block_0011 :
    ∀ i : Fin 256, transitionMaskRow (2816 + i.val) := by
  exact checkedRows_sound 2816 256
    (checkedNatRange_append transitionMaskCheck 128 2816 128
      (checkedNatRange_append transitionMaskCheck 64 2816 64
      (checkedNatRange_append transitionMaskCheck 32 2816 32
      (checkedNatRange_append transitionMaskCheck 16 2816 16
      transition_mask_cell_0176
      transition_mask_cell_0177)
      (checkedNatRange_append transitionMaskCheck 16 2848 16
      transition_mask_cell_0178
      transition_mask_cell_0179))
      (checkedNatRange_append transitionMaskCheck 32 2880 32
      (checkedNatRange_append transitionMaskCheck 16 2880 16
      transition_mask_cell_0180
      transition_mask_cell_0181)
      (checkedNatRange_append transitionMaskCheck 16 2912 16
      transition_mask_cell_0182
      transition_mask_cell_0183)))
      (checkedNatRange_append transitionMaskCheck 64 2944 64
      (checkedNatRange_append transitionMaskCheck 32 2944 32
      (checkedNatRange_append transitionMaskCheck 16 2944 16
      transition_mask_cell_0184
      transition_mask_cell_0185)
      (checkedNatRange_append transitionMaskCheck 16 2976 16
      transition_mask_cell_0186
      transition_mask_cell_0187))
      (checkedNatRange_append transitionMaskCheck 32 3008 32
      (checkedNatRange_append transitionMaskCheck 16 3008 16
      transition_mask_cell_0188
      transition_mask_cell_0189)
      (checkedNatRange_append transitionMaskCheck 16 3040 16
      transition_mask_cell_0190
      transition_mask_cell_0191))))
#check transition_mask_block_0011

#print axioms Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001.StagedCertificate.transition_mask_block_0011

end StagedCertificate

end Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
