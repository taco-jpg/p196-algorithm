import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Reflection

/-! Staged source decomposition of the exact saved Third certificate.
This module is uncompiled. It asserts no runtime or memory improvement. -/

namespace Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace StagedCertificate

private theorem transition_mask_cell_0048 :
    checkedNatRange transitionMaskCheck 768 16 = true := by
  rfl

private theorem transition_mask_cell_0049 :
    checkedNatRange transitionMaskCheck 784 16 = true := by
  rfl

private theorem transition_mask_cell_0050 :
    checkedNatRange transitionMaskCheck 800 16 = true := by
  rfl

private theorem transition_mask_cell_0051 :
    checkedNatRange transitionMaskCheck 816 16 = true := by
  rfl

private theorem transition_mask_cell_0052 :
    checkedNatRange transitionMaskCheck 832 16 = true := by
  rfl

private theorem transition_mask_cell_0053 :
    checkedNatRange transitionMaskCheck 848 16 = true := by
  rfl

private theorem transition_mask_cell_0054 :
    checkedNatRange transitionMaskCheck 864 16 = true := by
  rfl

private theorem transition_mask_cell_0055 :
    checkedNatRange transitionMaskCheck 880 16 = true := by
  rfl

private theorem transition_mask_cell_0056 :
    checkedNatRange transitionMaskCheck 896 16 = true := by
  rfl

private theorem transition_mask_cell_0057 :
    checkedNatRange transitionMaskCheck 912 16 = true := by
  rfl

private theorem transition_mask_cell_0058 :
    checkedNatRange transitionMaskCheck 928 16 = true := by
  rfl

private theorem transition_mask_cell_0059 :
    checkedNatRange transitionMaskCheck 944 16 = true := by
  rfl

private theorem transition_mask_cell_0060 :
    checkedNatRange transitionMaskCheck 960 16 = true := by
  rfl

private theorem transition_mask_cell_0061 :
    checkedNatRange transitionMaskCheck 976 16 = true := by
  rfl

private theorem transition_mask_cell_0062 :
    checkedNatRange transitionMaskCheck 992 16 = true := by
  rfl

private theorem transition_mask_cell_0063 :
    checkedNatRange transitionMaskCheck 1008 16 = true := by
  rfl

theorem transition_mask_block_0003 :
    ∀ i : Fin 256, transitionMaskRow (768 + i.val) := by
  exact checkedRows_sound 768 256
    (checkedNatRange_append transitionMaskCheck 128 768 128
      (checkedNatRange_append transitionMaskCheck 64 768 64
      (checkedNatRange_append transitionMaskCheck 32 768 32
      (checkedNatRange_append transitionMaskCheck 16 768 16
      transition_mask_cell_0048
      transition_mask_cell_0049)
      (checkedNatRange_append transitionMaskCheck 16 800 16
      transition_mask_cell_0050
      transition_mask_cell_0051))
      (checkedNatRange_append transitionMaskCheck 32 832 32
      (checkedNatRange_append transitionMaskCheck 16 832 16
      transition_mask_cell_0052
      transition_mask_cell_0053)
      (checkedNatRange_append transitionMaskCheck 16 864 16
      transition_mask_cell_0054
      transition_mask_cell_0055)))
      (checkedNatRange_append transitionMaskCheck 64 896 64
      (checkedNatRange_append transitionMaskCheck 32 896 32
      (checkedNatRange_append transitionMaskCheck 16 896 16
      transition_mask_cell_0056
      transition_mask_cell_0057)
      (checkedNatRange_append transitionMaskCheck 16 928 16
      transition_mask_cell_0058
      transition_mask_cell_0059))
      (checkedNatRange_append transitionMaskCheck 32 960 32
      (checkedNatRange_append transitionMaskCheck 16 960 16
      transition_mask_cell_0060
      transition_mask_cell_0061)
      (checkedNatRange_append transitionMaskCheck 16 992 16
      transition_mask_cell_0062
      transition_mask_cell_0063))))
#check transition_mask_block_0003

#print axioms Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001.StagedCertificate.transition_mask_block_0003

end StagedCertificate

end Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
