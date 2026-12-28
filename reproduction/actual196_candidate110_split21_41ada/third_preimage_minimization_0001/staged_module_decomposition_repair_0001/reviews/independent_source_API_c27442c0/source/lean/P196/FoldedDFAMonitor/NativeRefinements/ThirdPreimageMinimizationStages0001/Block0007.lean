import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Reflection

/-! Staged source decomposition of the exact saved Third certificate.
This module is uncompiled. It asserts no runtime or memory improvement. -/

namespace Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace StagedCertificate

private theorem transition_mask_cell_0112 :
    checkedNatRange transitionMaskCheck 1792 16 = true := by
  rfl

private theorem transition_mask_cell_0113 :
    checkedNatRange transitionMaskCheck 1808 16 = true := by
  rfl

private theorem transition_mask_cell_0114 :
    checkedNatRange transitionMaskCheck 1824 16 = true := by
  rfl

private theorem transition_mask_cell_0115 :
    checkedNatRange transitionMaskCheck 1840 16 = true := by
  rfl

private theorem transition_mask_cell_0116 :
    checkedNatRange transitionMaskCheck 1856 16 = true := by
  rfl

private theorem transition_mask_cell_0117 :
    checkedNatRange transitionMaskCheck 1872 16 = true := by
  rfl

private theorem transition_mask_cell_0118 :
    checkedNatRange transitionMaskCheck 1888 16 = true := by
  rfl

private theorem transition_mask_cell_0119 :
    checkedNatRange transitionMaskCheck 1904 16 = true := by
  rfl

private theorem transition_mask_cell_0120 :
    checkedNatRange transitionMaskCheck 1920 16 = true := by
  rfl

private theorem transition_mask_cell_0121 :
    checkedNatRange transitionMaskCheck 1936 16 = true := by
  rfl

private theorem transition_mask_cell_0122 :
    checkedNatRange transitionMaskCheck 1952 16 = true := by
  rfl

private theorem transition_mask_cell_0123 :
    checkedNatRange transitionMaskCheck 1968 16 = true := by
  rfl

private theorem transition_mask_cell_0124 :
    checkedNatRange transitionMaskCheck 1984 16 = true := by
  rfl

private theorem transition_mask_cell_0125 :
    checkedNatRange transitionMaskCheck 2000 16 = true := by
  rfl

private theorem transition_mask_cell_0126 :
    checkedNatRange transitionMaskCheck 2016 16 = true := by
  rfl

private theorem transition_mask_cell_0127 :
    checkedNatRange transitionMaskCheck 2032 16 = true := by
  rfl

theorem transition_mask_block_0007 :
    ∀ i : Fin 256, transitionMaskRow (1792 + i.val) := by
  exact checkedRows_sound 1792 256
    (checkedNatRange_append transitionMaskCheck 128 1792 128
      (checkedNatRange_append transitionMaskCheck 64 1792 64
      (checkedNatRange_append transitionMaskCheck 32 1792 32
      (checkedNatRange_append transitionMaskCheck 16 1792 16
      transition_mask_cell_0112
      transition_mask_cell_0113)
      (checkedNatRange_append transitionMaskCheck 16 1824 16
      transition_mask_cell_0114
      transition_mask_cell_0115))
      (checkedNatRange_append transitionMaskCheck 32 1856 32
      (checkedNatRange_append transitionMaskCheck 16 1856 16
      transition_mask_cell_0116
      transition_mask_cell_0117)
      (checkedNatRange_append transitionMaskCheck 16 1888 16
      transition_mask_cell_0118
      transition_mask_cell_0119)))
      (checkedNatRange_append transitionMaskCheck 64 1920 64
      (checkedNatRange_append transitionMaskCheck 32 1920 32
      (checkedNatRange_append transitionMaskCheck 16 1920 16
      transition_mask_cell_0120
      transition_mask_cell_0121)
      (checkedNatRange_append transitionMaskCheck 16 1952 16
      transition_mask_cell_0122
      transition_mask_cell_0123))
      (checkedNatRange_append transitionMaskCheck 32 1984 32
      (checkedNatRange_append transitionMaskCheck 16 1984 16
      transition_mask_cell_0124
      transition_mask_cell_0125)
      (checkedNatRange_append transitionMaskCheck 16 2016 16
      transition_mask_cell_0126
      transition_mask_cell_0127))))
#check transition_mask_block_0007

#print axioms Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001.StagedCertificate.transition_mask_block_0007

end StagedCertificate

end Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
