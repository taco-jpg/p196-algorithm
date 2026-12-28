import P196.FoldedDFAMonitor.NativeRefinements.ThirdPreimageMinimizationStages0001.Reflection

/-! Staged source decomposition of the exact saved Third certificate.
This module is uncompiled. It asserts no runtime or memory improvement. -/

namespace Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace StagedCertificate

private theorem transition_mask_cell_0000 :
    checkedNatRange transitionMaskCheck 0 16 = true := by
  rfl

private theorem transition_mask_cell_0001 :
    checkedNatRange transitionMaskCheck 16 16 = true := by
  rfl

private theorem transition_mask_cell_0002 :
    checkedNatRange transitionMaskCheck 32 16 = true := by
  rfl

private theorem transition_mask_cell_0003 :
    checkedNatRange transitionMaskCheck 48 16 = true := by
  rfl

private theorem transition_mask_cell_0004 :
    checkedNatRange transitionMaskCheck 64 16 = true := by
  rfl

private theorem transition_mask_cell_0005 :
    checkedNatRange transitionMaskCheck 80 16 = true := by
  rfl

private theorem transition_mask_cell_0006 :
    checkedNatRange transitionMaskCheck 96 16 = true := by
  rfl

private theorem transition_mask_cell_0007 :
    checkedNatRange transitionMaskCheck 112 16 = true := by
  rfl

private theorem transition_mask_cell_0008 :
    checkedNatRange transitionMaskCheck 128 16 = true := by
  rfl

private theorem transition_mask_cell_0009 :
    checkedNatRange transitionMaskCheck 144 16 = true := by
  rfl

private theorem transition_mask_cell_0010 :
    checkedNatRange transitionMaskCheck 160 16 = true := by
  rfl

private theorem transition_mask_cell_0011 :
    checkedNatRange transitionMaskCheck 176 16 = true := by
  rfl

private theorem transition_mask_cell_0012 :
    checkedNatRange transitionMaskCheck 192 16 = true := by
  rfl

private theorem transition_mask_cell_0013 :
    checkedNatRange transitionMaskCheck 208 16 = true := by
  rfl

private theorem transition_mask_cell_0014 :
    checkedNatRange transitionMaskCheck 224 16 = true := by
  rfl

private theorem transition_mask_cell_0015 :
    checkedNatRange transitionMaskCheck 240 16 = true := by
  rfl

theorem transition_mask_block_0000 :
    ∀ i : Fin 256, transitionMaskRow (0 + i.val) := by
  exact checkedRows_sound 0 256
    (checkedNatRange_append transitionMaskCheck 128 0 128
      (checkedNatRange_append transitionMaskCheck 64 0 64
      (checkedNatRange_append transitionMaskCheck 32 0 32
      (checkedNatRange_append transitionMaskCheck 16 0 16
      transition_mask_cell_0000
      transition_mask_cell_0001)
      (checkedNatRange_append transitionMaskCheck 16 32 16
      transition_mask_cell_0002
      transition_mask_cell_0003))
      (checkedNatRange_append transitionMaskCheck 32 64 32
      (checkedNatRange_append transitionMaskCheck 16 64 16
      transition_mask_cell_0004
      transition_mask_cell_0005)
      (checkedNatRange_append transitionMaskCheck 16 96 16
      transition_mask_cell_0006
      transition_mask_cell_0007)))
      (checkedNatRange_append transitionMaskCheck 64 128 64
      (checkedNatRange_append transitionMaskCheck 32 128 32
      (checkedNatRange_append transitionMaskCheck 16 128 16
      transition_mask_cell_0008
      transition_mask_cell_0009)
      (checkedNatRange_append transitionMaskCheck 16 160 16
      transition_mask_cell_0010
      transition_mask_cell_0011))
      (checkedNatRange_append transitionMaskCheck 32 192 32
      (checkedNatRange_append transitionMaskCheck 16 192 16
      transition_mask_cell_0012
      transition_mask_cell_0013)
      (checkedNatRange_append transitionMaskCheck 16 224 16
      transition_mask_cell_0014
      transition_mask_cell_0015))))
#check transition_mask_block_0000

#print axioms Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001.StagedCertificate.transition_mask_block_0000

end StagedCertificate

end Agent104.DFASafety.NativeRefinements.ThirdPreimageMinimization0001
