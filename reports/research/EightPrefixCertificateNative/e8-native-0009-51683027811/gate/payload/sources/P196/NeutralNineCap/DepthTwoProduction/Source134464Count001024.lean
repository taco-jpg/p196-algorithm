import P196.NeutralNineCap.EightBulkDepthTwoProduction

/-! Uncompiled bounded composite interval [134464,135488).
Each private decision covers at most 256 indices; joins add no new decision. -/
namespace NeutralNineCap.DepthTwoProduction.Source134464Count001024

open P196.PackedRankData
open NeutralNineCap.EightBulkDepthTwoProduction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 1000

private theorem checked_0 :
    rangeCheck sourceCheck 134464 256=true := by
  decide +kernel

private theorem checked_1 :
    rangeCheck sourceCheck 134720 256=true := by
  decide +kernel

private theorem checked_2 :
    rangeCheck sourceCheck 134976 256=true := by
  decide +kernel

private theorem checked_3 :
    rangeCheck sourceCheck 135232 256=true := by
  decide +kernel

private theorem left_half : ValidRange sourceCheck 134464 512 :=
  ValidRange.join sourceCheck 134464 256 256
    (rangeCheck_sound sourceCheck 134464 256 checked_0)
    (rangeCheck_sound sourceCheck 134720 256 checked_1)

private theorem right_half : ValidRange sourceCheck 134976 512 :=
  ValidRange.join sourceCheck 134976 256 256
    (rangeCheck_sound sourceCheck 134976 256 checked_2)
    (rangeCheck_sound sourceCheck 135232 256 checked_3)

theorem valid :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 134464 1024 :=
  ValidRange.join sourceCheck 134464 512 512
    left_half
    right_half

#print axioms valid
end NeutralNineCap.DepthTwoProduction.Source134464Count001024
