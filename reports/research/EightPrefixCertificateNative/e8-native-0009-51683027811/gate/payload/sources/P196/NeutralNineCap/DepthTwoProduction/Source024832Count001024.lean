import P196.NeutralNineCap.EightBulkDepthTwoProduction

/-! Uncompiled bounded composite interval [24832,25856).
Each private decision covers at most 256 indices; joins add no new decision. -/
namespace NeutralNineCap.DepthTwoProduction.Source024832Count001024

open P196.PackedRankData
open NeutralNineCap.EightBulkDepthTwoProduction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 1000

private theorem checked_0 :
    rangeCheck sourceCheck 24832 256=true := by
  decide +kernel

private theorem checked_1 :
    rangeCheck sourceCheck 25088 256=true := by
  decide +kernel

private theorem checked_2 :
    rangeCheck sourceCheck 25344 256=true := by
  decide +kernel

private theorem checked_3 :
    rangeCheck sourceCheck 25600 256=true := by
  decide +kernel

private theorem left_half : ValidRange sourceCheck 24832 512 :=
  ValidRange.join sourceCheck 24832 256 256
    (rangeCheck_sound sourceCheck 24832 256 checked_0)
    (rangeCheck_sound sourceCheck 25088 256 checked_1)

private theorem right_half : ValidRange sourceCheck 25344 512 :=
  ValidRange.join sourceCheck 25344 256 256
    (rangeCheck_sound sourceCheck 25344 256 checked_2)
    (rangeCheck_sound sourceCheck 25600 256 checked_3)

theorem valid :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 24832 1024 :=
  ValidRange.join sourceCheck 24832 512 512
    left_half
    right_half

#print axioms valid
end NeutralNineCap.DepthTwoProduction.Source024832Count001024
