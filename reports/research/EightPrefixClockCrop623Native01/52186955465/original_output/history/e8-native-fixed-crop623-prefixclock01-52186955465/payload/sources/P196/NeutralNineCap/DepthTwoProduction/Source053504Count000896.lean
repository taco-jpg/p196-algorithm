import P196.NeutralNineCap.EightBulkDepthTwoProduction

/-! Uncompiled bounded composite interval [53504,54400).
Each private decision covers at most 256 indices; joins add no new decision. -/
namespace NeutralNineCap.DepthTwoProduction.Source053504Count000896

open P196.PackedRankData
open NeutralNineCap.EightBulkDepthTwoProduction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 1000

private theorem checked_0 :
    rangeCheck sourceCheck 53504 256=true := by
  decide +kernel

private theorem checked_1 :
    rangeCheck sourceCheck 53760 256=true := by
  decide +kernel

private theorem checked_2 :
    rangeCheck sourceCheck 54016 256=true := by
  decide +kernel

private theorem checked_3 :
    rangeCheck sourceCheck 54272 128=true := by
  decide +kernel

private theorem left_half : ValidRange sourceCheck 53504 512 :=
  ValidRange.join sourceCheck 53504 256 256
    (rangeCheck_sound sourceCheck 53504 256 checked_0)
    (rangeCheck_sound sourceCheck 53760 256 checked_1)

private theorem right_half : ValidRange sourceCheck 54016 384 :=
  ValidRange.join sourceCheck 54016 256 128
    (rangeCheck_sound sourceCheck 54016 256 checked_2)
    (rangeCheck_sound sourceCheck 54272 128 checked_3)

theorem valid :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 53504 896 :=
  ValidRange.join sourceCheck 53504 512 384
    left_half
    right_half

#print axioms valid
end NeutralNineCap.DepthTwoProduction.Source053504Count000896
