import P196.NeutralNineCap.EightBulkDepthTwoProduction

/-! Uncompiled bounded composite interval [218944,219488).
Each private decision covers at most 256 indices; joins add no new decision. -/
namespace NeutralNineCap.DepthTwoProduction.Source218944Count000544

open P196.PackedRankData
open NeutralNineCap.EightBulkDepthTwoProduction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 1000

private theorem checked_0 :
    rangeCheck sourceCheck 218944 256=true := by
  decide +kernel

private theorem checked_1 :
    rangeCheck sourceCheck 219200 256=true := by
  decide +kernel

private theorem checked_2 :
    rangeCheck sourceCheck 219456 32=true := by
  decide +kernel

private theorem right_half : ValidRange sourceCheck 219200 288 :=
  ValidRange.join sourceCheck 219200 256 32
    (rangeCheck_sound sourceCheck 219200 256 checked_1)
    (rangeCheck_sound sourceCheck 219456 32 checked_2)

theorem valid :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 218944 544 :=
  ValidRange.join sourceCheck 218944 256 288
    (rangeCheck_sound sourceCheck 218944 256 checked_0)
    right_half

#print axioms valid
end NeutralNineCap.DepthTwoProduction.Source218944Count000544
