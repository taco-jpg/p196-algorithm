import P196.NeutralNineCap.EightBulkDepthTwoProduction

/-! Uncompiled bounded composite interval [163136,164096).
Each private decision covers at most 256 indices; joins add no new decision. -/
namespace NeutralNineCap.DepthTwoProduction.Source163136Count000960

open P196.PackedRankData
open NeutralNineCap.EightBulkDepthTwoProduction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 1000

private theorem checked_0 :
    rangeCheck sourceCheck 163136 256=true := by
  decide +kernel

private theorem checked_1 :
    rangeCheck sourceCheck 163392 256=true := by
  decide +kernel

private theorem checked_2 :
    rangeCheck sourceCheck 163648 256=true := by
  decide +kernel

private theorem checked_3 :
    rangeCheck sourceCheck 163904 192=true := by
  decide +kernel

private theorem left_half : ValidRange sourceCheck 163136 512 :=
  ValidRange.join sourceCheck 163136 256 256
    (rangeCheck_sound sourceCheck 163136 256 checked_0)
    (rangeCheck_sound sourceCheck 163392 256 checked_1)

private theorem right_half : ValidRange sourceCheck 163648 448 :=
  ValidRange.join sourceCheck 163648 256 192
    (rangeCheck_sound sourceCheck 163648 256 checked_2)
    (rangeCheck_sound sourceCheck 163904 192 checked_3)

theorem valid :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 163136 960 :=
  ValidRange.join sourceCheck 163136 512 448
    left_half
    right_half

#print axioms valid
end NeutralNineCap.DepthTwoProduction.Source163136Count000960
