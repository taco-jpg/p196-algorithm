import P196.NeutralNineCap.EightBulkDepthTwoProduction

/-! Uncompiled bounded composite interval [110912,111936).
Each private decision covers at most 256 indices; joins add no new decision. -/
namespace NeutralNineCap.DepthTwoProduction.Source110912Count001024

open P196.PackedRankData
open NeutralNineCap.EightBulkDepthTwoProduction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 1000

private theorem checked_0 :
    rangeCheck sourceCheck 110912 256=true := by
  decide +kernel

private theorem checked_1 :
    rangeCheck sourceCheck 111168 256=true := by
  decide +kernel

private theorem checked_2 :
    rangeCheck sourceCheck 111424 256=true := by
  decide +kernel

private theorem checked_3 :
    rangeCheck sourceCheck 111680 256=true := by
  decide +kernel

private theorem left_half : ValidRange sourceCheck 110912 512 :=
  ValidRange.join sourceCheck 110912 256 256
    (rangeCheck_sound sourceCheck 110912 256 checked_0)
    (rangeCheck_sound sourceCheck 111168 256 checked_1)

private theorem right_half : ValidRange sourceCheck 111424 512 :=
  ValidRange.join sourceCheck 111424 256 256
    (rangeCheck_sound sourceCheck 111424 256 checked_2)
    (rangeCheck_sound sourceCheck 111680 256 checked_3)

theorem valid :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 110912 1024 :=
  ValidRange.join sourceCheck 110912 512 512
    left_half
    right_half

#print axioms valid
end NeutralNineCap.DepthTwoProduction.Source110912Count001024
