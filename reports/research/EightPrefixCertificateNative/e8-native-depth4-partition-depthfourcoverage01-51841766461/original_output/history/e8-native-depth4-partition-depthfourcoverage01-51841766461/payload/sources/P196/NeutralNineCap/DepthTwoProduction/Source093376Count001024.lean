import P196.NeutralNineCap.EightBulkDepthTwoProduction

/-! Uncompiled bounded composite interval [93376,94400).
Each private decision covers at most 256 indices; joins add no new decision. -/
namespace NeutralNineCap.DepthTwoProduction.Source093376Count001024

open P196.PackedRankData
open NeutralNineCap.EightBulkDepthTwoProduction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 1000

private theorem checked_0 :
    rangeCheck sourceCheck 93376 256=true := by
  decide +kernel

private theorem checked_1 :
    rangeCheck sourceCheck 93632 256=true := by
  decide +kernel

private theorem checked_2 :
    rangeCheck sourceCheck 93888 256=true := by
  decide +kernel

private theorem checked_3 :
    rangeCheck sourceCheck 94144 256=true := by
  decide +kernel

private theorem left_half : ValidRange sourceCheck 93376 512 :=
  ValidRange.join sourceCheck 93376 256 256
    (rangeCheck_sound sourceCheck 93376 256 checked_0)
    (rangeCheck_sound sourceCheck 93632 256 checked_1)

private theorem right_half : ValidRange sourceCheck 93888 512 :=
  ValidRange.join sourceCheck 93888 256 256
    (rangeCheck_sound sourceCheck 93888 256 checked_2)
    (rangeCheck_sound sourceCheck 94144 256 checked_3)

theorem valid :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 93376 1024 :=
  ValidRange.join sourceCheck 93376 512 512
    left_half
    right_half

#print axioms valid
end NeutralNineCap.DepthTwoProduction.Source093376Count001024
