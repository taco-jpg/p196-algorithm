import P196.NeutralNineCap.EightBulkDepthTwoProduction

/-! Uncompiled bounded composite interval [129344,130368).
Each private decision covers at most 256 indices; joins add no new decision. -/
namespace NeutralNineCap.DepthTwoProduction.Source129344Count001024

open P196.PackedRankData
open NeutralNineCap.EightBulkDepthTwoProduction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 1000

private theorem checked_0 :
    rangeCheck sourceCheck 129344 256=true := by
  decide +kernel

private theorem checked_1 :
    rangeCheck sourceCheck 129600 256=true := by
  decide +kernel

private theorem checked_2 :
    rangeCheck sourceCheck 129856 256=true := by
  decide +kernel

private theorem checked_3 :
    rangeCheck sourceCheck 130112 256=true := by
  decide +kernel

private theorem left_half : ValidRange sourceCheck 129344 512 :=
  ValidRange.join sourceCheck 129344 256 256
    (rangeCheck_sound sourceCheck 129344 256 checked_0)
    (rangeCheck_sound sourceCheck 129600 256 checked_1)

private theorem right_half : ValidRange sourceCheck 129856 512 :=
  ValidRange.join sourceCheck 129856 256 256
    (rangeCheck_sound sourceCheck 129856 256 checked_2)
    (rangeCheck_sound sourceCheck 130112 256 checked_3)

theorem valid :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 129344 1024 :=
  ValidRange.join sourceCheck 129344 512 512
    left_half
    right_half

#print axioms valid
end NeutralNineCap.DepthTwoProduction.Source129344Count001024
