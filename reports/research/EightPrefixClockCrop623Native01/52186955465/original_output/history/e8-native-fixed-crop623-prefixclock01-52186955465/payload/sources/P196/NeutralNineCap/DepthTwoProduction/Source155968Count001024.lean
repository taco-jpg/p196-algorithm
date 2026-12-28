import P196.NeutralNineCap.EightBulkDepthTwoProduction

/-! Uncompiled bounded composite interval [155968,156992).
Each private decision covers at most 256 indices; joins add no new decision. -/
namespace NeutralNineCap.DepthTwoProduction.Source155968Count001024

open P196.PackedRankData
open NeutralNineCap.EightBulkDepthTwoProduction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 1000

private theorem checked_0 :
    rangeCheck sourceCheck 155968 256=true := by
  decide +kernel

private theorem checked_1 :
    rangeCheck sourceCheck 156224 256=true := by
  decide +kernel

private theorem checked_2 :
    rangeCheck sourceCheck 156480 256=true := by
  decide +kernel

private theorem checked_3 :
    rangeCheck sourceCheck 156736 256=true := by
  decide +kernel

private theorem left_half : ValidRange sourceCheck 155968 512 :=
  ValidRange.join sourceCheck 155968 256 256
    (rangeCheck_sound sourceCheck 155968 256 checked_0)
    (rangeCheck_sound sourceCheck 156224 256 checked_1)

private theorem right_half : ValidRange sourceCheck 156480 512 :=
  ValidRange.join sourceCheck 156480 256 256
    (rangeCheck_sound sourceCheck 156480 256 checked_2)
    (rangeCheck_sound sourceCheck 156736 256 checked_3)

theorem valid :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 155968 1024 :=
  ValidRange.join sourceCheck 155968 512 512
    left_half
    right_half

#print axioms valid
end NeutralNineCap.DepthTwoProduction.Source155968Count001024
