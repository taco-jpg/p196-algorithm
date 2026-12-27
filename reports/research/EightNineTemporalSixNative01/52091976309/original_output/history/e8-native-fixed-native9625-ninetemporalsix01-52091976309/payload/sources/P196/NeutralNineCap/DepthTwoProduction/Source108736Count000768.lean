import P196.NeutralNineCap.EightBulkDepthTwoProduction

/-! Uncompiled bounded composite interval [108736,109504).
Each private decision covers at most 256 indices; joins add no new decision. -/
namespace NeutralNineCap.DepthTwoProduction.Source108736Count000768

open P196.PackedRankData
open NeutralNineCap.EightBulkDepthTwoProduction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 1000

private theorem checked_0 :
    rangeCheck sourceCheck 108736 256=true := by
  decide +kernel

private theorem checked_1 :
    rangeCheck sourceCheck 108992 256=true := by
  decide +kernel

private theorem checked_2 :
    rangeCheck sourceCheck 109248 256=true := by
  decide +kernel

private theorem right_half : ValidRange sourceCheck 108992 512 :=
  ValidRange.join sourceCheck 108992 256 256
    (rangeCheck_sound sourceCheck 108992 256 checked_1)
    (rangeCheck_sound sourceCheck 109248 256 checked_2)

theorem valid :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 108736 768 :=
  ValidRange.join sourceCheck 108736 256 512
    (rangeCheck_sound sourceCheck 108736 256 checked_0)
    right_half

#print axioms valid
end NeutralNineCap.DepthTwoProduction.Source108736Count000768
