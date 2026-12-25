import P196.NeutralNineCap.EightBulkDepthTwoProduction

/-! Uncompiled bounded composite interval [218432,218880).
Each private decision covers at most 256 indices; joins add no new decision. -/
namespace NeutralNineCap.DepthTwoProduction.Source218432Count000448

open P196.PackedRankData
open NeutralNineCap.EightBulkDepthTwoProduction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 1000

private theorem checked_0 :
    rangeCheck sourceCheck 218432 256=true := by
  decide +kernel

private theorem checked_1 :
    rangeCheck sourceCheck 218688 192=true := by
  decide +kernel

theorem valid :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 218432 448 :=
  ValidRange.join sourceCheck 218432 256 192
    (rangeCheck_sound sourceCheck 218432 256 checked_0)
    (rangeCheck_sound sourceCheck 218688 192 checked_1)

#print axioms valid
end NeutralNineCap.DepthTwoProduction.Source218432Count000448
