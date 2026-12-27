import P196.NeutralNineCap.EightBulkDepthTwoProduction

/-! Proposed production interval [15872,16064). This is a new finite proof
obligation, not an evaluation result. Once checked, later assemblies
must import valid and must not re-run this interval. -/
namespace NeutralNineCap.DepthTwoProduction.Source015872Count000192

open P196.PackedRankData
open NeutralNineCap.EightBulkDepthTwoProduction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 1000

private theorem checked :
    rangeCheck sourceCheck 15872 192=true := by
  decide +kernel

theorem valid : ValidRange sourceCheck 15872 192 :=
  rangeCheck_sound _ _ _ checked

#print axioms valid
end NeutralNineCap.DepthTwoProduction.Source015872Count000192
