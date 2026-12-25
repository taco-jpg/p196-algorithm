import P196.NeutralNineCap.EightBulkDepthTwoProduction

/-! Proposed production interval [218880,218944). This is a new finite proof
obligation, not an evaluation result. Once checked, later assemblies
must import valid and must not re-run this interval. -/
namespace NeutralNineCap.DepthTwoProduction.Source218880Count000064

open P196.PackedRankData
open NeutralNineCap.EightBulkDepthTwoProduction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 1000

private theorem checked :
    rangeCheck sourceCheck 218880 64=true := by
  decide +kernel

theorem valid : ValidRange sourceCheck 218880 64 :=
  rangeCheck_sound _ _ _ checked

#print axioms valid
end NeutralNineCap.DepthTwoProduction.Source218880Count000064
