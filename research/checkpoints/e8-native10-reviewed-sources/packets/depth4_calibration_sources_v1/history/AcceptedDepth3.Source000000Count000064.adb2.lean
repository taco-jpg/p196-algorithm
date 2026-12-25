import P196.NeutralNineCap.EightBulkDepthChainProduction.Depth3
import P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained

/-! A concrete depth-three production interval with the exact D2 inverse
as an explicit proof parameter. Later assemblies import valid at their
assembled inverse proof without repeating this interval. -/
namespace NeutralNineCap.DepthChainProduction.Depth3.Source000000Count000064

open P196.PackedRankData
open NeutralNineCap.EightBulkDepthChainProduction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 1000

private theorem checked (hI : D2Inverse) :
    rangeCheck (sourceCheck3 hI) 0 64=true := by
  change rangeCheck (sourceCheck3
    (NeutralNineCap.EightBulkDepthTwoProduction.all_retained_inverse
      NeutralNineCap.RangeAssemblies.DepthTwoRetained.full_range)) 0 64 = true
  decide +kernel

theorem valid (hI : D2Inverse) : ValidRange (sourceCheck3 hI) 0 64 :=
  rangeCheck_sound _ _ _ (checked hI)

#print axioms valid
end NeutralNineCap.DepthChainProduction.Depth3.Source000000Count000064
