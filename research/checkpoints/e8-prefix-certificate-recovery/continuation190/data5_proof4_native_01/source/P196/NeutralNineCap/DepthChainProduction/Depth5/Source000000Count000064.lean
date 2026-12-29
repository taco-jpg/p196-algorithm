import P196.NeutralNineCap.EightBulkDepthChainProduction.Depth5
import P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained

/-! A concrete depth-five production interval with the exact D2 inverse
as an explicit proof parameter. Later assemblies import valid at their
assembled inverse proof without repeating this interval. -/
namespace NeutralNineCap.DepthChainProduction.Depth5.Source000000Count000064

open P196.PackedRankData
open NeutralNineCap.EightBulkDepthChainProduction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 1000

private theorem checked (hI : D2Inverse) :
    rangeCheck (sourceCheck5 hI) 0 64=true := by
  change rangeCheck (sourceCheck5
    (NeutralNineCap.EightBulkDepthTwoProduction.all_retained_inverse
      NeutralNineCap.RangeAssemblies.DepthTwoRetained.full_range)) 0 64 = true
  decide +kernel

theorem valid (hI : D2Inverse) : ValidRange (sourceCheck5 hI) 0 64 :=
  rangeCheck_sound _ _ _ (checked hI)

#print axioms valid
end NeutralNineCap.DepthChainProduction.Depth5.Source000000Count000064
