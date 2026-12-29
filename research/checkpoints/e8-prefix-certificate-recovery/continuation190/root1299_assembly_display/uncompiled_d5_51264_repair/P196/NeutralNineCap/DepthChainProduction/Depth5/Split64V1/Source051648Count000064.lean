import P196.NeutralNineCap.EightBulkDepthChainProduction.Depth5
import P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained

namespace NeutralNineCap.DepthChainProduction.Depth5.Split64V1.Source051648Count000064

open P196.PackedRankData
open NeutralNineCap.EightBulkDepthChainProduction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 1000

private theorem checked (hI : D2Inverse) :
    rangeCheck (sourceCheck5 hI) 51648 64 = true := by
  change rangeCheck (sourceCheck5
    (NeutralNineCap.EightBulkDepthTwoProduction.all_retained_inverse
      NeutralNineCap.RangeAssemblies.DepthTwoRetained.full_range)) 51648 64 = true
  decide +kernel

theorem valid (hI : D2Inverse) : ValidRange (sourceCheck5 hI) 51648 64 :=
  rangeCheck_sound _ _ _ (checked hI)

#print axioms valid
end NeutralNineCap.DepthChainProduction.Depth5.Split64V1.Source051648Count000064
