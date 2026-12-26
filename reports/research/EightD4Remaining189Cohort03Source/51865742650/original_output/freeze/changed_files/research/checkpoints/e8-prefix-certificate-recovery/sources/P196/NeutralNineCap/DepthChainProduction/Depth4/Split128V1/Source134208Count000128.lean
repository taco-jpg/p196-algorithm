import P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4
import P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained

/-! One 128-index kernel check within a previously unattempted depth-four interval.
The universal D2 inverse parameter and exact sourceCheck4 predicate are preserved.
This source is a source-only candidate and has not been compiled. -/
namespace NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source134208Count000128

open P196.PackedRankData
open NeutralNineCap.EightBulkDepthChainProduction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 1000

private theorem checked_0 (hI : D2Inverse) :
    rangeCheck (sourceCheck4 hI) 134208 128=true := by
  change rangeCheck (sourceCheck4
    (NeutralNineCap.EightBulkDepthTwoProduction.all_retained_inverse
      NeutralNineCap.RangeAssemblies.DepthTwoRetained.full_range)) 134208 128 = true
  decide +kernel

theorem valid (hI : D2Inverse) : ValidRange (sourceCheck4 hI) 134208 128 :=
  rangeCheck_sound (sourceCheck4 hI) 134208 128 (checked_0 hI)

#print axioms valid
end NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source134208Count000128
