import P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4
import P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained

/-! A 32-index child of the observed depth-four 128-index memory-failure repair.
The universal D2 inverse parameter and exact sourceCheck4 predicate are preserved.
This new source is uncompiled; no resource-success claim is made. -/
namespace NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source120032Count000032

open P196.PackedRankData
open NeutralNineCap.EightBulkDepthChainProduction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 1000

private theorem checked_0 (hI : D2Inverse) :
    rangeCheck (sourceCheck4 hI) 120032 32=true := by
  change rangeCheck (sourceCheck4
    (NeutralNineCap.EightBulkDepthTwoProduction.all_retained_inverse
      NeutralNineCap.RangeAssemblies.DepthTwoRetained.full_range)) 120032 32 = true
  decide +kernel

theorem valid (hI : D2Inverse) : ValidRange (sourceCheck4 hI) 120032 32 :=
  rangeCheck_sound (sourceCheck4 hI) 120032 32 (checked_0 hI)

#print axioms valid
end NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source120032Count000032
