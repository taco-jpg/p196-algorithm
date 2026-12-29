import P196.NeutralNineCap.EightBulkDepthChainProduction.Depth6
import P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained

/-! Two fresh private depth-six certificates joined into one interval.
The public D2 inverse parameter and exact production predicate are preserved.
This source remains uncompiled until its original native acceptance gate. -/
namespace NeutralNineCap.DepthChainProduction.Depth6.BulkV1.Source701504Count000451

open P196.PackedRankData
open NeutralNineCap.EightBulkDepthChainProduction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 1000

private theorem checked_0 (hI : D2Inverse) :
    rangeCheck (sourceCheck6 hI) 701504 256=true := by
  change rangeCheck (sourceCheck6
    (NeutralNineCap.EightBulkDepthTwoProduction.all_retained_inverse
      NeutralNineCap.RangeAssemblies.DepthTwoRetained.full_range)) 701504 256 = true
  decide +kernel

private theorem checked_1 (hI : D2Inverse) :
    rangeCheck (sourceCheck6 hI) 701760 195=true := by
  change rangeCheck (sourceCheck6
    (NeutralNineCap.EightBulkDepthTwoProduction.all_retained_inverse
      NeutralNineCap.RangeAssemblies.DepthTwoRetained.full_range)) 701760 195 = true
  decide +kernel

theorem valid (hI : D2Inverse) :
    ValidRange (sourceCheck6 hI) 701504 451 :=
  ValidRange.join (sourceCheck6 hI) 701504 256 195
    (rangeCheck_sound _ _ _ (checked_0 hI))
    (rangeCheck_sound _ _ _ (checked_1 hI))

#print axioms valid
end NeutralNineCap.DepthChainProduction.Depth6.BulkV1.Source701504Count000451
