import P196.NeutralNineCap.EightBulkDepthChainProduction.Depth5
import P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained

/-! Versioned bounded production certificates joined into one interval.
The public D2 inverse parameter and exact production predicate are preserved.
This source remains uncompiled until its original native acceptance gate. -/
namespace NeutralNineCap.DepthChainProduction.Depth5.BulkV1.Source382016Count000454

open P196.PackedRankData
open NeutralNineCap.EightBulkDepthChainProduction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 1000

private theorem checked_0 (hI : D2Inverse) :
    rangeCheck (sourceCheck5 hI) 382016 256=true := by
  change rangeCheck (sourceCheck5
    (NeutralNineCap.EightBulkDepthTwoProduction.all_retained_inverse
      NeutralNineCap.RangeAssemblies.DepthTwoRetained.full_range)) 382016 256 = true
  decide +kernel

private theorem checked_1 (hI : D2Inverse) :
    rangeCheck (sourceCheck5 hI) 382272 198=true := by
  change rangeCheck (sourceCheck5
    (NeutralNineCap.EightBulkDepthTwoProduction.all_retained_inverse
      NeutralNineCap.RangeAssemblies.DepthTwoRetained.full_range)) 382272 198 = true
  decide +kernel

theorem valid (hI : D2Inverse) :
    ValidRange (sourceCheck5 hI) 382016 454 :=
  ValidRange.join (sourceCheck5 hI) 382016 256 198
    (rangeCheck_sound _ _ _ (checked_0 hI))
    (rangeCheck_sound _ _ _ (checked_1 hI))

#print axioms valid
end NeutralNineCap.DepthChainProduction.Depth5.BulkV1.Source382016Count000454
