import P196.NeutralNineCap.EightBulkDepthChainProduction.Depth7
import P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained

/-! Four fresh private depth-seven certificates joined into one interval.
The public D2 inverse parameter and exact production predicate are preserved.
This source remains uncompiled until its original native acceptance gate. -/
namespace NeutralNineCap.DepthChainProduction.Depth7.BulkV1.Source477248Count001024

open P196.PackedRankData
open NeutralNineCap.EightBulkDepthChainProduction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 1000

private theorem checked_0 (hI : D2Inverse) :
    rangeCheck (sourceCheck7 hI) 477248 256=true := by
  change rangeCheck (sourceCheck7
    (NeutralNineCap.EightBulkDepthTwoProduction.all_retained_inverse
      NeutralNineCap.RangeAssemblies.DepthTwoRetained.full_range)) 477248 256 = true
  decide +kernel

private theorem checked_1 (hI : D2Inverse) :
    rangeCheck (sourceCheck7 hI) 477504 256=true := by
  change rangeCheck (sourceCheck7
    (NeutralNineCap.EightBulkDepthTwoProduction.all_retained_inverse
      NeutralNineCap.RangeAssemblies.DepthTwoRetained.full_range)) 477504 256 = true
  decide +kernel

private theorem checked_2 (hI : D2Inverse) :
    rangeCheck (sourceCheck7 hI) 477760 256=true := by
  change rangeCheck (sourceCheck7
    (NeutralNineCap.EightBulkDepthTwoProduction.all_retained_inverse
      NeutralNineCap.RangeAssemblies.DepthTwoRetained.full_range)) 477760 256 = true
  decide +kernel

private theorem checked_3 (hI : D2Inverse) :
    rangeCheck (sourceCheck7 hI) 478016 256=true := by
  change rangeCheck (sourceCheck7
    (NeutralNineCap.EightBulkDepthTwoProduction.all_retained_inverse
      NeutralNineCap.RangeAssemblies.DepthTwoRetained.full_range)) 478016 256 = true
  decide +kernel

private theorem left_half (hI : D2Inverse) :
    ValidRange (sourceCheck7 hI) 477248 512 :=
  ValidRange.join (sourceCheck7 hI) 477248 256 256
    (rangeCheck_sound _ _ _ (checked_0 hI))
    (rangeCheck_sound _ _ _ (checked_1 hI))

private theorem right_half (hI : D2Inverse) :
    ValidRange (sourceCheck7 hI) 477760 512 :=
  ValidRange.join (sourceCheck7 hI) 477760 256 256
    (rangeCheck_sound _ _ _ (checked_2 hI))
    (rangeCheck_sound _ _ _ (checked_3 hI))

theorem valid (hI : D2Inverse) : ValidRange (sourceCheck7 hI) 477248 1024 :=
  ValidRange.join (sourceCheck7 hI) 477248 512 512 (left_half hI) (right_half hI)

#print axioms valid
end NeutralNineCap.DepthChainProduction.Depth7.BulkV1.Source477248Count001024
