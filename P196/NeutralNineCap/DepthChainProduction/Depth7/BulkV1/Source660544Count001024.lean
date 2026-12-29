import P196.NeutralNineCap.EightBulkDepthChainProduction.Depth7
import P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained

/-! Four fresh private depth-seven certificates joined into one interval.
The public D2 inverse parameter and exact production predicate are preserved.
This source remains uncompiled until its original native acceptance gate. -/
namespace NeutralNineCap.DepthChainProduction.Depth7.BulkV1.Source660544Count001024

open P196.PackedRankData
open NeutralNineCap.EightBulkDepthChainProduction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 1000

private theorem checked_0 (hI : D2Inverse) :
    rangeCheck (sourceCheck7 hI) 660544 256=true := by
  change rangeCheck (sourceCheck7
    (NeutralNineCap.EightBulkDepthTwoProduction.all_retained_inverse
      NeutralNineCap.RangeAssemblies.DepthTwoRetained.full_range)) 660544 256 = true
  decide +kernel

private theorem checked_1 (hI : D2Inverse) :
    rangeCheck (sourceCheck7 hI) 660800 256=true := by
  change rangeCheck (sourceCheck7
    (NeutralNineCap.EightBulkDepthTwoProduction.all_retained_inverse
      NeutralNineCap.RangeAssemblies.DepthTwoRetained.full_range)) 660800 256 = true
  decide +kernel

private theorem checked_2 (hI : D2Inverse) :
    rangeCheck (sourceCheck7 hI) 661056 256=true := by
  change rangeCheck (sourceCheck7
    (NeutralNineCap.EightBulkDepthTwoProduction.all_retained_inverse
      NeutralNineCap.RangeAssemblies.DepthTwoRetained.full_range)) 661056 256 = true
  decide +kernel

private theorem checked_3 (hI : D2Inverse) :
    rangeCheck (sourceCheck7 hI) 661312 256=true := by
  change rangeCheck (sourceCheck7
    (NeutralNineCap.EightBulkDepthTwoProduction.all_retained_inverse
      NeutralNineCap.RangeAssemblies.DepthTwoRetained.full_range)) 661312 256 = true
  decide +kernel

private theorem left_half (hI : D2Inverse) :
    ValidRange (sourceCheck7 hI) 660544 512 :=
  ValidRange.join (sourceCheck7 hI) 660544 256 256
    (rangeCheck_sound _ _ _ (checked_0 hI))
    (rangeCheck_sound _ _ _ (checked_1 hI))

private theorem right_half (hI : D2Inverse) :
    ValidRange (sourceCheck7 hI) 661056 512 :=
  ValidRange.join (sourceCheck7 hI) 661056 256 256
    (rangeCheck_sound _ _ _ (checked_2 hI))
    (rangeCheck_sound _ _ _ (checked_3 hI))

theorem valid (hI : D2Inverse) : ValidRange (sourceCheck7 hI) 660544 1024 :=
  ValidRange.join (sourceCheck7 hI) 660544 512 512 (left_half hI) (right_half hI)

#print axioms valid
end NeutralNineCap.DepthChainProduction.Depth7.BulkV1.Source660544Count001024
