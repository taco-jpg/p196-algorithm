import P196.NeutralNineCap.EightBulkDepthChainProduction.Depth3
import P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained

/-! Bounded fresh private depth-three certificates joined into one interval.
The public D2 inverse parameter and exact production predicate are preserved.
This source remains uncompiled until its original native acceptance gate. -/
namespace NeutralNineCap.DepthChainProduction.Depth3.Source025920Count001024

open P196.PackedRankData
open NeutralNineCap.EightBulkDepthChainProduction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 1000

private theorem checked_0 (hI : D2Inverse) :
    rangeCheck (sourceCheck3 hI) 25920 256=true := by
  change rangeCheck (sourceCheck3
    (NeutralNineCap.EightBulkDepthTwoProduction.all_retained_inverse
      NeutralNineCap.RangeAssemblies.DepthTwoRetained.full_range)) 25920 256 = true
  decide +kernel

private theorem checked_1 (hI : D2Inverse) :
    rangeCheck (sourceCheck3 hI) 26176 256=true := by
  change rangeCheck (sourceCheck3
    (NeutralNineCap.EightBulkDepthTwoProduction.all_retained_inverse
      NeutralNineCap.RangeAssemblies.DepthTwoRetained.full_range)) 26176 256 = true
  decide +kernel

private theorem checked_2 (hI : D2Inverse) :
    rangeCheck (sourceCheck3 hI) 26432 256=true := by
  change rangeCheck (sourceCheck3
    (NeutralNineCap.EightBulkDepthTwoProduction.all_retained_inverse
      NeutralNineCap.RangeAssemblies.DepthTwoRetained.full_range)) 26432 256 = true
  decide +kernel

private theorem checked_3 (hI : D2Inverse) :
    rangeCheck (sourceCheck3 hI) 26688 256=true := by
  change rangeCheck (sourceCheck3
    (NeutralNineCap.EightBulkDepthTwoProduction.all_retained_inverse
      NeutralNineCap.RangeAssemblies.DepthTwoRetained.full_range)) 26688 256 = true
  decide +kernel

private theorem left_half (hI : D2Inverse) :
    ValidRange (sourceCheck3 hI) 25920 512 :=
  ValidRange.join (sourceCheck3 hI) 25920 256 256
    (rangeCheck_sound _ _ _ (checked_0 hI))
    (rangeCheck_sound _ _ _ (checked_1 hI))

private theorem right_half (hI : D2Inverse) :
    ValidRange (sourceCheck3 hI) 26432 512 :=
  ValidRange.join (sourceCheck3 hI) 26432 256 256
    (rangeCheck_sound _ _ _ (checked_2 hI))
    (rangeCheck_sound _ _ _ (checked_3 hI))

theorem valid (hI : D2Inverse) : ValidRange (sourceCheck3 hI) 25920 1024 :=
  ValidRange.join (sourceCheck3 hI) 25920 512 512 (left_half hI) (right_half hI)

#print axioms valid
end NeutralNineCap.DepthChainProduction.Depth3.Source025920Count001024
