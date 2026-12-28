import P196.NeutralNineCap.EightBulkDepthTwoProduction

/-! Uncompiled bounded composite interval [100544,101568).
Each private decision covers at most 256 indices; joins add no new decision. -/
namespace NeutralNineCap.DepthTwoProduction.Source100544Count001024

open P196.PackedRankData
open NeutralNineCap.EightBulkDepthTwoProduction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 1000

private theorem checked_0 :
    rangeCheck sourceCheck 100544 256=true := by
  decide +kernel

private theorem checked_1 :
    rangeCheck sourceCheck 100800 256=true := by
  decide +kernel

private theorem checked_2 :
    rangeCheck sourceCheck 101056 256=true := by
  decide +kernel

private theorem checked_3 :
    rangeCheck sourceCheck 101312 256=true := by
  decide +kernel

private theorem left_half : ValidRange sourceCheck 100544 512 :=
  ValidRange.join sourceCheck 100544 256 256
    (rangeCheck_sound sourceCheck 100544 256 checked_0)
    (rangeCheck_sound sourceCheck 100800 256 checked_1)

private theorem right_half : ValidRange sourceCheck 101056 512 :=
  ValidRange.join sourceCheck 101056 256 256
    (rangeCheck_sound sourceCheck 101056 256 checked_2)
    (rangeCheck_sound sourceCheck 101312 256 checked_3)

theorem valid :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 100544 1024 :=
  ValidRange.join sourceCheck 100544 512 512
    left_half
    right_half

#print axioms valid
end NeutralNineCap.DepthTwoProduction.Source100544Count001024
