import P196.NeutralNineCap.EightBulkDepthTwoProduction

/-! Proposed fresh production interval [16640,17664).
Four separate 256-index kernel checks feed a balanced assembly.
Only the public valid theorem is intended for later range assembly;
no 1024-index rangeCheck is evaluated a second time. -/
namespace NeutralNineCap.DepthTwoProduction.Source016640Count001024

open P196.PackedRankData
open NeutralNineCap.EightBulkDepthTwoProduction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 1000

private theorem checked_0 :
    rangeCheck sourceCheck 16640 256=true := by
  decide +kernel

private theorem checked_1 :
    rangeCheck sourceCheck 16896 256=true := by
  decide +kernel

private theorem checked_2 :
    rangeCheck sourceCheck 17152 256=true := by
  decide +kernel

private theorem checked_3 :
    rangeCheck sourceCheck 17408 256=true := by
  decide +kernel

private theorem left_half : ValidRange sourceCheck 16640 512 :=
  ValidRange.join sourceCheck 16640 256 256
    (rangeCheck_sound sourceCheck 16640 256 checked_0)
    (rangeCheck_sound sourceCheck 16896 256 checked_1)

private theorem right_half : ValidRange sourceCheck 17152 512 :=
  ValidRange.join sourceCheck 17152 256 256
    (rangeCheck_sound sourceCheck 17152 256 checked_2)
    (rangeCheck_sound sourceCheck 17408 256 checked_3)

theorem valid :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 16640 1024 :=
  ValidRange.join sourceCheck 16640 512 512 left_half right_half

#print axioms valid
end NeutralNineCap.DepthTwoProduction.Source016640Count001024
