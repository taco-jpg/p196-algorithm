import P196.CarryArithmetic.SpatialWeightsMod198.QuickValidity

/-! The exact test count is split by phase to keep kernel reduction
within the fixed memory budget. The decomposition covers every tag. -/

namespace PaperSpatialWeightsMod198

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def phaseTags (t : Nat) : List Nat := (List.range 289).map (fun k => 289 * t + k)

private theorem phaseCount0 : ((phaseTags 0).filter quickValid).length = 284 := by
  decide +kernel

private theorem phaseCount1 : ((phaseTags 1).filter quickValid).length = 284 := by
  decide +kernel

private theorem phaseCount2 : ((phaseTags 2).filter quickValid).length = 269 := by
  decide +kernel

private theorem phaseCount3 : ((phaseTags 3).filter quickValid).length = 289 := by
  decide +kernel

private theorem phaseCount4 : ((phaseTags 4).filter quickValid).length = 284 := by
  decide +kernel

private theorem phaseCount5 : ((phaseTags 5).filter quickValid).length = 284 := by
  decide +kernel

private theorem phaseCount6 : ((phaseTags 6).filter quickValid).length = 269 := by
  decide +kernel

private theorem phaseCount7 : ((phaseTags 7).filter quickValid).length = 289 := by
  decide +kernel

theorem test_range_partition : List.range 2312 =
    phaseTags 0 ++ phaseTags 1 ++ phaseTags 2 ++ phaseTags 3 ++ phaseTags 4 ++ phaseTags 5 ++ phaseTags 6 ++ phaseTags 7 := by
  decide +kernel

theorem exact_test_count : testTags.length = 2252 := by
  have hf : validTag = quickValid := funext (fun tag => (quick_valid_eq tag).symm)
  rw [testTags, hf, test_range_partition]
  simp only [List.filter_append, List.length_append, phaseCount0, phaseCount1, phaseCount2, phaseCount3, phaseCount4, phaseCount5, phaseCount6, phaseCount7]

end PaperSpatialWeightsMod198
