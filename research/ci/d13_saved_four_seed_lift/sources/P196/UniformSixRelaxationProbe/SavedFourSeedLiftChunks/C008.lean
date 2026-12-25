import P196.UniformSixRelaxationProbe.SavedFourSeedLiftDefinitions

/-! Independent closed certificates for original source rows
2048 through 2303. Each declaration checks at most16
rows. Out-of-domain positions of the final block are True by BoundedAt. -/
namespace UniformSixRelaxationProbe.SavedFourSeedLift

open SavedFiveHistorySeedCoverage RetainedFourArrowSavedFive

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem block128 : Block16 RowCertified 128 := by
  decide +kernel

theorem block129 : Block16 RowCertified 129 := by
  decide +kernel

theorem block130 : Block16 RowCertified 130 := by
  decide +kernel

theorem block131 : Block16 RowCertified 131 := by
  decide +kernel

theorem block132 : Block16 RowCertified 132 := by
  decide +kernel

theorem block133 : Block16 RowCertified 133 := by
  decide +kernel

theorem block134 : Block16 RowCertified 134 := by
  decide +kernel

theorem block135 : Block16 RowCertified 135 := by
  decide +kernel

theorem block136 : Block16 RowCertified 136 := by
  decide +kernel

theorem block137 : Block16 RowCertified 137 := by
  decide +kernel

theorem block138 : Block16 RowCertified 138 := by
  decide +kernel

theorem block139 : Block16 RowCertified 139 := by
  decide +kernel

theorem block140 : Block16 RowCertified 140 := by
  decide +kernel

theorem block141 : Block16 RowCertified 141 := by
  decide +kernel

theorem block142 : Block16 RowCertified 142 := by
  decide +kernel

theorem block143 : Block16 RowCertified 143 := by
  decide +kernel

#print axioms block128
#print axioms block129
#print axioms block130
#print axioms block131
#print axioms block132
#print axioms block133
#print axioms block134
#print axioms block135
#print axioms block136
#print axioms block137
#print axioms block138
#print axioms block139
#print axioms block140
#print axioms block141
#print axioms block142
#print axioms block143

end UniformSixRelaxationProbe.SavedFourSeedLift
