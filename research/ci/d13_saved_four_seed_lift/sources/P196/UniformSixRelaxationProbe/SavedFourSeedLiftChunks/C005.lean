import P196.UniformSixRelaxationProbe.SavedFourSeedLiftDefinitions

/-! Independent closed certificates for original source rows
1280 through 1535. Each declaration checks at most16
rows. Out-of-domain positions of the final block are True by BoundedAt. -/
namespace UniformSixRelaxationProbe.SavedFourSeedLift

open SavedFiveHistorySeedCoverage RetainedFourArrowSavedFive

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem block080 : Block16 RowCertified 80 := by
  decide +kernel

theorem block081 : Block16 RowCertified 81 := by
  decide +kernel

theorem block082 : Block16 RowCertified 82 := by
  decide +kernel

theorem block083 : Block16 RowCertified 83 := by
  decide +kernel

theorem block084 : Block16 RowCertified 84 := by
  decide +kernel

theorem block085 : Block16 RowCertified 85 := by
  decide +kernel

theorem block086 : Block16 RowCertified 86 := by
  decide +kernel

theorem block087 : Block16 RowCertified 87 := by
  decide +kernel

theorem block088 : Block16 RowCertified 88 := by
  decide +kernel

theorem block089 : Block16 RowCertified 89 := by
  decide +kernel

theorem block090 : Block16 RowCertified 90 := by
  decide +kernel

theorem block091 : Block16 RowCertified 91 := by
  decide +kernel

theorem block092 : Block16 RowCertified 92 := by
  decide +kernel

theorem block093 : Block16 RowCertified 93 := by
  decide +kernel

theorem block094 : Block16 RowCertified 94 := by
  decide +kernel

theorem block095 : Block16 RowCertified 95 := by
  decide +kernel

#print axioms block080
#print axioms block081
#print axioms block082
#print axioms block083
#print axioms block084
#print axioms block085
#print axioms block086
#print axioms block087
#print axioms block088
#print axioms block089
#print axioms block090
#print axioms block091
#print axioms block092
#print axioms block093
#print axioms block094
#print axioms block095

end UniformSixRelaxationProbe.SavedFourSeedLift
