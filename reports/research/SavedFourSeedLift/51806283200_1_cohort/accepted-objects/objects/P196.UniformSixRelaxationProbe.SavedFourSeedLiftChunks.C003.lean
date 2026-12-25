import P196.UniformSixRelaxationProbe.SavedFourSeedLiftDefinitions

/-! Independent closed certificates for original source rows
768 through 1023. Each declaration checks at most16
rows. Out-of-domain positions of the final block are True by BoundedAt. -/
namespace UniformSixRelaxationProbe.SavedFourSeedLift

open SavedFiveHistorySeedCoverage RetainedFourArrowSavedFive

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem block048 : Block16 RowCertified 48 := by
  decide +kernel

theorem block049 : Block16 RowCertified 49 := by
  decide +kernel

theorem block050 : Block16 RowCertified 50 := by
  decide +kernel

theorem block051 : Block16 RowCertified 51 := by
  decide +kernel

theorem block052 : Block16 RowCertified 52 := by
  decide +kernel

theorem block053 : Block16 RowCertified 53 := by
  decide +kernel

theorem block054 : Block16 RowCertified 54 := by
  decide +kernel

theorem block055 : Block16 RowCertified 55 := by
  decide +kernel

theorem block056 : Block16 RowCertified 56 := by
  decide +kernel

theorem block057 : Block16 RowCertified 57 := by
  decide +kernel

theorem block058 : Block16 RowCertified 58 := by
  decide +kernel

theorem block059 : Block16 RowCertified 59 := by
  decide +kernel

theorem block060 : Block16 RowCertified 60 := by
  decide +kernel

theorem block061 : Block16 RowCertified 61 := by
  decide +kernel

theorem block062 : Block16 RowCertified 62 := by
  decide +kernel

theorem block063 : Block16 RowCertified 63 := by
  decide +kernel

#print axioms block048
#print axioms block049
#print axioms block050
#print axioms block051
#print axioms block052
#print axioms block053
#print axioms block054
#print axioms block055
#print axioms block056
#print axioms block057
#print axioms block058
#print axioms block059
#print axioms block060
#print axioms block061
#print axioms block062
#print axioms block063

end UniformSixRelaxationProbe.SavedFourSeedLift
