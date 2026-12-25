import P196.UniformSixRelaxationProbe.SavedFourSeedLiftDefinitions

/-! Independent closed certificates for original source rows
256 through 511. Each declaration checks at most16
rows. Out-of-domain positions of the final block are True by BoundedAt. -/
namespace UniformSixRelaxationProbe.SavedFourSeedLift

open SavedFiveHistorySeedCoverage RetainedFourArrowSavedFive

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem block016 : Block16 RowCertified 16 := by
  decide +kernel

theorem block017 : Block16 RowCertified 17 := by
  decide +kernel

theorem block018 : Block16 RowCertified 18 := by
  decide +kernel

theorem block019 : Block16 RowCertified 19 := by
  decide +kernel

theorem block020 : Block16 RowCertified 20 := by
  decide +kernel

theorem block021 : Block16 RowCertified 21 := by
  decide +kernel

theorem block022 : Block16 RowCertified 22 := by
  decide +kernel

theorem block023 : Block16 RowCertified 23 := by
  decide +kernel

theorem block024 : Block16 RowCertified 24 := by
  decide +kernel

theorem block025 : Block16 RowCertified 25 := by
  decide +kernel

theorem block026 : Block16 RowCertified 26 := by
  decide +kernel

theorem block027 : Block16 RowCertified 27 := by
  decide +kernel

theorem block028 : Block16 RowCertified 28 := by
  decide +kernel

theorem block029 : Block16 RowCertified 29 := by
  decide +kernel

theorem block030 : Block16 RowCertified 30 := by
  decide +kernel

theorem block031 : Block16 RowCertified 31 := by
  decide +kernel

#print axioms block016
#print axioms block017
#print axioms block018
#print axioms block019
#print axioms block020
#print axioms block021
#print axioms block022
#print axioms block023
#print axioms block024
#print axioms block025
#print axioms block026
#print axioms block027
#print axioms block028
#print axioms block029
#print axioms block030
#print axioms block031

end UniformSixRelaxationProbe.SavedFourSeedLift
