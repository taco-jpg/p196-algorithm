import P196.UniformSixRelaxationProbe.SavedFourSeedLiftDefinitions

/-! Independent closed certificates for original source rows
1024 through 1279. Each declaration checks at most16
rows. Out-of-domain positions of the final block are True by BoundedAt. -/
namespace UniformSixRelaxationProbe.SavedFourSeedLift

open SavedFiveHistorySeedCoverage RetainedFourArrowSavedFive

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem block064 : Block16 RowCertified 64 := by
  decide +kernel

theorem block065 : Block16 RowCertified 65 := by
  decide +kernel

theorem block066 : Block16 RowCertified 66 := by
  decide +kernel

theorem block067 : Block16 RowCertified 67 := by
  decide +kernel

theorem block068 : Block16 RowCertified 68 := by
  decide +kernel

theorem block069 : Block16 RowCertified 69 := by
  decide +kernel

theorem block070 : Block16 RowCertified 70 := by
  decide +kernel

theorem block071 : Block16 RowCertified 71 := by
  decide +kernel

theorem block072 : Block16 RowCertified 72 := by
  decide +kernel

theorem block073 : Block16 RowCertified 73 := by
  decide +kernel

theorem block074 : Block16 RowCertified 74 := by
  decide +kernel

theorem block075 : Block16 RowCertified 75 := by
  decide +kernel

theorem block076 : Block16 RowCertified 76 := by
  decide +kernel

theorem block077 : Block16 RowCertified 77 := by
  decide +kernel

theorem block078 : Block16 RowCertified 78 := by
  decide +kernel

theorem block079 : Block16 RowCertified 79 := by
  decide +kernel

#print axioms block064
#print axioms block065
#print axioms block066
#print axioms block067
#print axioms block068
#print axioms block069
#print axioms block070
#print axioms block071
#print axioms block072
#print axioms block073
#print axioms block074
#print axioms block075
#print axioms block076
#print axioms block077
#print axioms block078
#print axioms block079

end UniformSixRelaxationProbe.SavedFourSeedLift
