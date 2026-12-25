import P196.UniformSixRelaxationProbe.SavedFourSeedLiftDefinitions

/-! Independent closed certificates for original source rows
1536 through 1791. Each declaration checks at most16
rows. Out-of-domain positions of the final block are True by BoundedAt. -/
namespace UniformSixRelaxationProbe.SavedFourSeedLift

open SavedFiveHistorySeedCoverage RetainedFourArrowSavedFive

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem block096 : Block16 RowCertified 96 := by
  decide +kernel

theorem block097 : Block16 RowCertified 97 := by
  decide +kernel

theorem block098 : Block16 RowCertified 98 := by
  decide +kernel

theorem block099 : Block16 RowCertified 99 := by
  decide +kernel

theorem block100 : Block16 RowCertified 100 := by
  decide +kernel

theorem block101 : Block16 RowCertified 101 := by
  decide +kernel

theorem block102 : Block16 RowCertified 102 := by
  decide +kernel

theorem block103 : Block16 RowCertified 103 := by
  decide +kernel

theorem block104 : Block16 RowCertified 104 := by
  decide +kernel

theorem block105 : Block16 RowCertified 105 := by
  decide +kernel

theorem block106 : Block16 RowCertified 106 := by
  decide +kernel

theorem block107 : Block16 RowCertified 107 := by
  decide +kernel

theorem block108 : Block16 RowCertified 108 := by
  decide +kernel

theorem block109 : Block16 RowCertified 109 := by
  decide +kernel

theorem block110 : Block16 RowCertified 110 := by
  decide +kernel

theorem block111 : Block16 RowCertified 111 := by
  decide +kernel

#print axioms block096
#print axioms block097
#print axioms block098
#print axioms block099
#print axioms block100
#print axioms block101
#print axioms block102
#print axioms block103
#print axioms block104
#print axioms block105
#print axioms block106
#print axioms block107
#print axioms block108
#print axioms block109
#print axioms block110
#print axioms block111

end UniformSixRelaxationProbe.SavedFourSeedLift
