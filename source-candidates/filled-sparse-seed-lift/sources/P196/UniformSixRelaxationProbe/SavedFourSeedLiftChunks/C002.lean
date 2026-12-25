import P196.UniformSixRelaxationProbe.SavedFourSeedLiftDefinitions

/-! Independent closed certificates for original source rows
512 through 767. Each declaration checks at most16
rows. Out-of-domain positions of the final block are True by BoundedAt. -/
namespace UniformSixRelaxationProbe.SavedFourSeedLift

open SavedFiveHistorySeedCoverage RetainedFourArrowSavedFive

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem block032 : Block16 RowCertified 32 := by
  decide +kernel

theorem block033 : Block16 RowCertified 33 := by
  decide +kernel

theorem block034 : Block16 RowCertified 34 := by
  decide +kernel

theorem block035 : Block16 RowCertified 35 := by
  decide +kernel

theorem block036 : Block16 RowCertified 36 := by
  decide +kernel

theorem block037 : Block16 RowCertified 37 := by
  decide +kernel

theorem block038 : Block16 RowCertified 38 := by
  decide +kernel

theorem block039 : Block16 RowCertified 39 := by
  decide +kernel

theorem block040 : Block16 RowCertified 40 := by
  decide +kernel

theorem block041 : Block16 RowCertified 41 := by
  decide +kernel

theorem block042 : Block16 RowCertified 42 := by
  decide +kernel

theorem block043 : Block16 RowCertified 43 := by
  decide +kernel

theorem block044 : Block16 RowCertified 44 := by
  decide +kernel

theorem block045 : Block16 RowCertified 45 := by
  decide +kernel

theorem block046 : Block16 RowCertified 46 := by
  decide +kernel

theorem block047 : Block16 RowCertified 47 := by
  decide +kernel

#print axioms block032
#print axioms block033
#print axioms block034
#print axioms block035
#print axioms block036
#print axioms block037
#print axioms block038
#print axioms block039
#print axioms block040
#print axioms block041
#print axioms block042
#print axioms block043
#print axioms block044
#print axioms block045
#print axioms block046
#print axioms block047

end UniformSixRelaxationProbe.SavedFourSeedLift
