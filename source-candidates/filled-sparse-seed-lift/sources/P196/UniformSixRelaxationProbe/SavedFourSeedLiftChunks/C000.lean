import P196.UniformSixRelaxationProbe.SavedFourSeedLiftDefinitions

/-! Independent closed certificates for original source rows
0 through 255. Each declaration checks at most16
rows. Out-of-domain positions of the final block are True by BoundedAt. -/
namespace UniformSixRelaxationProbe.SavedFourSeedLift

open SavedFiveHistorySeedCoverage RetainedFourArrowSavedFive

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem block000 : Block16 RowCertified 0 := by
  decide +kernel

theorem block001 : Block16 RowCertified 1 := by
  decide +kernel

theorem block002 : Block16 RowCertified 2 := by
  decide +kernel

theorem block003 : Block16 RowCertified 3 := by
  decide +kernel

theorem block004 : Block16 RowCertified 4 := by
  decide +kernel

theorem block005 : Block16 RowCertified 5 := by
  decide +kernel

theorem block006 : Block16 RowCertified 6 := by
  decide +kernel

theorem block007 : Block16 RowCertified 7 := by
  decide +kernel

theorem block008 : Block16 RowCertified 8 := by
  decide +kernel

theorem block009 : Block16 RowCertified 9 := by
  decide +kernel

theorem block010 : Block16 RowCertified 10 := by
  decide +kernel

theorem block011 : Block16 RowCertified 11 := by
  decide +kernel

theorem block012 : Block16 RowCertified 12 := by
  decide +kernel

theorem block013 : Block16 RowCertified 13 := by
  decide +kernel

theorem block014 : Block16 RowCertified 14 := by
  decide +kernel

theorem block015 : Block16 RowCertified 15 := by
  decide +kernel

#print axioms block000
#print axioms block001
#print axioms block002
#print axioms block003
#print axioms block004
#print axioms block005
#print axioms block006
#print axioms block007
#print axioms block008
#print axioms block009
#print axioms block010
#print axioms block011
#print axioms block012
#print axioms block013
#print axioms block014
#print axioms block015

end UniformSixRelaxationProbe.SavedFourSeedLift
