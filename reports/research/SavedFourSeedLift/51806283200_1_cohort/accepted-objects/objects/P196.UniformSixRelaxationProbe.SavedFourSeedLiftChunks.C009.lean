import P196.UniformSixRelaxationProbe.SavedFourSeedLiftDefinitions

/-! Independent closed certificates for original source rows
2304 through 2313. Each declaration checks at most16
rows. Out-of-domain positions of the final block are True by BoundedAt. -/
namespace UniformSixRelaxationProbe.SavedFourSeedLift

open SavedFiveHistorySeedCoverage RetainedFourArrowSavedFive

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem block144 : Block16 RowCertified 144 := by
  decide +kernel

#print axioms block144

end UniformSixRelaxationProbe.SavedFourSeedLift
