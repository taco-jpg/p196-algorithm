import P196.UniformSixRelaxationProbe.SavedSixSuccessorTables

namespace UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block03
open SavedFiveHistorySeedCoverage SavedSixSuccessorCoverage SavedFourHistoryTables SavedSixSuccessorTables
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem start_012 : Block16 (StartRow D S) 12 := by decide

theorem successor_012 : Block16 (SuccessorRow D S) 12 := by decide

theorem start_013 : Block16 (StartRow D S) 13 := by decide

theorem successor_013 : Block16 (SuccessorRow D S) 13 := by decide

theorem start_014 : Block16 (StartRow D S) 14 := by decide

theorem successor_014 : Block16 (SuccessorRow D S) 14 := by decide

theorem start_015 : Block16 (StartRow D S) 15 := by decide

theorem successor_015 : Block16 (SuccessorRow D S) 15 := by decide

#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block03.start_012
#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block03.successor_012
#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block03.start_013
#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block03.successor_013
#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block03.start_014
#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block03.successor_014
#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block03.start_015
#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block03.successor_015
end UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block03
