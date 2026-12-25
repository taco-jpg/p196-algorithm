import P196.UniformSixRelaxationProbe.SavedSixSuccessorTables

namespace UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block45
open SavedFiveHistorySeedCoverage SavedSixSuccessorCoverage SavedFourHistoryTables SavedSixSuccessorTables
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem start_180 : Block16 (StartRow D S) 180 := by decide

theorem successor_180 : Block16 (SuccessorRow D S) 180 := by decide

theorem start_181 : Block16 (StartRow D S) 181 := by decide

theorem successor_181 : Block16 (SuccessorRow D S) 181 := by decide

#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block45.start_180
#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block45.successor_180
#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block45.start_181
#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block45.successor_181
end UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block45
