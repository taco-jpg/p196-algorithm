import P196.UniformSixRelaxationProbe.SavedSixSuccessorTables

namespace UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block00
open SavedFiveHistorySeedCoverage SavedSixSuccessorCoverage SavedFourHistoryTables SavedSixSuccessorTables
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem start_000 : Block16 (StartRow D S) 0 := by decide

theorem successor_000 : Block16 (SuccessorRow D S) 0 := by decide

theorem start_001 : Block16 (StartRow D S) 1 := by decide

theorem successor_001 : Block16 (SuccessorRow D S) 1 := by decide

theorem start_002 : Block16 (StartRow D S) 2 := by decide

theorem successor_002 : Block16 (SuccessorRow D S) 2 := by decide

theorem start_003 : Block16 (StartRow D S) 3 := by decide

theorem successor_003 : Block16 (SuccessorRow D S) 3 := by decide

#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block00.start_000
#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block00.successor_000
#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block00.start_001
#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block00.successor_001
#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block00.start_002
#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block00.successor_002
#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block00.start_003
#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block00.successor_003
end UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block00
