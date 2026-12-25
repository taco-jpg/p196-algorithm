import P196.UniformSixRelaxationProbe.SavedSixSuccessorTables

namespace UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block01
open SavedFiveHistorySeedCoverage SavedSixSuccessorCoverage SavedFourHistoryTables SavedSixSuccessorTables
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem start_004 : Block16 (StartRow D S) 4 := by decide

theorem successor_004 : Block16 (SuccessorRow D S) 4 := by decide

theorem start_005 : Block16 (StartRow D S) 5 := by decide

theorem successor_005 : Block16 (SuccessorRow D S) 5 := by decide

theorem start_006 : Block16 (StartRow D S) 6 := by decide

theorem successor_006 : Block16 (SuccessorRow D S) 6 := by decide

theorem start_007 : Block16 (StartRow D S) 7 := by decide

theorem successor_007 : Block16 (SuccessorRow D S) 7 := by decide

#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block01.start_004
#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block01.successor_004
#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block01.start_005
#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block01.successor_005
#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block01.start_006
#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block01.successor_006
#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block01.start_007
#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block01.successor_007
end UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block01
