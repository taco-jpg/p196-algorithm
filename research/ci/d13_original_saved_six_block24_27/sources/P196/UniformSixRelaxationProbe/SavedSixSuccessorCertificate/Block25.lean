import P196.UniformSixRelaxationProbe.SavedSixSuccessorTables

namespace UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block25
open SavedFiveHistorySeedCoverage SavedSixSuccessorCoverage SavedFourHistoryTables SavedSixSuccessorTables
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem start_100 : Block16 (StartRow D S) 100 := by decide

theorem successor_100 : Block16 (SuccessorRow D S) 100 := by decide

theorem start_101 : Block16 (StartRow D S) 101 := by decide

theorem successor_101 : Block16 (SuccessorRow D S) 101 := by decide

theorem start_102 : Block16 (StartRow D S) 102 := by decide

theorem successor_102 : Block16 (SuccessorRow D S) 102 := by decide

theorem start_103 : Block16 (StartRow D S) 103 := by decide

theorem successor_103 : Block16 (SuccessorRow D S) 103 := by decide

#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block25.start_100
#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block25.successor_100
#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block25.start_101
#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block25.successor_101
#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block25.start_102
#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block25.successor_102
#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block25.start_103
#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block25.successor_103
end UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block25
