import P196.UniformSixRelaxationProbe.SavedSixSuccessorTables

namespace UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block16
open SavedFiveHistorySeedCoverage SavedSixSuccessorCoverage SavedFourHistoryTables SavedSixSuccessorTables
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem start_064 : Block16 (StartRow D S) 64 := by decide

theorem successor_064 : Block16 (SuccessorRow D S) 64 := by decide

theorem start_065 : Block16 (StartRow D S) 65 := by decide

theorem successor_065 : Block16 (SuccessorRow D S) 65 := by decide

theorem start_066 : Block16 (StartRow D S) 66 := by decide

theorem successor_066 : Block16 (SuccessorRow D S) 66 := by decide

theorem start_067 : Block16 (StartRow D S) 67 := by decide

theorem successor_067 : Block16 (SuccessorRow D S) 67 := by decide

#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block16.start_064
#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block16.successor_064
#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block16.start_065
#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block16.successor_065
#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block16.start_066
#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block16.successor_066
#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block16.start_067
#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block16.successor_067
end UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block16
