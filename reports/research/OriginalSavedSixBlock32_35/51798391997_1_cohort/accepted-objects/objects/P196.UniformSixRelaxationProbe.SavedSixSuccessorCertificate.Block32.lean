import P196.UniformSixRelaxationProbe.SavedSixSuccessorTables

namespace UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block32
open SavedFiveHistorySeedCoverage SavedSixSuccessorCoverage SavedFourHistoryTables SavedSixSuccessorTables
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem start_128 : Block16 (StartRow D S) 128 := by decide

theorem successor_128 : Block16 (SuccessorRow D S) 128 := by decide

theorem start_129 : Block16 (StartRow D S) 129 := by decide

theorem successor_129 : Block16 (SuccessorRow D S) 129 := by decide

theorem start_130 : Block16 (StartRow D S) 130 := by decide

theorem successor_130 : Block16 (SuccessorRow D S) 130 := by decide

theorem start_131 : Block16 (StartRow D S) 131 := by decide

theorem successor_131 : Block16 (SuccessorRow D S) 131 := by decide

#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block32.start_128
#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block32.successor_128
#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block32.start_129
#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block32.successor_129
#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block32.start_130
#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block32.successor_130
#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block32.start_131
#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block32.successor_131
end UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block32
