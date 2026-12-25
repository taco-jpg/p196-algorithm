import P196.UniformSixRelaxationProbe.SavedSixSuccessorTables

namespace UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block02
open SavedFiveHistorySeedCoverage SavedSixSuccessorCoverage SavedFourHistoryTables SavedSixSuccessorTables
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem start_008 : Block16 (StartRow D S) 8 := by decide

theorem successor_008 : Block16 (SuccessorRow D S) 8 := by decide

theorem start_009 : Block16 (StartRow D S) 9 := by decide

theorem successor_009 : Block16 (SuccessorRow D S) 9 := by decide

theorem start_010 : Block16 (StartRow D S) 10 := by decide

theorem successor_010 : Block16 (SuccessorRow D S) 10 := by decide

theorem start_011 : Block16 (StartRow D S) 11 := by decide

theorem successor_011 : Block16 (SuccessorRow D S) 11 := by decide

#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block02.start_008
#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block02.successor_008
#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block02.start_009
#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block02.successor_009
#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block02.start_010
#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block02.successor_010
#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block02.start_011
#print axioms UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block02.successor_011
end UniformSixRelaxationProbe.SavedSixSuccessorCertificate.Block02
