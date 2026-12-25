import P196.UniformSixRelaxationProbe.SavedFourHistoryCertificateChecks

namespace UniformSixRelaxationProbe.SavedFourHistoryCertificate.Base03
open SavedFiveHistorySeedCoverage SavedFourHistoryTables SavedFourHistoryIndexedChecks
open SavedFourHistoryCertificateChecks
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem row_096 : FourLookupCheck D fourIndex (baseOfNat 96) := by decide

private theorem row_097 : FourLookupCheck D fourIndex (baseOfNat 97) := by decide

private theorem row_098 : FourLookupCheck D fourIndex (baseOfNat 98) := by decide

private theorem row_099 : FourLookupCheck D fourIndex (baseOfNat 99) := by decide

private theorem row_100 : FourLookupCheck D fourIndex (baseOfNat 100) := by decide

private theorem row_101 : FourLookupCheck D fourIndex (baseOfNat 101) := by decide

private theorem row_102 : FourLookupCheck D fourIndex (baseOfNat 102) := by decide

private theorem row_103 : FourLookupCheck D fourIndex (baseOfNat 103) := by decide

private theorem row_104 : FourLookupCheck D fourIndex (baseOfNat 104) := by decide

private theorem row_105 : FourLookupCheck D fourIndex (baseOfNat 105) := by decide

private theorem row_106 : FourLookupCheck D fourIndex (baseOfNat 106) := by decide

private theorem row_107 : FourLookupCheck D fourIndex (baseOfNat 107) := by decide

private theorem row_108 : FourLookupCheck D fourIndex (baseOfNat 108) := by decide

private theorem row_109 : FourLookupCheck D fourIndex (baseOfNat 109) := by decide

private theorem row_110 : FourLookupCheck D fourIndex (baseOfNat 110) := by decide

private theorem row_111 : FourLookupCheck D fourIndex (baseOfNat 111) := by decide

private theorem row_112 : FourLookupCheck D fourIndex (baseOfNat 112) := by decide

private theorem row_113 : FourLookupCheck D fourIndex (baseOfNat 113) := by decide

private theorem row_114 : FourLookupCheck D fourIndex (baseOfNat 114) := by decide

private theorem row_115 : FourLookupCheck D fourIndex (baseOfNat 115) := by decide

private theorem row_116 : FourLookupCheck D fourIndex (baseOfNat 116) := by decide

private theorem row_117 : FourLookupCheck D fourIndex (baseOfNat 117) := by decide

private theorem row_118 : FourLookupCheck D fourIndex (baseOfNat 118) := by decide

private theorem row_119 : FourLookupCheck D fourIndex (baseOfNat 119) := by decide

private theorem row_120 : FourLookupCheck D fourIndex (baseOfNat 120) := by decide

private theorem row_121 : FourLookupCheck D fourIndex (baseOfNat 121) := by decide

private theorem row_122 : FourLookupCheck D fourIndex (baseOfNat 122) := by decide

private theorem row_123 : FourLookupCheck D fourIndex (baseOfNat 123) := by decide

private theorem row_124 : FourLookupCheck D fourIndex (baseOfNat 124) := by decide

private theorem row_125 : FourLookupCheck D fourIndex (baseOfNat 125) := by decide

private theorem row_126 : FourLookupCheck D fourIndex (baseOfNat 126) := by decide

private theorem row_127 : FourLookupCheck D fourIndex (baseOfNat 127) := by decide

theorem block_006 : Block16 (FourLookupCheck D fourIndex) 6 :=
  Fin.cases (row_096) (Fin.cases (row_097) (Fin.cases (row_098) (Fin.cases (row_099) (Fin.cases (row_100) (Fin.cases (row_101) (Fin.cases (row_102) (Fin.cases (row_103) (Fin.cases (row_104) (Fin.cases (row_105) (Fin.cases (row_106) (Fin.cases (row_107) (Fin.cases (row_108) (Fin.cases (row_109) (Fin.cases (row_110) (Fin.cases (row_111) (fun j => Fin.elim0 j))))))))))))))))

theorem block_007 : Block16 (FourLookupCheck D fourIndex) 7 :=
  Fin.cases (row_112) (Fin.cases (row_113) (Fin.cases (row_114) (Fin.cases (row_115) (Fin.cases (row_116) (Fin.cases (row_117) (Fin.cases (row_118) (Fin.cases (row_119) (Fin.cases (row_120) (Fin.cases (row_121) (Fin.cases (row_122) (Fin.cases (row_123) (Fin.cases (row_124) (Fin.cases (row_125) (Fin.cases (row_126) (Fin.cases (row_127) (fun j => Fin.elim0 j))))))))))))))))

theorem checked : ∀ j : Fin 2, Block16 (FourLookupCheck D fourIndex) (6+j.val) :=
  Fin.cases (block_006) (Fin.cases (block_007) (fun j => Fin.elim0 j))

#print axioms checked
end UniformSixRelaxationProbe.SavedFourHistoryCertificate.Base03
