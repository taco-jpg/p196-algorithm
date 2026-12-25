import P196.UniformSixRelaxationProbe.SavedFourHistoryCertificateChecks

namespace UniformSixRelaxationProbe.SavedFourHistoryCertificate.Base01
open SavedFiveHistorySeedCoverage SavedFourHistoryTables SavedFourHistoryIndexedChecks
open SavedFourHistoryCertificateChecks
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem row_032 : FourLookupCheck D fourIndex (baseOfNat 32) := by decide

private theorem row_033 : FourLookupCheck D fourIndex (baseOfNat 33) := by decide

private theorem row_034 : FourLookupCheck D fourIndex (baseOfNat 34) := by decide

private theorem row_035 : FourLookupCheck D fourIndex (baseOfNat 35) := by decide

private theorem row_036 : FourLookupCheck D fourIndex (baseOfNat 36) := by decide

private theorem row_037 : FourLookupCheck D fourIndex (baseOfNat 37) := by decide

private theorem row_038 : FourLookupCheck D fourIndex (baseOfNat 38) := by decide

private theorem row_039 : FourLookupCheck D fourIndex (baseOfNat 39) := by decide

private theorem row_040 : FourLookupCheck D fourIndex (baseOfNat 40) := by decide

private theorem row_041 : FourLookupCheck D fourIndex (baseOfNat 41) := by decide

private theorem row_042 : FourLookupCheck D fourIndex (baseOfNat 42) := by decide

private theorem row_043 : FourLookupCheck D fourIndex (baseOfNat 43) := by decide

private theorem row_044 : FourLookupCheck D fourIndex (baseOfNat 44) := by decide

private theorem row_045 : FourLookupCheck D fourIndex (baseOfNat 45) := by decide

private theorem row_046 : FourLookupCheck D fourIndex (baseOfNat 46) := by decide

private theorem row_047 : FourLookupCheck D fourIndex (baseOfNat 47) := by decide

private theorem row_048 : FourLookupCheck D fourIndex (baseOfNat 48) := by decide

private theorem row_049 : FourLookupCheck D fourIndex (baseOfNat 49) := by decide

private theorem row_050 : FourLookupCheck D fourIndex (baseOfNat 50) := by decide

private theorem row_051 : FourLookupCheck D fourIndex (baseOfNat 51) := by decide

private theorem row_052 : FourLookupCheck D fourIndex (baseOfNat 52) := by decide

private theorem row_053 : FourLookupCheck D fourIndex (baseOfNat 53) := by decide

private theorem row_054 : FourLookupCheck D fourIndex (baseOfNat 54) := by decide

private theorem row_055 : FourLookupCheck D fourIndex (baseOfNat 55) := by decide

private theorem row_056 : FourLookupCheck D fourIndex (baseOfNat 56) := by decide

private theorem row_057 : FourLookupCheck D fourIndex (baseOfNat 57) := by decide

private theorem row_058 : FourLookupCheck D fourIndex (baseOfNat 58) := by decide

private theorem row_059 : FourLookupCheck D fourIndex (baseOfNat 59) := by decide

private theorem row_060 : FourLookupCheck D fourIndex (baseOfNat 60) := by decide

private theorem row_061 : FourLookupCheck D fourIndex (baseOfNat 61) := by decide

private theorem row_062 : FourLookupCheck D fourIndex (baseOfNat 62) := by decide

private theorem row_063 : FourLookupCheck D fourIndex (baseOfNat 63) := by decide

theorem block_002 : Block16 (FourLookupCheck D fourIndex) 2 :=
  Fin.cases (row_032) (Fin.cases (row_033) (Fin.cases (row_034) (Fin.cases (row_035) (Fin.cases (row_036) (Fin.cases (row_037) (Fin.cases (row_038) (Fin.cases (row_039) (Fin.cases (row_040) (Fin.cases (row_041) (Fin.cases (row_042) (Fin.cases (row_043) (Fin.cases (row_044) (Fin.cases (row_045) (Fin.cases (row_046) (Fin.cases (row_047) (fun j => Fin.elim0 j))))))))))))))))

theorem block_003 : Block16 (FourLookupCheck D fourIndex) 3 :=
  Fin.cases (row_048) (Fin.cases (row_049) (Fin.cases (row_050) (Fin.cases (row_051) (Fin.cases (row_052) (Fin.cases (row_053) (Fin.cases (row_054) (Fin.cases (row_055) (Fin.cases (row_056) (Fin.cases (row_057) (Fin.cases (row_058) (Fin.cases (row_059) (Fin.cases (row_060) (Fin.cases (row_061) (Fin.cases (row_062) (Fin.cases (row_063) (fun j => Fin.elim0 j))))))))))))))))

theorem checked : ∀ j : Fin 2, Block16 (FourLookupCheck D fourIndex) (2+j.val) :=
  Fin.cases (block_002) (Fin.cases (block_003) (fun j => Fin.elim0 j))

#print axioms checked
end UniformSixRelaxationProbe.SavedFourHistoryCertificate.Base01
