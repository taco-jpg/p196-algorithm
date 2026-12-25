import P196.UniformSixRelaxationProbe.SavedFourHistoryCertificateChecks

namespace UniformSixRelaxationProbe.SavedFourHistoryCertificate.Base02
open SavedFiveHistorySeedCoverage SavedFourHistoryTables SavedFourHistoryIndexedChecks
open SavedFourHistoryCertificateChecks
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem row_064 : FourLookupCheck D fourIndex (baseOfNat 64) := by decide

private theorem row_065 : FourLookupCheck D fourIndex (baseOfNat 65) := by decide

private theorem row_066 : FourLookupCheck D fourIndex (baseOfNat 66) := by decide

private theorem row_067 : FourLookupCheck D fourIndex (baseOfNat 67) := by decide

private theorem row_068 : FourLookupCheck D fourIndex (baseOfNat 68) := by decide

private theorem row_069 : FourLookupCheck D fourIndex (baseOfNat 69) := by decide

private theorem row_070 : FourLookupCheck D fourIndex (baseOfNat 70) := by decide

private theorem row_071 : FourLookupCheck D fourIndex (baseOfNat 71) := by decide

private theorem row_072 : FourLookupCheck D fourIndex (baseOfNat 72) := by decide

private theorem row_073 : FourLookupCheck D fourIndex (baseOfNat 73) := by decide

private theorem row_074 : FourLookupCheck D fourIndex (baseOfNat 74) := by decide

private theorem row_075 : FourLookupCheck D fourIndex (baseOfNat 75) := by decide

private theorem row_076 : FourLookupCheck D fourIndex (baseOfNat 76) := by decide

private theorem row_077 : FourLookupCheck D fourIndex (baseOfNat 77) := by decide

private theorem row_078 : FourLookupCheck D fourIndex (baseOfNat 78) := by decide

private theorem row_079 : FourLookupCheck D fourIndex (baseOfNat 79) := by decide

private theorem row_080 : FourLookupCheck D fourIndex (baseOfNat 80) := by decide

private theorem row_081 : FourLookupCheck D fourIndex (baseOfNat 81) := by decide

private theorem row_082 : FourLookupCheck D fourIndex (baseOfNat 82) := by decide

private theorem row_083 : FourLookupCheck D fourIndex (baseOfNat 83) := by decide

private theorem row_084 : FourLookupCheck D fourIndex (baseOfNat 84) := by decide

private theorem row_085 : FourLookupCheck D fourIndex (baseOfNat 85) := by decide

private theorem row_086 : FourLookupCheck D fourIndex (baseOfNat 86) := by decide

private theorem row_087 : FourLookupCheck D fourIndex (baseOfNat 87) := by decide

private theorem row_088 : FourLookupCheck D fourIndex (baseOfNat 88) := by decide

private theorem row_089 : FourLookupCheck D fourIndex (baseOfNat 89) := by decide

private theorem row_090 : FourLookupCheck D fourIndex (baseOfNat 90) := by decide

private theorem row_091 : FourLookupCheck D fourIndex (baseOfNat 91) := by decide

private theorem row_092 : FourLookupCheck D fourIndex (baseOfNat 92) := by decide

private theorem row_093 : FourLookupCheck D fourIndex (baseOfNat 93) := by decide

private theorem row_094 : FourLookupCheck D fourIndex (baseOfNat 94) := by decide

private theorem row_095 : FourLookupCheck D fourIndex (baseOfNat 95) := by decide

theorem block_004 : Block16 (FourLookupCheck D fourIndex) 4 :=
  Fin.cases (row_064) (Fin.cases (row_065) (Fin.cases (row_066) (Fin.cases (row_067) (Fin.cases (row_068) (Fin.cases (row_069) (Fin.cases (row_070) (Fin.cases (row_071) (Fin.cases (row_072) (Fin.cases (row_073) (Fin.cases (row_074) (Fin.cases (row_075) (Fin.cases (row_076) (Fin.cases (row_077) (Fin.cases (row_078) (Fin.cases (row_079) (fun j => Fin.elim0 j))))))))))))))))

theorem block_005 : Block16 (FourLookupCheck D fourIndex) 5 :=
  Fin.cases (row_080) (Fin.cases (row_081) (Fin.cases (row_082) (Fin.cases (row_083) (Fin.cases (row_084) (Fin.cases (row_085) (Fin.cases (row_086) (Fin.cases (row_087) (Fin.cases (row_088) (Fin.cases (row_089) (Fin.cases (row_090) (Fin.cases (row_091) (Fin.cases (row_092) (Fin.cases (row_093) (Fin.cases (row_094) (Fin.cases (row_095) (fun j => Fin.elim0 j))))))))))))))))

theorem checked : ∀ j : Fin 2, Block16 (FourLookupCheck D fourIndex) (4+j.val) :=
  Fin.cases (block_004) (Fin.cases (block_005) (fun j => Fin.elim0 j))

#print axioms checked
end UniformSixRelaxationProbe.SavedFourHistoryCertificate.Base02
