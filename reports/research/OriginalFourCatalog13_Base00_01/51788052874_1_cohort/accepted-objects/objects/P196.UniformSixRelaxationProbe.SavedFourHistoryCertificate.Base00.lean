import P196.UniformSixRelaxationProbe.SavedFourHistoryCertificateChecks

namespace UniformSixRelaxationProbe.SavedFourHistoryCertificate.Base00
open SavedFiveHistorySeedCoverage SavedFourHistoryTables SavedFourHistoryIndexedChecks
open SavedFourHistoryCertificateChecks
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem row_000 : FourLookupCheck D fourIndex (baseOfNat 0) := by decide

private theorem row_001 : FourLookupCheck D fourIndex (baseOfNat 1) := by decide

private theorem row_002 : FourLookupCheck D fourIndex (baseOfNat 2) := by decide

private theorem row_003 : FourLookupCheck D fourIndex (baseOfNat 3) := by decide

private theorem row_004 : FourLookupCheck D fourIndex (baseOfNat 4) := by decide

private theorem row_005 : FourLookupCheck D fourIndex (baseOfNat 5) := by decide

private theorem row_006 : FourLookupCheck D fourIndex (baseOfNat 6) := by decide

private theorem row_007 : FourLookupCheck D fourIndex (baseOfNat 7) := by decide

private theorem row_008 : FourLookupCheck D fourIndex (baseOfNat 8) := by decide

private theorem row_009 : FourLookupCheck D fourIndex (baseOfNat 9) := by decide

private theorem row_010 : FourLookupCheck D fourIndex (baseOfNat 10) := by decide

private theorem row_011 : FourLookupCheck D fourIndex (baseOfNat 11) := by decide

private theorem row_012 : FourLookupCheck D fourIndex (baseOfNat 12) := by decide

private theorem row_013 : FourLookupCheck D fourIndex (baseOfNat 13) := by decide

private theorem row_014 : FourLookupCheck D fourIndex (baseOfNat 14) := by decide

private theorem row_015 : FourLookupCheck D fourIndex (baseOfNat 15) := by decide

private theorem row_016 : FourLookupCheck D fourIndex (baseOfNat 16) := by decide

private theorem row_017 : FourLookupCheck D fourIndex (baseOfNat 17) := by decide

private theorem row_018 : FourLookupCheck D fourIndex (baseOfNat 18) := by decide

private theorem row_019 : FourLookupCheck D fourIndex (baseOfNat 19) := by decide

private theorem row_020 : FourLookupCheck D fourIndex (baseOfNat 20) := by decide

private theorem row_021 : FourLookupCheck D fourIndex (baseOfNat 21) := by decide

private theorem row_022 : FourLookupCheck D fourIndex (baseOfNat 22) := by decide

private theorem row_023 : FourLookupCheck D fourIndex (baseOfNat 23) := by decide

private theorem row_024 : FourLookupCheck D fourIndex (baseOfNat 24) := by decide

private theorem row_025 : FourLookupCheck D fourIndex (baseOfNat 25) := by decide

private theorem row_026 : FourLookupCheck D fourIndex (baseOfNat 26) := by decide

private theorem row_027 : FourLookupCheck D fourIndex (baseOfNat 27) := by decide

private theorem row_028 : FourLookupCheck D fourIndex (baseOfNat 28) := by decide

private theorem row_029 : FourLookupCheck D fourIndex (baseOfNat 29) := by decide

private theorem row_030 : FourLookupCheck D fourIndex (baseOfNat 30) := by decide

private theorem row_031 : FourLookupCheck D fourIndex (baseOfNat 31) := by decide

theorem block_000 : Block16 (FourLookupCheck D fourIndex) 0 :=
  Fin.cases (row_000) (Fin.cases (row_001) (Fin.cases (row_002) (Fin.cases (row_003) (Fin.cases (row_004) (Fin.cases (row_005) (Fin.cases (row_006) (Fin.cases (row_007) (Fin.cases (row_008) (Fin.cases (row_009) (Fin.cases (row_010) (Fin.cases (row_011) (Fin.cases (row_012) (Fin.cases (row_013) (Fin.cases (row_014) (Fin.cases (row_015) (fun j => Fin.elim0 j))))))))))))))))

theorem block_001 : Block16 (FourLookupCheck D fourIndex) 1 :=
  Fin.cases (row_016) (Fin.cases (row_017) (Fin.cases (row_018) (Fin.cases (row_019) (Fin.cases (row_020) (Fin.cases (row_021) (Fin.cases (row_022) (Fin.cases (row_023) (Fin.cases (row_024) (Fin.cases (row_025) (Fin.cases (row_026) (Fin.cases (row_027) (Fin.cases (row_028) (Fin.cases (row_029) (Fin.cases (row_030) (Fin.cases (row_031) (fun j => Fin.elim0 j))))))))))))))))

theorem checked : ∀ j : Fin 2, Block16 (FourLookupCheck D fourIndex) (0+j.val) :=
  Fin.cases (block_000) (Fin.cases (block_001) (fun j => Fin.elim0 j))

#print axioms checked
end UniformSixRelaxationProbe.SavedFourHistoryCertificate.Base00
