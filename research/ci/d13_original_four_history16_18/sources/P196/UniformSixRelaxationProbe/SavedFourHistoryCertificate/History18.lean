import P196.UniformSixRelaxationProbe.SavedFourHistoryCertificateChecks

namespace UniformSixRelaxationProbe.SavedFourHistoryCertificate.History18
open SavedFiveHistorySeedCoverage SavedFourHistoryTables SavedFourHistoryIndexedChecks
open SavedFourHistoryCertificateChecks
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem row_2304 : HistoryCheck (historyOfNat 2304) := by decide

private theorem row_2305 : HistoryCheck (historyOfNat 2305) := by decide

private theorem row_2306 : HistoryCheck (historyOfNat 2306) := by decide

private theorem row_2307 : HistoryCheck (historyOfNat 2307) := by decide

private theorem row_2308 : HistoryCheck (historyOfNat 2308) := by decide

private theorem row_2309 : HistoryCheck (historyOfNat 2309) := by decide

private theorem row_2310 : HistoryCheck (historyOfNat 2310) := by decide

private theorem row_2311 : HistoryCheck (historyOfNat 2311) := by decide

private theorem row_2312 : HistoryCheck (historyOfNat 2312) := by decide

private theorem row_2313 : HistoryCheck (historyOfNat 2313) := by decide

theorem block_144 : Block16 HistoryCheck 144 :=
  Fin.cases (row_2304) (Fin.cases (row_2305) (Fin.cases (row_2306) (Fin.cases (row_2307) (Fin.cases (row_2308) (Fin.cases (row_2309) (Fin.cases (row_2310) (Fin.cases (row_2311) (Fin.cases (row_2312) (Fin.cases (row_2313) (Fin.cases (True.intro) (Fin.cases (True.intro) (Fin.cases (True.intro) (Fin.cases (True.intro) (Fin.cases (True.intro) (Fin.cases (True.intro) (fun j => Fin.elim0 j))))))))))))))))

theorem checked : ∀ j : Fin 1, Block16 HistoryCheck (144+j.val) :=
  Fin.cases (block_144) (fun j => Fin.elim0 j)

#print axioms checked
end UniformSixRelaxationProbe.SavedFourHistoryCertificate.History18
