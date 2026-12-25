import P196.UniformSixRelaxationProbe.SavedFourHistoryTables
import P196.UniformSixRelaxationProbe.SavedFourHistoryIndexedChecks

namespace UniformSixRelaxationProbe.SavedFourHistoryCertificateChecks
open SavedFiveHistorySeedCoverage SavedFourHistoryTables SavedFourHistoryIndexedChecks
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def FourDataCheck (u : HistoryId) : Prop :=
  encodeFour (D.four u)=fourRaw u.val ∧
  (D.fourOutgoing u).all (fun v => decide (v<2314))=true

def CaseDataCheck (i : CaseId) : Prop :=
  encodePorts (D.cases i).inputs=(caseRaw i.val).1

def SeedDataCheck (q : SeedId) : Prop :=
  (D.seed q).source.val=(seedRaw q.val).1 ∧
  (D.seed q).target.val=(seedRaw q.val).2.1 ∧
  encodeFive (D.seed q).word=(seedRaw q.val).2.2

def HistoryCheck (u : HistoryId) : Prop :=
  FourDataCheck u ∧ CatalogLookupCheck D caseIndex u ∧ ArrowLookupCheck D caseIndex u

def CaseCheck (i : CaseId) : Prop :=
  CaseDataCheck i ∧ caseIndex (D.cases i).inputs=i ∧ CatalogNegativeRow D i

instance (u : HistoryId) : Decidable (HistoryCheck u) := by
  unfold HistoryCheck FourDataCheck
  infer_instance
instance (i : CaseId) : Decidable (CaseDataCheck i) := by
  unfold CaseDataCheck
  infer_instance
instance (q : SeedId) : Decidable (SeedDataCheck q) := by
  unfold SeedDataCheck
  infer_instance

#print axioms HistoryCheck
#print axioms CaseCheck
#print axioms SeedDataCheck
end UniformSixRelaxationProbe.SavedFourHistoryCertificateChecks
