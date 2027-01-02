import P196.Actual196NongrowthAdjacency.NonfullBSelectedEarlierFourteenParentRanks
import Lean.PrivateName

namespace NonfullBSelectedEarlierFourteenParentRanksAudit

open SevenColumn SevenColumn.Certificate
open P196.Actual196NongrowthAdjacency.NonfullBSelectedEarlierFourteenParentRanks
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

macro "selectedW2Original[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBSelectedEarlierFourteenParentRanks
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBSelectedEarlierFourteenParentRanks
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

def audited_rejectedParents : List Word := rejectedParents
def audited_survivingParents : List Word := survivingParents

theorem audited_all_rows_checked :
    CheckedRows selectedW2Original[rankTree] (fastLongPred 14) := by
  exact selectedW2Original[all_rows_checked]

theorem audited_initials :
    rejectedParents.all (checkInitial selectedW2Original[rankTree] 3) = true := by
  exact selectedW2Original[initials]

theorem audited_parent_partition :
    (fastLongPred 14 [1,6,9,11,9,4,1,14,11,17,4,5,7,10]).all
      (fun p => decide (p ∈ rejectedParents ∨ p ∈ survivingParents)) = true := by
  exact selectedW2Original[parent_partition]

example
    (n : Nat) (p q : Word) (rejected : p ∈ rejectedParents)
    (path : BackPath (LongEdge 14) n p q) : n≤3 := by
  exact rejected_parent_paths_bound n p q rejected path

example
    (p : Word)
    (edge : LongEdge 14 [1,6,9,11,9,4,1,14,11,17,4,5,7,10] p) :
    p ∈ rejectedParents ∨ p ∈ survivingParents := by
  exact w2_parent_alternatives p edge

#check audited_rejectedParents
#print axioms audited_rejectedParents
#check audited_survivingParents
#print axioms audited_survivingParents
#check audited_all_rows_checked
#print axioms audited_all_rows_checked
#check audited_initials
#print axioms audited_initials
#check audited_parent_partition
#print axioms audited_parent_partition
#check P196.Actual196NongrowthAdjacency.NonfullBSelectedEarlierFourteenParentRanks.rejected_parent_paths_bound
#print axioms P196.Actual196NongrowthAdjacency.NonfullBSelectedEarlierFourteenParentRanks.rejected_parent_paths_bound
#check P196.Actual196NongrowthAdjacency.NonfullBSelectedEarlierFourteenParentRanks.w2_parent_alternatives
#print axioms P196.Actual196NongrowthAdjacency.NonfullBSelectedEarlierFourteenParentRanks.w2_parent_alternatives

end NonfullBSelectedEarlierFourteenParentRanksAudit
