import P196.Actual196NongrowthAdjacency.NonfullBCorrelatedEarlierFourteenRankBound
import Lean.PrivateName

open SevenColumn SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false

namespace NonfullBCorrelatedEarlierFourteenRankBoundAudit

macro "correlatedEarlierRankOwn[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBCorrelatedEarlierFourteenRankBound
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBCorrelatedEarlierFourteenRankBound
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem audited_all_rows_checked :
    CheckedRows correlatedEarlierRankOwn[rankTree] (fastLongPred 14) :=
  correlatedEarlierRankOwn[all_rows_checked]
#check audited_all_rows_checked
#print axioms audited_all_rows_checked

private theorem audited_initials :
    (correlatedEarlierRankOwn[initialWords]).all
      (checkInitial correlatedEarlierRankOwn[rankTree] 0) = true :=
  correlatedEarlierRankOwn[initials]
#check audited_initials
#print axioms audited_initials

example : correlatedEarlierRankOwn[initialWords] =
    [[1,6,9,11,9,4,1,9,12,7,4,15,7,0],
     [1,6,9,11,9,4,1,14,11,17,9,4,17,9]] := rfl

example
    (n : Nat) (p q : Word)
    (choice : p=[1,6,9,11,9,4,1,9,12,7,4,15,7,0] ∨ p=[1,6,9,11,9,4,1,14,11,17,9,4,17,9])
    (path : BackPath (LongEdge 14) n p q) : n≤0 :=
  @P196.Actual196NongrowthAdjacency.NonfullBCorrelatedEarlierFourteenRankBound.correlated_earlier_fourteen_paths_bound n p q choice path

#check P196.Actual196NongrowthAdjacency.NonfullBCorrelatedEarlierFourteenRankBound.correlated_earlier_fourteen_paths_bound
#print axioms P196.Actual196NongrowthAdjacency.NonfullBCorrelatedEarlierFourteenRankBound.correlated_earlier_fourteen_paths_bound
end NonfullBCorrelatedEarlierFourteenRankBoundAudit
