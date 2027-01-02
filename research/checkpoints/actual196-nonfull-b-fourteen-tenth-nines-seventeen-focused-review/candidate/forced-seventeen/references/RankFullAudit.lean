import P196.Actual196NongrowthAdjacency.NonfullBFourteenEightZeroTenthRankBound
import Lean.PrivateName

open SevenColumn SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false

namespace NonfullBFourteenEightZeroTenthRankBoundAudit

macro "eightZeroRankOwn[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBFourteenEightZeroTenthRankBound
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBFourteenEightZeroTenthRankBound
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem audited_all_rows_checked :
    CheckedRows eightZeroRankOwn[rankTree] (fastLongPred 10) :=
  eightZeroRankOwn[all_rows_checked]
#check audited_all_rows_checked
#print axioms audited_all_rows_checked

private theorem audited_initials :
    (eightZeroRankOwn[initialWords]).all (checkInitial eightZeroRankOwn[rankTree] 0) = true :=
  eightZeroRankOwn[initials]
#check audited_initials
#print axioms audited_initials

example : eightZeroRankOwn[initialWords] =
  [
    [10,12,18,11,17,17,14,8,0,2],
    [10,12,18,11,17,17,14,8,0,3],
    [10,12,18,11,17,17,14,8,0,4],
    [10,12,18,11,17,17,14,8,0,11],
    [10,12,18,11,17,17,14,8,0,12],
    [10,12,18,11,17,17,14,8,0,13]] := rfl

example
    (n c : Nat) (q : List Nat)
    (choice : (c=2 ∨ c=3 ∨ c=4 ∨ c=11 ∨ c=12 ∨ c=13))
    (path : BackPath (LongEdge 10) n [10,12,18,11,17,17,14,8,0,c] q) : n≤0 :=
  P196.Actual196NongrowthAdjacency.NonfullBFourteenEightZeroTenthRankBound.fourteen_eight_zero_tenth_paths_bound n c q choice path

#check P196.Actual196NongrowthAdjacency.NonfullBFourteenEightZeroTenthRankBound.fourteen_eight_zero_tenth_paths_bound
#print axioms P196.Actual196NongrowthAdjacency.NonfullBFourteenEightZeroTenthRankBound.fourteen_eight_zero_tenth_paths_bound
end NonfullBFourteenEightZeroTenthRankBoundAudit
