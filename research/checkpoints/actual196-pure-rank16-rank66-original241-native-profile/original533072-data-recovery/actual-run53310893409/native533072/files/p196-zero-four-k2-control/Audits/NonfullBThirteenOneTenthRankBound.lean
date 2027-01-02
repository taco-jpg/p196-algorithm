import P196.Actual196NongrowthAdjacency.NonfullBThirteenOneTenthRankBound
import Lean.PrivateName

open SevenColumn SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false

namespace NonfullBThirteenOneTenthRankBoundAudit

macro "oneTenRankOwn[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBThirteenOneTenthRankBound
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBThirteenOneTenthRankBound
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem audited_all_rows_checked :
    CheckedRows oneTenRankOwn[rankTree] (fastLongPred 10) :=
  oneTenRankOwn[all_rows_checked]

#check audited_all_rows_checked
#print axioms audited_all_rows_checked

private theorem audited_initials :
    (oneTenRankOwn[initialWords]).all (checkInitial oneTenRankOwn[rankTree] 3) = true :=
  oneTenRankOwn[initials]

#check audited_initials
#print axioms audited_initials

example : oneTenRankOwn[initialWords] =
  [
    [10,12,18,11,17,17,13,5,9,3],
    [10,12,18,11,17,17,13,5,9,4],
    [10,12,18,11,17,17,13,5,18,3],
    [10,12,18,11,17,17,13,5,18,4],
    [10,12,18,11,17,17,13,5,18,12],
    [10,12,18,11,17,17,13,5,18,13],
    [10,12,18,11,17,17,13,14,18,3],
    [10,12,18,11,17,17,13,14,18,4],
    [10,12,18,11,17,17,13,14,18,12],
    [10,12,18,11,17,17,13,14,18,13]] := rfl

example
    (n a b c : Nat) (q : List Nat)
    (choice : ((a=5 ∧ b=9 ∧ (c=3 ∨ c=4)) ∨
      ((a=5 ∨ a=14) ∧ b=18 ∧ (c=3 ∨ c=4 ∨ c=12 ∨ c=13))))
    (path : BackPath (LongEdge 10) n [10,12,18,11,17,17,13,a,b,c] q) : n≤3 :=
  P196.Actual196NongrowthAdjacency.NonfullBThirteenOneTenthRankBound.thirteen_one_tenth_paths_bound n a b c q choice path

#check P196.Actual196NongrowthAdjacency.NonfullBThirteenOneTenthRankBound.thirteen_one_tenth_paths_bound
#print axioms P196.Actual196NongrowthAdjacency.NonfullBThirteenOneTenthRankBound.thirteen_one_tenth_paths_bound

end NonfullBThirteenOneTenthRankBoundAudit
