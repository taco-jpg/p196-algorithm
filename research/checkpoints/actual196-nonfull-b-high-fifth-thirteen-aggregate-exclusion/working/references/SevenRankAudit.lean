import P196.Actual196NongrowthAdjacency.NonfullBThirteenSevenTenthRankBound
import Lean.PrivateName

open SevenColumn SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false

namespace NonfullBThirteenSevenTenthRankBoundAudit

macro "sevenTenRankOwn[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBThirteenSevenTenthRankBound
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBThirteenSevenTenthRankBound
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem audited_all_rows_checked :
    CheckedRows sevenTenRankOwn[rankTree] (fastLongPred 10) :=
  sevenTenRankOwn[all_rows_checked]

#check audited_all_rows_checked
#print axioms audited_all_rows_checked

private theorem audited_initials :
    (sevenTenRankOwn[initialWords]).all (checkInitial sevenTenRankOwn[rankTree] 3) = true :=
  sevenTenRankOwn[initials]

#check audited_initials
#print axioms audited_initials

example : sevenTenRankOwn[initialWords] =
  [
    [10,12,18,11,17,17,13,5,9,1],
    [10,12,18,11,17,17,13,5,9,2],
    [10,12,18,11,17,17,13,5,18,1],
    [10,12,18,11,17,17,13,5,18,2],
    [10,12,18,11,17,17,13,5,18,10],
    [10,12,18,11,17,17,13,5,18,11],
    [10,12,18,11,17,17,13,14,18,1],
    [10,12,18,11,17,17,13,14,18,2],
    [10,12,18,11,17,17,13,14,18,10],
    [10,12,18,11,17,17,13,14,18,11]] := rfl

example
    (n a b c : Nat) (q : List Nat)
    (choice : ((a=5 ∧ b=9 ∧ (c=1 ∨ c=2)) ∨
      ((a=5 ∨ a=14) ∧ b=18 ∧ (c=1 ∨ c=2 ∨ c=10 ∨ c=11))))
    (path : BackPath (LongEdge 10) n [10,12,18,11,17,17,13,a,b,c] q) : n≤3 :=
  P196.Actual196NongrowthAdjacency.NonfullBThirteenSevenTenthRankBound.thirteen_seven_tenth_paths_bound n a b c q choice path

#check P196.Actual196NongrowthAdjacency.NonfullBThirteenSevenTenthRankBound.thirteen_seven_tenth_paths_bound
#print axioms P196.Actual196NongrowthAdjacency.NonfullBThirteenSevenTenthRankBound.thirteen_seven_tenth_paths_bound

end NonfullBThirteenSevenTenthRankBoundAudit
