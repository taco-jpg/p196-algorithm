import P196.Actual196NongrowthAdjacency.NonfullBThirteenFiveNineTenthRankBound
import Lean.PrivateName

open SevenColumn SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false

namespace NonfullBThirteenFiveNineTenthRankBoundAudit

macro "tenRankOwn[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.NonfullBThirteenFiveNineTenthRankBound
  let owner := `P196.Actual196NongrowthAdjacency.NonfullBThirteenFiveNineTenthRankBound
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem audited_all_rows_checked :
    CheckedRows tenRankOwn[rankTree] (fastLongPred 10) :=
  tenRankOwn[all_rows_checked]

#check audited_all_rows_checked
#print axioms audited_all_rows_checked

private theorem audited_initials :
    ([14,15] : List Nat).all (fun c =>
      checkInitial tenRankOwn[rankTree] 3 [10,12,18,11,17,17,13,5,9,c]) = true :=
  tenRankOwn[initials]

#check audited_initials
#print axioms audited_initials

example
    (n c : Nat) (q : List Nat)
    (choice : c=14 ∨ c=15)
    (path : BackPath (LongEdge 10) n [10,12,18,11,17,17,13,5,9,c] q) : n≤3 :=
  P196.Actual196NongrowthAdjacency.NonfullBThirteenFiveNineTenthRankBound.thirteen_five_nine_tenth_paths_bound n c q choice path

#check P196.Actual196NongrowthAdjacency.NonfullBThirteenFiveNineTenthRankBound.thirteen_five_nine_tenth_paths_bound
#print axioms P196.Actual196NongrowthAdjacency.NonfullBThirteenFiveNineTenthRankBound.thirteen_five_nine_tenth_paths_bound

end NonfullBThirteenFiveNineTenthRankBoundAudit
