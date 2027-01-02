import P196.Actual196NongrowthAdjacency.FreshFourteenFourthFourteenRankBound

open SevenColumn SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false

namespace P196.Audits.FreshFourteenFourthFourteenRankBound

example : CheckedRows P196.Actual196NongrowthAdjacency.FreshFourteenFourthFourteenRankBound.rankTree (fastLongPred 4) :=
  P196.Actual196NongrowthAdjacency.FreshFourteenFourthFourteenRankBound.all_rows_checked

example :
    ([2,11] : List Nat).all (fun c =>
      checkInitial P196.Actual196NongrowthAdjacency.FreshFourteenFourthFourteenRankBound.rankTree 6 [14,3,c,14]) = true :=
  P196.Actual196NongrowthAdjacency.FreshFourteenFourthFourteenRankBound.initials

example
    (n c : Nat) (q : List Nat)
    (choice : c=2 ∨ c=11)
    (path : BackPath (LongEdge 4) n [14,3,c,14] q) : n≤6 :=
  P196.Actual196NongrowthAdjacency.FreshFourteenFourthFourteenRankBound.fourth_fourteen_paths_bound n c q choice path

#check P196.Actual196NongrowthAdjacency.FreshFourteenFourthFourteenRankBound.all_rows_checked
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthFourteenRankBound.all_rows_checked
#check P196.Actual196NongrowthAdjacency.FreshFourteenFourthFourteenRankBound.initials
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthFourteenRankBound.initials
#check P196.Actual196NongrowthAdjacency.FreshFourteenFourthFourteenRankBound.fourth_fourteen_paths_bound
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthFourteenRankBound.fourth_fourteen_paths_bound

end P196.Audits.FreshFourteenFourthFourteenRankBound
