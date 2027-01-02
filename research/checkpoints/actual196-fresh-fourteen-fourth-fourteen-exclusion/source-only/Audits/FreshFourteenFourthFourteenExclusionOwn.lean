import P196.Actual196NongrowthAdjacency.FreshFourteenFourthFourteenExclusion

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory
open P196.Actual196NongrowthAdjacency.FreshFourteenActualColumnsAdapter
open P196.Actual196NongrowthAdjacency.FreshFourteenSecondPreviousFourth

set_option autoImplicit false
set_option Elab.async false

namespace P196.Audits.FreshFourteenFourthFourteenExclusion

example : ∀ t : Fin 12, ActualHead t.val≠14 :=
  P196.Actual196NongrowthAdjacency.FreshFourteenFourthFourteenExclusion.early_no_fourteen

example
    (b s r W : Nat)
    (supplied : FreshFourteenActualColumnsHistory b s r W)
    (history : EntryHistoryData r) :
    FreshFourteenSecondPreviousData b s r W ∧ ActualColumns b 3≠14 :=
  P196.Actual196NongrowthAdjacency.FreshFourteenFourthFourteenExclusion.supplied_fresh_fourteen_fourth_ne_fourteen
    b s r W supplied history

#check P196.Actual196NongrowthAdjacency.FreshFourteenFourthFourteenExclusion.early_no_fourteen
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthFourteenExclusion.early_no_fourteen
#check P196.Actual196NongrowthAdjacency.FreshFourteenFourthFourteenExclusion.supplied_fresh_fourteen_fourth_ne_fourteen
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourthFourteenExclusion.supplied_fresh_fourteen_fourth_ne_fourteen

end P196.Audits.FreshFourteenFourthFourteenExclusion
