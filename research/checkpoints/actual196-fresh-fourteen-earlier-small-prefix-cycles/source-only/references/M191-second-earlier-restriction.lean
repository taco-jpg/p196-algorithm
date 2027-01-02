import P196.Actual196NongrowthAdjacency.FreshFourteenSecondPreviousFourth
import P196.Actual196NongrowthAdjacency.FreshFourteenFourthRankRefinement

/-!
SOURCE_ONLY_UNCOMPILED.
The complete supplied second-earlier record is retained first.  The
existing FourthData rank refinement is applied once to its original
FourthData field; only the already-held first/second-earlier fourth
equations and their true next-reflected carry bounds are composed.
No clock, width, canonical row, selector or additional return is assumed.
-/
namespace P196.Actual196NongrowthAdjacency.FreshFourteenSecondPreviousRankRestriction

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory
open P196.Actual196NongrowthAdjacency.FreshFourteenActualColumnsAdapter
open P196.Actual196NongrowthAdjacency.FreshFourteenEarlierFourthColumn
open P196.Actual196NongrowthAdjacency.FreshFourteenSecondPreviousFourth
open P196.Actual196NongrowthAdjacency.FreshFourteenFourthRankRefinement

set_option autoImplicit false
set_option Elab.async false

/-- The whole original second-earlier history precedes the new restriction. -/
def FreshFourteenSecondPreviousRankData (b s r W : Nat) : Prop :=
  FreshFourteenSecondPreviousData b s r W ∧
  FreshFourteenFourthRankData b s r W ∧
  (ActualColumns b 2=2 →
    ActualColumns (b-2) 3=1 ∨ ActualColumns (b-2) 3=4 ∨
      ActualColumns (b-2) 3=9) ∧
  (ActualColumns b 2=11 →
    ActualColumns (b-2) 3=4 ∨ ActualColumns (b-2) 3=5 ∨
      ActualColumns (b-2) 3=9)

theorem refine_supplied_fresh_fourteen_second_previous_rank
    (b s r W : Nat)
    (supplied : FreshFourteenSecondPreviousData b s r W) :
    FreshFourteenSecondPreviousRankData b s r W := by
  have ranked := refine_supplied_fresh_fourteen_fourth_rank b s r W supplied.1.1
  have previous : FreshFourteenPreviousFourthAt b := supplied.1.2.1
  have earlier : FreshFourteenSecondPreviousAt b := supplied.2.1
  have earlierNextBit := earlier.fourthCuts.nextReflectedBound
  have previousNextBit := previous.fourthCuts.nextReflectedBound
  have secondCases := supplied.2.2.2.1
  refine ⟨supplied,ranked,?_,?_⟩
  · intro sourceTwo
    have sourceNine : ActualColumns b 3=9 := by
      rcases ranked.2.1 with twoCase | elevenCase
      · have fourth := congrArg (fun xs : List Nat => xs.getD 3 0) twoCase.2.1
        change ActualColumns b 3=9 at fourth
        exact fourth
      · have third := congrArg (fun xs : List Nat => xs.getD 2 0) elevenCase.2.1
        change ActualColumns b 2=11 at third
        omega
    have firstCases := (supplied.1.2.2.1 sourceTwo).2.2.2.2
    rcases secondCases with regular | neutral
    · have secondEquation := regular.2.1
      rcases firstCases with previousRegular | previousNeutral
      · have firstEquation := previousRegular.2.1
        omega
      · have previousNine := previousNeutral.1
        omega
    · exact Or.inr (Or.inr neutral.1)
  · intro sourceEleven
    have sourceSmall : ActualColumns b 3≤5 := by
      rcases ranked.2.1 with twoCase | elevenCase
      · have third := congrArg (fun xs : List Nat => xs.getD 2 0) twoCase.2.1
        change ActualColumns b 2=2 at third
        omega
      · exact elevenCase.2.2.1
    have firstCases := (supplied.1.2.2.2 sourceEleven).2.2.2
    rcases secondCases with regular | neutral
    · have secondEquation := regular.2.1
      rcases firstCases with previousNeutral | previousLarge
      · have previousNine := previousNeutral.1
        omega
      · have previousLower := previousLarge.1
        have firstEquation := previousLarge.2.2.1
        omega
    · exact Or.inr (Or.inr neutral.1)

/-- Reuse the original six-input second-earlier factory exactly once. -/
theorem refine_fresh_fourteen_second_previous_rank_from_history
    (b s r W : Nat)
    (supplied : FreshFourteenActualColumnsHistory b s r W)
    (history : EntryHistoryData r) :
    FreshFourteenSecondPreviousRankData b s r W := by
  exact refine_supplied_fresh_fourteen_second_previous_rank b s r W
    (supplied_fresh_fourteen_second_previous b s r W supplied history)

#print axioms refine_supplied_fresh_fourteen_second_previous_rank
#print axioms refine_fresh_fourteen_second_previous_rank_from_history
end P196.Actual196NongrowthAdjacency.FreshFourteenSecondPreviousRankRestriction
