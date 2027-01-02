import P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn
import P196.Actual196NongrowthAdjacency.FreshFourteenFourColumnRankBounds

/-! SOURCE_ONLY_UNCOMPILED.
This consumer retains the complete supplied FourthData record. It uses
its already selected canonical source row and bounded ActualColumns map,
then applies the two width-four actual endpoints to that same row.
No new clock, width, selector, canonical representative or scalar inverse
is introduced. Manager consumers and the rank supplier remain separate
native-admission obligations.
-/
namespace P196.Actual196NongrowthAdjacency.FreshFourteenFourthRankRefinement

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.ThreeEntryElevenReturnEntryHistory
open P196.Actual196NongrowthAdjacency.FreshFourteenActualColumnsAdapter
open P196.Actual196NongrowthAdjacency.FreshFourteenFourthColumn
open P196.Actual196NongrowthAdjacency.FreshFourteenFourColumnRankBounds

set_option autoImplicit false
set_option Elab.async false

/-- The entire original FourthData record precedes the exact dichotomy. -/
def FreshFourteenFourthRankData (b s r W : Nat) : Prop :=
  FreshFourteenFourthData b s r W ∧
  ((ActualColumns s 2=11 ∧
      wordPrefix (ActualColumns b) 4=[14,3,2,9] ∧
      DecimalDigits.carry (ActualColumns b) 3=0) ∨
    (ActualColumns s 2=10 ∧
      wordPrefix (ActualColumns b) 4=[14,3,11,ActualColumns b 3] ∧
      ActualColumns b 3≤5 ∧
      DecimalDigits.carry (ActualColumns b) 3=1)) ∧
  ActualColumns b 3≠14

theorem refine_supplied_fresh_fourteen_fourth_rank
    (b s r W : Nat)
    (supplied : FreshFourteenFourthData b s r W) :
    FreshFourteenFourthRankData b s r W := by
  have retained := supplied
  have cells := supplied.2.2.1
  have tenCase := supplied.2.2.2.1
  have elevenCase := supplied.2.2.2.2.1
  obtain ⟨_origin,_entry,_columns,_outer,d,_e,_f,restriction,columnsD,
    _columnsE,_columnsF,_widthBE,_widthEU,roomB,_roomU,
    _currentSecond,currentCases,_currentHigh,_currentLowTwo,
    _a,_n,_z,_aBit,_nBit,_zBit,sourceWord3,_remaining⟩ := supplied.1
  have canD : Canonical (orbit 196 b) d (ActualWidth b) := restriction.1.1
  have sourceHead := congrArg (fun row : List Nat => row.getD 0 0) sourceWord3
  have sourceSecond := congrArg (fun row : List Nat => row.getD 1 0) sourceWord3
  change ActualColumns b 0=14 at sourceHead
  change ActualColumns b 1=3 at sourceSecond
  have sourceWord4 : wordPrefix (columnSum d (ActualWidth b)) 4=
      [14,3,2+9*DecimalDigits.carry (ActualColumns b) 3,ActualColumns b 3] := by
    change [columnSum d (ActualWidth b) 0,columnSum d (ActualWidth b) 1,
      columnSum d (ActualWidth b) 2,columnSum d (ActualWidth b) 3]=_
    rw [columnsD 0 (by omega),columnsD 1 (by omega),
      columnsD 2 (by omega),columnsD 3 (by omega),
      sourceHead,sourceSecond,cells.sourceThird]
  have carryBit : DecimalDigits.carry (ActualColumns b) 3≤1 :=
    cells.sourceCuts.ordinaryBound
  rcases (show DecimalDigits.carry (ActualColumns b) 3=0 ∨
      DecimalDigits.carry (ActualColumns b) 3=1 by omega) with zero | one
  · rw [zero] at sourceWord4
    have sourceNine : ActualColumns b 3=9 :=
      actual_fourteen_three_two_fourth_nine
        b (ActualWidth b) (ActualColumns b 3) d (by omega) canD sourceWord4
    have currentEleven : ActualColumns s 2=11 := by
      rcases currentCases with currentTen | currentEleven
      · have impossibleCarry := (tenCase currentTen).2.2.2.2.1 sourceNine
        omega
      · exact currentEleven
    have sourceActual : wordPrefix (ActualColumns b) 4=[14,3,2,9] := by
      change [ActualColumns b 0,ActualColumns b 1,ActualColumns b 2,
        ActualColumns b 3]=_
      rw [sourceHead,sourceSecond,cells.sourceThird,zero,sourceNine]
    exact ⟨retained,Or.inl ⟨currentEleven,sourceActual,zero⟩,by omega⟩
  · rw [one] at sourceWord4
    have sourceSmall : ActualColumns b 3≤6 :=
      actual_fourteen_three_eleven_fourth_small
        b (ActualWidth b) (ActualColumns b 3) d (by omega) canD sourceWord4
    have currentTen : ActualColumns s 2=10 := by
      rcases currentCases with currentTen | currentEleven
      · exact currentTen
      · have impossibleRange := (elevenCase currentEleven).2.2.2.1
        omega
    have sourceFive : ActualColumns b 3≤5 := by
      have sourceRange := (tenCase currentTen).2.2.2.1
      omega
    have sourceActual :
        wordPrefix (ActualColumns b) 4=[14,3,11,ActualColumns b 3] := by
      change [ActualColumns b 0,ActualColumns b 1,ActualColumns b 2,
        ActualColumns b 3]=_
      rw [sourceHead,sourceSecond,cells.sourceThird,one]
    exact ⟨retained,Or.inr ⟨currentTen,sourceActual,sourceFive,one⟩,by omega⟩

/-- Reuse the original six-input FourthData factory exactly once. -/
theorem refine_fresh_fourteen_fourth_rank_from_history
    (b s r W : Nat)
    (supplied : FreshFourteenActualColumnsHistory b s r W)
    (history : EntryHistoryData r) :
    FreshFourteenFourthRankData b s r W := by
  exact refine_supplied_fresh_fourteen_fourth_rank b s r W
    (supplied_fresh_fourteen_fourth b s r W supplied history)

#print axioms refine_supplied_fresh_fourteen_fourth_rank
#print axioms refine_fresh_fourteen_fourth_rank_from_history
end P196.Actual196NongrowthAdjacency.FreshFourteenFourthRankRefinement
