import P196.Direct196Nongrowth.Actual196VariableWidthRank
import P196.Direct196Nongrowth.FirstJSixColumnPredecessors
import P196.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors

/-! SOURCE_ONLY_UNCOMPILED. Eleven excluded immediate predecessor words of the
three retained first-J six-column targets have complete rank at most three.
All rows are reused from the first256 batch; no second512 row is required. -/
namespace Direct196Nongrowth.FirstJSixColumnImmediateKCuts
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem exact_table_row (rows : List (Word × List Word)) (p : Word)
    (qs : List Word)
    (checked : rows.all (fun row => decide (SevenColumn.prefixPredecessors row.1 = row.2)) = true)
    (hm : (p, qs) ∈ rows) : SevenColumn.prefixPredecessors p = qs := by
  exact of_decide_eq_true ((List.all_eq_true.mp checked) (p, qs) hm)


def excludedK : List Word := [[3,6,16,14,16,13],[15,7,15,4,9,17],[15,16,6,4,9,17],[15,16,15,4,9,17],[15,7,15,4,9,18],[15,16,6,4,9,18],[15,16,15,4,9,18],[3,6,16,14,16,14],[15,7,15,4,9,9],[15,16,6,4,9,9],[15,16,15,4,9,9]]

def rankTree : RankTree :=
  (RankTree.node 66189995 [7,13,17,1,14,18] 2
    (RankTree.node 55371220 [3,6,16,14,16,14] 1
    (RankTree.node 51926276 [1,18,8,10,1,17] 0
    (RankTree.node 51926268 [1,18,8,10,1,9] 0
    (RankTree.node 51270453 [1,13,7,17,7,17] 0
    (RankTree.node 51270452 [1,13,7,17,7,16] 0
    RankTree.empty
    RankTree.empty)
    RankTree.empty)
    (RankTree.node 51926273 [1,18,8,10,1,14] 0
    RankTree.empty
    RankTree.empty))
    (RankTree.node 51926301 [1,18,8,10,3,4] 0
    (RankTree.node 51926300 [1,18,8,10,3,3] 0
    (RankTree.node 51926277 [1,18,8,10,1,18] 0
    RankTree.empty
    RankTree.empty)
    RankTree.empty)
    (RankTree.node 55371219 [3,6,16,14,16,13] 1
    RankTree.empty
    RankTree.empty)))
    (RankTree.node 56682918 [3,16,18,0,7,9] 1
    (RankTree.node 56682869 [3,16,18,0,4,17] 1
    (RankTree.node 56682866 [3,16,18,0,4,14] 1
    (RankTree.node 56682861 [3,16,18,0,4,9] 1
    RankTree.empty
    RankTree.empty)
    RankTree.empty)
    (RankTree.node 56682916 [3,16,18,0,7,7] 1
    RankTree.empty
    RankTree.empty))
    (RankTree.node 66189900 [7,13,17,1,9,18] 0
    (RankTree.node 66189896 [7,13,17,1,9,14] 2
    (RankTree.node 66189891 [7,13,17,1,9,9] 2
    RankTree.empty
    RankTree.empty)
    RankTree.empty)
    (RankTree.node 66189991 [7,13,17,1,14,14] 2
    RankTree.empty
    RankTree.empty))))
    (RankTree.node 85204122 [15,7,15,4,9,9] 3
    (RankTree.node 66742581 [7,18,2,12,9,8] 0
    (RankTree.node 66742487 [7,18,2,12,4,9] 0
    (RankTree.node 66742486 [7,18,2,12,4,8] 0
    (RankTree.node 66742482 [7,18,2,12,4,4] 0
    RankTree.empty
    RankTree.empty)
    RankTree.empty)
    (RankTree.node 66742577 [7,18,2,12,9,4] 0
    RankTree.empty
    RankTree.empty))
    (RankTree.node 66773177 [7,18,7,2,4,14] 0
    (RankTree.node 66773172 [7,18,7,2,4,9] 0
    (RankTree.node 66742582 [7,18,2,12,9,9] 0
    RankTree.empty
    RankTree.empty)
    RankTree.empty)
    (RankTree.node 66773181 [7,18,7,2,4,18] 0
    RankTree.empty
    RankTree.empty)))
    (RankTree.node 86315289 [15,16,6,4,9,18] 1
    (RankTree.node 86315280 [15,16,6,4,9,9] 1
    (RankTree.node 85204131 [15,7,15,4,9,18] 3
    (RankTree.node 85204130 [15,7,15,4,9,17] 3
    RankTree.empty
    RankTree.empty)
    RankTree.empty)
    (RankTree.node 86315288 [15,16,6,4,9,17] 1
    RankTree.empty
    RankTree.empty))
    (RankTree.node 86377019 [15,16,15,4,9,17] 1
    (RankTree.node 86377011 [15,16,15,4,9,9] 1
    RankTree.empty
    RankTree.empty)
    (RankTree.node 86377020 [15,16,15,4,9,18] 0
    RankTree.empty
    RankTree.empty)))))

private theorem row_0 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,13,7,17,7,16] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [1,13,7,17,7,16] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([1,13,7,17,7,16], []) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_1 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,13,7,17,7,17] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [1,13,7,17,7,17] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([1,13,7,17,7,17], []) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_2 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,18,8,10,1,9] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [1,18,8,10,1,9] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([1,18,8,10,1,9], []) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_3 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,18,8,10,1,14] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [1,18,8,10,1,14] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([1,18,8,10,1,14], []) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_4 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,18,8,10,1,17] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [1,18,8,10,1,17] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([1,18,8,10,1,17], []) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_5 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,18,8,10,1,18] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [1,18,8,10,1,18] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([1,18,8,10,1,18], []) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_6 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,18,8,10,3,3] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [1,18,8,10,3,3] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([1,18,8,10,3,3], []) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_7 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,18,8,10,3,4] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [1,18,8,10,3,4] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([1,18,8,10,3,4], []) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_8 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,6,16,14,16,13] 1 = true := by
  have hExact : SevenColumn.prefixPredecessors [3,6,16,14,16,13] = [[1,13,7,17,7,16]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([3,6,16,14,16,13], [[1,13,7,17,7,16]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_9 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,6,16,14,16,14] 1 = true := by
  have hExact : SevenColumn.prefixPredecessors [3,6,16,14,16,14] = [[1,13,7,17,7,17]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([3,6,16,14,16,14], [[1,13,7,17,7,17]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_10 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,16,18,0,4,9] 1 = true := by
  have hExact : SevenColumn.prefixPredecessors [3,16,18,0,4,9] = [[1,18,8,10,1,9],[1,18,8,10,1,14]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([3,16,18,0,4,9], [[1,18,8,10,1,9],[1,18,8,10,1,14]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_11 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,16,18,0,4,14] 1 = true := by
  have hExact : SevenColumn.prefixPredecessors [3,16,18,0,4,14] = [[1,18,8,10,1,17]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([3,16,18,0,4,14], [[1,18,8,10,1,17]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_12 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,16,18,0,4,17] 1 = true := by
  have hExact : SevenColumn.prefixPredecessors [3,16,18,0,4,17] = [[1,18,8,10,1,18]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([3,16,18,0,4,17], [[1,18,8,10,1,18]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_13 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,16,18,0,7,7] 1 = true := by
  have hExact : SevenColumn.prefixPredecessors [3,16,18,0,7,7] = [[1,18,8,10,3,3]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([3,16,18,0,7,7], [[1,18,8,10,3,3]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_14 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,16,18,0,7,9] 1 = true := by
  have hExact : SevenColumn.prefixPredecessors [3,16,18,0,7,9] = [[1,18,8,10,3,4]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([3,16,18,0,7,9], [[1,18,8,10,3,4]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_15 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,13,17,1,9,9] 2 = true := by
  have hExact : SevenColumn.prefixPredecessors [7,13,17,1,9,9] = [[3,16,18,0,4,9],[3,16,18,0,4,14]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([7,13,17,1,9,9], [[3,16,18,0,4,9],[3,16,18,0,4,14]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_16 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,13,17,1,9,14] 2 = true := by
  have hExact : SevenColumn.prefixPredecessors [7,13,17,1,9,14] = [[3,16,18,0,4,17]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([7,13,17,1,9,14], [[3,16,18,0,4,17]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_17 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,13,17,1,9,18] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [7,13,17,1,9,18] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([7,13,17,1,9,18], []) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_18 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,13,17,1,14,14] 2 = true := by
  have hExact : SevenColumn.prefixPredecessors [7,13,17,1,14,14] = [[3,16,18,0,7,7]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([7,13,17,1,14,14], [[3,16,18,0,7,7]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_19 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,13,17,1,14,18] 2 = true := by
  have hExact : SevenColumn.prefixPredecessors [7,13,17,1,14,18] = [[3,16,18,0,7,9]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([7,13,17,1,14,18], [[3,16,18,0,7,9]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_20 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,18,2,12,4,4] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [7,18,2,12,4,4] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([7,18,2,12,4,4], []) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_21 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,18,2,12,4,8] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [7,18,2,12,4,8] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([7,18,2,12,4,8], []) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_22 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,18,2,12,4,9] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [7,18,2,12,4,9] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([7,18,2,12,4,9], []) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_23 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,18,2,12,9,4] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [7,18,2,12,9,4] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([7,18,2,12,9,4], []) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_24 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,18,2,12,9,8] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [7,18,2,12,9,8] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([7,18,2,12,9,8], []) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_25 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,18,2,12,9,9] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [7,18,2,12,9,9] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([7,18,2,12,9,9], []) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_26 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,18,7,2,4,9] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [7,18,7,2,4,9] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([7,18,7,2,4,9], []) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_27 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,18,7,2,4,14] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [7,18,7,2,4,14] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([7,18,7,2,4,14], []) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_28 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,18,7,2,4,18] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [7,18,7,2,4,18] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([7,18,7,2,4,18], []) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_29 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,7,15,4,9,9] 3 = true := by
  have hExact : SevenColumn.prefixPredecessors [15,7,15,4,9,9] = [[7,13,17,1,9,9],[7,13,17,1,9,14],[7,13,17,1,14,14]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([15,7,15,4,9,9], [[7,13,17,1,9,9],[7,13,17,1,9,14],[7,13,17,1,14,14]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_30 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,7,15,4,9,17] 3 = true := by
  have hExact : SevenColumn.prefixPredecessors [15,7,15,4,9,17] = [[7,13,17,1,9,18],[7,13,17,1,14,18]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([15,7,15,4,9,17], [[7,13,17,1,9,18],[7,13,17,1,14,18]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_31 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,7,15,4,9,18] 3 = true := by
  have hExact : SevenColumn.prefixPredecessors [15,7,15,4,9,18] = [[7,13,17,1,14,18]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([15,7,15,4,9,18], [[7,13,17,1,14,18]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_32 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,16,6,4,9,9] 1 = true := by
  have hExact : SevenColumn.prefixPredecessors [15,16,6,4,9,9] = [[7,18,2,12,4,4],[7,18,2,12,9,4],[7,18,2,12,9,9]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([15,16,6,4,9,9], [[7,18,2,12,4,4],[7,18,2,12,9,4],[7,18,2,12,9,9]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_33 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,16,6,4,9,17] 1 = true := by
  have hExact : SevenColumn.prefixPredecessors [15,16,6,4,9,17] = [[7,18,2,12,4,8],[7,18,2,12,9,8]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([15,16,6,4,9,17], [[7,18,2,12,4,8],[7,18,2,12,9,8]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_34 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,16,6,4,9,18] 1 = true := by
  have hExact : SevenColumn.prefixPredecessors [15,16,6,4,9,18] = [[7,18,2,12,4,9],[7,18,2,12,9,8]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([15,16,6,4,9,18], [[7,18,2,12,4,9],[7,18,2,12,9,8]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_35 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,16,15,4,9,9] 1 = true := by
  have hExact : SevenColumn.prefixPredecessors [15,16,15,4,9,9] = [[7,18,7,2,4,9],[7,18,7,2,4,14]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([15,16,15,4,9,9], [[7,18,7,2,4,9],[7,18,7,2,4,14]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_36 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,16,15,4,9,17] 1 = true := by
  have hExact : SevenColumn.prefixPredecessors [15,16,15,4,9,17] = [[7,18,7,2,4,18]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([15,16,15,4,9,17], [[7,18,7,2,4,18]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_37 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,16,15,4,9,18] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [15,16,15,4,9,18] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([15,16,15,4,9,18], []) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

theorem checked_rows : CheckedRows rankTree SevenColumn.prefixPredecessors := by
  change ((((((True ∧ checkRow rankTree SevenColumn.prefixPredecessors [1,13,7,17,7,16] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [1,13,7,17,7,17] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [1,18,8,10,1,9] 0 = true ∧ (True ∧ checkRow rankTree SevenColumn.prefixPredecessors [1,18,8,10,1,14] 0 = true ∧ True)) ∧ checkRow rankTree SevenColumn.prefixPredecessors [1,18,8,10,1,17] 0 = true ∧ (((True ∧ checkRow rankTree SevenColumn.prefixPredecessors [1,18,8,10,1,18] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [1,18,8,10,3,3] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [1,18,8,10,3,4] 0 = true ∧ (True ∧ checkRow rankTree SevenColumn.prefixPredecessors [3,6,16,14,16,13] 1 = true ∧ True))) ∧ checkRow rankTree SevenColumn.prefixPredecessors [3,6,16,14,16,14] 1 = true ∧ ((((True ∧ checkRow rankTree SevenColumn.prefixPredecessors [3,16,18,0,4,9] 1 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [3,16,18,0,4,14] 1 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [3,16,18,0,4,17] 1 = true ∧ (True ∧ checkRow rankTree SevenColumn.prefixPredecessors [3,16,18,0,7,7] 1 = true ∧ True)) ∧ checkRow rankTree SevenColumn.prefixPredecessors [3,16,18,0,7,9] 1 = true ∧ (((True ∧ checkRow rankTree SevenColumn.prefixPredecessors [7,13,17,1,9,9] 2 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [7,13,17,1,9,14] 2 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [7,13,17,1,9,18] 0 = true ∧ (True ∧ checkRow rankTree SevenColumn.prefixPredecessors [7,13,17,1,14,14] 2 = true ∧ True)))) ∧ checkRow rankTree SevenColumn.prefixPredecessors [7,13,17,1,14,18] 2 = true ∧ (((((True ∧ checkRow rankTree SevenColumn.prefixPredecessors [7,18,2,12,4,4] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [7,18,2,12,4,8] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [7,18,2,12,4,9] 0 = true ∧ (True ∧ checkRow rankTree SevenColumn.prefixPredecessors [7,18,2,12,9,4] 0 = true ∧ True)) ∧ checkRow rankTree SevenColumn.prefixPredecessors [7,18,2,12,9,8] 0 = true ∧ (((True ∧ checkRow rankTree SevenColumn.prefixPredecessors [7,18,2,12,9,9] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [7,18,7,2,4,9] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [7,18,7,2,4,14] 0 = true ∧ (True ∧ checkRow rankTree SevenColumn.prefixPredecessors [7,18,7,2,4,18] 0 = true ∧ True))) ∧ checkRow rankTree SevenColumn.prefixPredecessors [15,7,15,4,9,9] 3 = true ∧ ((((True ∧ checkRow rankTree SevenColumn.prefixPredecessors [15,7,15,4,9,17] 3 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [15,7,15,4,9,18] 3 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [15,16,6,4,9,9] 1 = true ∧ (True ∧ checkRow rankTree SevenColumn.prefixPredecessors [15,16,6,4,9,17] 1 = true ∧ True)) ∧ checkRow rankTree SevenColumn.prefixPredecessors [15,16,6,4,9,18] 1 = true ∧ ((True ∧ checkRow rankTree SevenColumn.prefixPredecessors [15,16,15,4,9,9] 1 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [15,16,15,4,9,17] 1 = true ∧ (True ∧ checkRow rankTree SevenColumn.prefixPredecessors [15,16,15,4,9,18] 0 = true ∧ True)))))
  exact ⟨⟨⟨⟨⟨⟨True.intro, row_0, True.intro⟩, row_1, True.intro⟩, row_2, ⟨True.intro, row_3, True.intro⟩⟩, row_4, ⟨⟨⟨True.intro, row_5, True.intro⟩, row_6, True.intro⟩, row_7, ⟨True.intro, row_8, True.intro⟩⟩⟩, row_9, ⟨⟨⟨⟨True.intro, row_10, True.intro⟩, row_11, True.intro⟩, row_12, ⟨True.intro, row_13, True.intro⟩⟩, row_14, ⟨⟨⟨True.intro, row_15, True.intro⟩, row_16, True.intro⟩, row_17, ⟨True.intro, row_18, True.intro⟩⟩⟩⟩, row_19, ⟨⟨⟨⟨⟨True.intro, row_20, True.intro⟩, row_21, True.intro⟩, row_22, ⟨True.intro, row_23, True.intro⟩⟩, row_24, ⟨⟨⟨True.intro, row_25, True.intro⟩, row_26, True.intro⟩, row_27, ⟨True.intro, row_28, True.intro⟩⟩⟩, row_29, ⟨⟨⟨⟨True.intro, row_30, True.intro⟩, row_31, True.intro⟩, row_32, ⟨True.intro, row_33, True.intro⟩⟩, row_34, ⟨⟨True.intro, row_35, True.intro⟩, row_36, ⟨True.intro, row_37, True.intro⟩⟩⟩⟩⟩

theorem checked_initials : excludedK.all (checkInitial rankTree 3) = true := by
  decide

theorem numeric196_after54_no_excluded_K
    (t : Nat) (ht : 54 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) :
    wordPrefix (columnSum d L) 6 ∉ excludedK := by
  intro hroot
  have hc := (List.all_eq_true.mp checked_initials)
    (wordPrefix (columnSum d L) 6) hroot
  obtain ⟨r, hr, hr3⟩ := checkInitial_sound hc
  have htime := Actual196VariableWidthRank.numeric196_time_le_rank
    rankTree 6 (by omega) (by omega) checked_rows
    t (by omega) d L hd r hr
  omega

def highJ : List Word :=
  [[6,13,13,10,14,7], [6,13,13,10,14,8], [6,13,13,10,14,9]]

def survivorPairs : List (Word × Word) :=
  [([6,13,13,10,14,7], [15,7,6,4,9,17]),
   ([6,13,13,10,14,8], [15,7,6,4,9,18]),
   ([6,13,13,10,14,9], [15,7,6,4,9,9])]

private theorem highJ_supported (p : Word) (hp : p ∈ highJ) :
    p ∈ FirstJSixColumnPredecessors.frontierTargets := by
  have hc : highJ.all
      (fun w => decide (w ∈ FirstJSixColumnPredecessors.frontierTargets)) = true := by
    decide
  exact of_decide_eq_true ((List.all_eq_true.mp hc) p hp)

private theorem checked_survivors :
    FirstJSixColumnPredecessors.frontierPairs.all
      (fun pq => decide (pq.1 ∈ highJ →
        pq.2 ∈ excludedK ∨ pq ∈ survivorPairs)) = true := by
  decide

theorem surviving_predecessor (p q : Word)
    (hp : p ∈ highJ) (hq : q ∈ SevenColumn.prefixPredecessors p)
    (hcut : q ∉ excludedK) :
    (p, q) ∈ survivorPairs := by
  have hPair := FirstJSixColumnPredecessors.predecessor_supported
    p q (highJ_supported p hp) hq
  have hChoice := of_decide_eq_true
    ((List.all_eq_true.mp checked_survivors) (p, q) hPair)
  exact (hChoice hp).resolve_left hcut

theorem numeric196_high_first_J_predecessor_supported
    (t : Nat) (ht : 54 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (p : Word)
    (hp : p ∈ highJ)
    (hq : wordPrefix (columnSum d L) 6 ∈ SevenColumn.prefixPredecessors p) :
    (p, wordPrefix (columnSum d L) 6) ∈ survivorPairs := by
  exact surviving_predecessor p (wordPrefix (columnSum d L) 6) hp hq
    (numeric196_after54_no_excluded_K t ht d L hd)

#print axioms checked_rows
#print axioms checked_initials
#print axioms numeric196_after54_no_excluded_K
#print axioms surviving_predecessor
#print axioms numeric196_high_first_J_predecessor_supported
end Direct196Nongrowth.FirstJSixColumnImmediateKCuts
