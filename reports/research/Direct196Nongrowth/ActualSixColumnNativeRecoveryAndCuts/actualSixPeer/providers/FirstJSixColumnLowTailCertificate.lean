import P196.Direct196Nongrowth.Actual196VariableWidthRank
import P196.Direct196Nongrowth.FirstJSixColumnPredecessors
import P196.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors

/-! SOURCE_ONLY_UNCOMPILED. Complete six-column predecessor rows give rank four
for first-J tails zero through six. The established long-row rank descent is
reused through the actual196 time-50 adapter; no short-width claim is used. -/
namespace Direct196Nongrowth.FirstJSixColumnLowTailCertificate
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


def excludedJ : List Word := [[6,13,13,10,14,0],[6,13,13,10,14,1],[6,13,13,10,14,2],[6,13,13,10,14,3],[6,13,13,10,14,4],[6,13,13,10,14,5],[6,13,13,10,14,6]]

def rankTree : RankTree :=
  (RankTree.node 66742484 [7,18,2,12,4,6] 0
    (RankTree.node 63689691 [6,13,13,10,14,0] 4
    (RankTree.node 55371215 [3,6,16,14,16,9] 1
    (RankTree.node 51918550 [1,18,7,7,13,5] 0
    (RankTree.node 51270451 [1,13,7,17,7,15] 0
    (RankTree.node 51270450 [1,13,7,17,7,14] 0
    (RankTree.node 51270445 [1,13,7,17,7,9] 0
    RankTree.empty
    RankTree.empty)
    RankTree.empty)
    (RankTree.node 51270452 [1,13,7,17,7,16] 0
    RankTree.empty
    RankTree.empty))
    (RankTree.node 51926300 [1,18,8,10,3,3] 0
    (RankTree.node 51926277 [1,18,8,10,1,18] 0
    (RankTree.node 51918551 [1,18,7,7,13,6] 0
    RankTree.empty
    RankTree.empty)
    RankTree.empty)
    (RankTree.node 51926301 [1,18,8,10,3,4] 0
    RankTree.empty
    RankTree.empty)))
    (RankTree.node 56667741 [3,16,15,15,6,13] 1
    (RankTree.node 55371218 [3,6,16,14,16,12] 1
    (RankTree.node 55371217 [3,6,16,14,16,11] 1
    (RankTree.node 55371216 [3,6,16,14,16,10] 1
    RankTree.empty
    RankTree.empty)
    RankTree.empty)
    (RankTree.node 56667740 [3,16,15,15,6,12] 1
    RankTree.empty
    RankTree.empty))
    (RankTree.node 56682916 [3,16,18,0,7,7] 1
    (RankTree.node 56682870 [3,16,18,0,4,18] 0
    (RankTree.node 56682869 [3,16,18,0,4,17] 1
    RankTree.empty
    RankTree.empty)
    RankTree.empty)
    (RankTree.node 56682917 [3,16,18,0,7,8] 1
    RankTree.empty
    RankTree.empty))))
    (RankTree.node 66159299 [7,13,12,11,14,7] 2
    (RankTree.node 63689696 [6,13,13,10,14,5] 4
    (RankTree.node 63689694 [6,13,13,10,14,3] 4
    (RankTree.node 63689693 [6,13,13,10,14,2] 4
    (RankTree.node 63689692 [6,13,13,10,14,1] 4
    RankTree.empty
    RankTree.empty)
    RankTree.empty)
    (RankTree.node 63689695 [6,13,13,10,14,4] 4
    RankTree.empty
    RankTree.empty))
    (RankTree.node 66159297 [7,13,12,11,14,5] 2
    (RankTree.node 66159296 [7,13,12,11,14,4] 2
    (RankTree.node 63689697 [6,13,13,10,14,6] 4
    RankTree.empty
    RankTree.empty)
    RankTree.empty)
    (RankTree.node 66159298 [7,13,12,11,14,6] 2
    RankTree.empty
    RankTree.empty)))
    (RankTree.node 66189991 [7,13,17,1,14,14] 2
    (RankTree.node 66189899 [7,13,17,1,9,17] 1
    (RankTree.node 66189898 [7,13,17,1,9,16] 1
    (RankTree.node 66189897 [7,13,17,1,9,15] 2
    RankTree.empty
    RankTree.empty)
    RankTree.empty)
    (RankTree.node 66189900 [7,13,17,1,9,18] 0
    RankTree.empty
    RankTree.empty))
    (RankTree.node 66189994 [7,13,17,1,14,17] 2
    (RankTree.node 66189993 [7,13,17,1,14,16] 2
    (RankTree.node 66189992 [7,13,17,1,14,15] 2
    RankTree.empty
    RankTree.empty)
    RankTree.empty)
    (RankTree.node 66742483 [7,18,2,12,4,5] 0
    RankTree.empty
    RankTree.empty)))))
    (RankTree.node 85204125 [15,7,15,4,9,12] 3
    (RankTree.node 66773181 [7,18,7,2,4,18] 0
    (RankTree.node 66742579 [7,18,2,12,9,6] 0
    (RankTree.node 66742577 [7,18,2,12,9,4] 0
    (RankTree.node 66742486 [7,18,2,12,4,8] 0
    (RankTree.node 66742485 [7,18,2,12,4,7] 0
    RankTree.empty
    RankTree.empty)
    RankTree.empty)
    (RankTree.node 66742578 [7,18,2,12,9,5] 0
    RankTree.empty
    RankTree.empty))
    (RankTree.node 66773179 [7,18,7,2,4,16] 0
    (RankTree.node 66773178 [7,18,7,2,4,15] 0
    (RankTree.node 66742580 [7,18,2,12,9,7] 0
    RankTree.empty
    RankTree.empty)
    RankTree.empty)
    (RankTree.node 66773180 [7,18,7,2,4,17] 0
    RankTree.empty
    RankTree.empty)))
    (RankTree.node 85142396 [15,7,6,4,9,14] 3
    (RankTree.node 85142394 [15,7,6,4,9,12] 3
    (RankTree.node 85142393 [15,7,6,4,9,11] 3
    (RankTree.node 85142392 [15,7,6,4,9,10] 3
    RankTree.empty
    RankTree.empty)
    RankTree.empty)
    (RankTree.node 85142395 [15,7,6,4,9,13] 3
    RankTree.empty
    RankTree.empty))
    (RankTree.node 85204123 [15,7,15,4,9,10] 3
    (RankTree.node 85142398 [15,7,6,4,9,16] 3
    (RankTree.node 85142397 [15,7,6,4,9,15] 3
    RankTree.empty
    RankTree.empty)
    RankTree.empty)
    (RankTree.node 85204124 [15,7,15,4,9,11] 3
    RankTree.empty
    RankTree.empty))))
    (RankTree.node 86315286 [15,16,6,4,9,15] 1
    (RankTree.node 86315281 [15,16,6,4,9,10] 1
    (RankTree.node 85204128 [15,7,15,4,9,15] 3
    (RankTree.node 85204127 [15,7,15,4,9,14] 3
    (RankTree.node 85204126 [15,7,15,4,9,13] 3
    RankTree.empty
    RankTree.empty)
    RankTree.empty)
    (RankTree.node 85204129 [15,7,15,4,9,16] 3
    RankTree.empty
    RankTree.empty))
    (RankTree.node 86315284 [15,16,6,4,9,13] 1
    (RankTree.node 86315283 [15,16,6,4,9,12] 1
    (RankTree.node 86315282 [15,16,6,4,9,11] 1
    RankTree.empty
    RankTree.empty)
    RankTree.empty)
    (RankTree.node 86315285 [15,16,6,4,9,14] 1
    RankTree.empty
    RankTree.empty)))
    (RankTree.node 86377015 [15,16,15,4,9,13] 1
    (RankTree.node 86377013 [15,16,15,4,9,11] 1
    (RankTree.node 86377012 [15,16,15,4,9,10] 1
    (RankTree.node 86315287 [15,16,6,4,9,16] 1
    RankTree.empty
    RankTree.empty)
    RankTree.empty)
    (RankTree.node 86377014 [15,16,15,4,9,12] 1
    RankTree.empty
    RankTree.empty))
    (RankTree.node 86377017 [15,16,15,4,9,15] 1
    (RankTree.node 86377016 [15,16,15,4,9,14] 1
    RankTree.empty
    RankTree.empty)
    (RankTree.node 86377018 [15,16,15,4,9,16] 1
    RankTree.empty
    RankTree.empty))))))

private theorem row_0 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,13,7,17,7,9] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [1,13,7,17,7,9] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([1,13,7,17,7,9], []) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_1 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,13,7,17,7,14] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [1,13,7,17,7,14] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([1,13,7,17,7,14], []) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_2 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,13,7,17,7,15] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [1,13,7,17,7,15] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([1,13,7,17,7,15], []) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_3 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,13,7,17,7,16] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [1,13,7,17,7,16] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([1,13,7,17,7,16], []) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_4 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,18,7,7,13,5] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [1,18,7,7,13,5] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([1,18,7,7,13,5], []) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_5 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,18,7,7,13,6] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [1,18,7,7,13,6] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([1,18,7,7,13,6], []) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_6 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,18,8,10,1,18] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [1,18,8,10,1,18] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([1,18,8,10,1,18], []) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_7 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,18,8,10,3,3] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [1,18,8,10,3,3] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([1,18,8,10,3,3], []) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_8 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,18,8,10,3,4] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [1,18,8,10,3,4] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([1,18,8,10,3,4], []) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_9 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,6,16,14,16,9] 1 = true := by
  have hExact : SevenColumn.prefixPredecessors [3,6,16,14,16,9] = [[1,13,7,17,7,9],[1,13,7,17,7,14]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([3,6,16,14,16,9], [[1,13,7,17,7,9],[1,13,7,17,7,14]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_10 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,6,16,14,16,10] 1 = true := by
  have hExact : SevenColumn.prefixPredecessors [3,6,16,14,16,10] = [[1,13,7,17,7,15]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([3,6,16,14,16,10], [[1,13,7,17,7,15]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_11 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,6,16,14,16,11] 1 = true := by
  have hExact : SevenColumn.prefixPredecessors [3,6,16,14,16,11] = [[1,13,7,17,7,15]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([3,6,16,14,16,11], [[1,13,7,17,7,15]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_12 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,6,16,14,16,12] 1 = true := by
  have hExact : SevenColumn.prefixPredecessors [3,6,16,14,16,12] = [[1,13,7,17,7,16]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([3,6,16,14,16,12], [[1,13,7,17,7,16]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_13 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,16,15,15,6,12] 1 = true := by
  have hExact : SevenColumn.prefixPredecessors [3,16,15,15,6,12] = [[1,18,7,7,13,5]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([3,16,15,15,6,12], [[1,18,7,7,13,5]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_14 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,16,15,15,6,13] 1 = true := by
  have hExact : SevenColumn.prefixPredecessors [3,16,15,15,6,13] = [[1,18,7,7,13,6]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([3,16,15,15,6,13], [[1,18,7,7,13,6]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_15 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,16,18,0,4,17] 1 = true := by
  have hExact : SevenColumn.prefixPredecessors [3,16,18,0,4,17] = [[1,18,8,10,1,18]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([3,16,18,0,4,17], [[1,18,8,10,1,18]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_16 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,16,18,0,4,18] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [3,16,18,0,4,18] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([3,16,18,0,4,18], []) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_17 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,16,18,0,7,7] 1 = true := by
  have hExact : SevenColumn.prefixPredecessors [3,16,18,0,7,7] = [[1,18,8,10,3,3]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([3,16,18,0,7,7], [[1,18,8,10,3,3]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_18 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,16,18,0,7,8] 1 = true := by
  have hExact : SevenColumn.prefixPredecessors [3,16,18,0,7,8] = [[1,18,8,10,3,4]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([3,16,18,0,7,8], [[1,18,8,10,3,4]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_19 :
    checkRow rankTree SevenColumn.prefixPredecessors [6,13,13,10,14,0] 4 = true := by
  have hExact : SevenColumn.prefixPredecessors [6,13,13,10,14,0] = [[3,6,16,14,16,9],[15,7,6,4,9,10],[15,7,15,4,9,10],[15,16,6,4,9,10],[15,16,15,4,9,10]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnPredecessors.checked_rows
      (show ([6,13,13,10,14,0], [[3,6,16,14,16,9],[15,7,6,4,9,10],[15,7,15,4,9,10],[15,16,6,4,9,10],[15,16,15,4,9,10]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_20 :
    checkRow rankTree SevenColumn.prefixPredecessors [6,13,13,10,14,1] 4 = true := by
  have hExact : SevenColumn.prefixPredecessors [6,13,13,10,14,1] = [[3,6,16,14,16,10],[15,7,6,4,9,11],[15,7,15,4,9,11],[15,16,6,4,9,11],[15,16,15,4,9,11]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnPredecessors.checked_rows
      (show ([6,13,13,10,14,1], [[3,6,16,14,16,10],[15,7,6,4,9,11],[15,7,15,4,9,11],[15,16,6,4,9,11],[15,16,15,4,9,11]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_21 :
    checkRow rankTree SevenColumn.prefixPredecessors [6,13,13,10,14,2] 4 = true := by
  have hExact : SevenColumn.prefixPredecessors [6,13,13,10,14,2] = [[3,6,16,14,16,10],[15,7,6,4,9,12],[15,7,15,4,9,12],[15,16,6,4,9,12],[15,16,15,4,9,12]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnPredecessors.checked_rows
      (show ([6,13,13,10,14,2], [[3,6,16,14,16,10],[15,7,6,4,9,12],[15,7,15,4,9,12],[15,16,6,4,9,12],[15,16,15,4,9,12]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_22 :
    checkRow rankTree SevenColumn.prefixPredecessors [6,13,13,10,14,3] 4 = true := by
  have hExact : SevenColumn.prefixPredecessors [6,13,13,10,14,3] = [[3,6,16,14,16,11],[15,7,6,4,9,13],[15,7,15,4,9,13],[15,16,6,4,9,13],[15,16,15,4,9,13]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnPredecessors.checked_rows
      (show ([6,13,13,10,14,3], [[3,6,16,14,16,11],[15,7,6,4,9,13],[15,7,15,4,9,13],[15,16,6,4,9,13],[15,16,15,4,9,13]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_23 :
    checkRow rankTree SevenColumn.prefixPredecessors [6,13,13,10,14,4] 4 = true := by
  have hExact : SevenColumn.prefixPredecessors [6,13,13,10,14,4] = [[3,6,16,14,16,11],[15,7,6,4,9,14],[15,7,15,4,9,14],[15,16,6,4,9,14],[15,16,15,4,9,14]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnPredecessors.checked_rows
      (show ([6,13,13,10,14,4], [[3,6,16,14,16,11],[15,7,6,4,9,14],[15,7,15,4,9,14],[15,16,6,4,9,14],[15,16,15,4,9,14]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_24 :
    checkRow rankTree SevenColumn.prefixPredecessors [6,13,13,10,14,5] 4 = true := by
  have hExact : SevenColumn.prefixPredecessors [6,13,13,10,14,5] = [[3,6,16,14,16,12],[15,7,6,4,9,15],[15,7,15,4,9,15],[15,16,6,4,9,15],[15,16,15,4,9,15]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnPredecessors.checked_rows
      (show ([6,13,13,10,14,5], [[3,6,16,14,16,12],[15,7,6,4,9,15],[15,7,15,4,9,15],[15,16,6,4,9,15],[15,16,15,4,9,15]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_25 :
    checkRow rankTree SevenColumn.prefixPredecessors [6,13,13,10,14,6] 4 = true := by
  have hExact : SevenColumn.prefixPredecessors [6,13,13,10,14,6] = [[3,6,16,14,16,12],[15,7,6,4,9,16],[15,7,15,4,9,16],[15,16,6,4,9,16],[15,16,15,4,9,16]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnPredecessors.checked_rows
      (show ([6,13,13,10,14,6], [[3,6,16,14,16,12],[15,7,6,4,9,16],[15,7,15,4,9,16],[15,16,6,4,9,16],[15,16,15,4,9,16]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_26 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,13,12,11,14,4] 2 = true := by
  have hExact : SevenColumn.prefixPredecessors [7,13,12,11,14,4] = [[3,16,15,15,6,12]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([7,13,12,11,14,4], [[3,16,15,15,6,12]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_27 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,13,12,11,14,5] 2 = true := by
  have hExact : SevenColumn.prefixPredecessors [7,13,12,11,14,5] = [[3,16,15,15,6,12]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([7,13,12,11,14,5], [[3,16,15,15,6,12]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_28 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,13,12,11,14,6] 2 = true := by
  have hExact : SevenColumn.prefixPredecessors [7,13,12,11,14,6] = [[3,16,15,15,6,13]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([7,13,12,11,14,6], [[3,16,15,15,6,13]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_29 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,13,12,11,14,7] 2 = true := by
  have hExact : SevenColumn.prefixPredecessors [7,13,12,11,14,7] = [[3,16,15,15,6,13]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([7,13,12,11,14,7], [[3,16,15,15,6,13]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_30 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,13,17,1,9,15] 2 = true := by
  have hExact : SevenColumn.prefixPredecessors [7,13,17,1,9,15] = [[3,16,18,0,4,17]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([7,13,17,1,9,15], [[3,16,18,0,4,17]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_31 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,13,17,1,9,16] 1 = true := by
  have hExact : SevenColumn.prefixPredecessors [7,13,17,1,9,16] = [[3,16,18,0,4,18]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([7,13,17,1,9,16], [[3,16,18,0,4,18]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_32 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,13,17,1,9,17] 1 = true := by
  have hExact : SevenColumn.prefixPredecessors [7,13,17,1,9,17] = [[3,16,18,0,4,18]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([7,13,17,1,9,17], [[3,16,18,0,4,18]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_33 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,13,17,1,9,18] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [7,13,17,1,9,18] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([7,13,17,1,9,18], []) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_34 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,13,17,1,14,14] 2 = true := by
  have hExact : SevenColumn.prefixPredecessors [7,13,17,1,14,14] = [[3,16,18,0,7,7]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([7,13,17,1,14,14], [[3,16,18,0,7,7]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_35 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,13,17,1,14,15] 2 = true := by
  have hExact : SevenColumn.prefixPredecessors [7,13,17,1,14,15] = [[3,16,18,0,7,7]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([7,13,17,1,14,15], [[3,16,18,0,7,7]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_36 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,13,17,1,14,16] 2 = true := by
  have hExact : SevenColumn.prefixPredecessors [7,13,17,1,14,16] = [[3,16,18,0,7,8]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([7,13,17,1,14,16], [[3,16,18,0,7,8]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_37 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,13,17,1,14,17] 2 = true := by
  have hExact : SevenColumn.prefixPredecessors [7,13,17,1,14,17] = [[3,16,18,0,7,8]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([7,13,17,1,14,17], [[3,16,18,0,7,8]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_38 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,18,2,12,4,5] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [7,18,2,12,4,5] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([7,18,2,12,4,5], []) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_39 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,18,2,12,4,6] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [7,18,2,12,4,6] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([7,18,2,12,4,6], []) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_40 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,18,2,12,4,7] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [7,18,2,12,4,7] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([7,18,2,12,4,7], []) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_41 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,18,2,12,4,8] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [7,18,2,12,4,8] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([7,18,2,12,4,8], []) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_42 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,18,2,12,9,4] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [7,18,2,12,9,4] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([7,18,2,12,9,4], []) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_43 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,18,2,12,9,5] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [7,18,2,12,9,5] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([7,18,2,12,9,5], []) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_44 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,18,2,12,9,6] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [7,18,2,12,9,6] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([7,18,2,12,9,6], []) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_45 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,18,2,12,9,7] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [7,18,2,12,9,7] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([7,18,2,12,9,7], []) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_46 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,18,7,2,4,15] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [7,18,7,2,4,15] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([7,18,7,2,4,15], []) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_47 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,18,7,2,4,16] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [7,18,7,2,4,16] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([7,18,7,2,4,16], []) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_48 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,18,7,2,4,17] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [7,18,7,2,4,17] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([7,18,7,2,4,17], []) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_49 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,18,7,2,4,18] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [7,18,7,2,4,18] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([7,18,7,2,4,18], []) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_50 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,7,6,4,9,10] 3 = true := by
  have hExact : SevenColumn.prefixPredecessors [15,7,6,4,9,10] = [[7,13,12,11,14,4]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([15,7,6,4,9,10], [[7,13,12,11,14,4]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_51 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,7,6,4,9,11] 3 = true := by
  have hExact : SevenColumn.prefixPredecessors [15,7,6,4,9,11] = [[7,13,12,11,14,5]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([15,7,6,4,9,11], [[7,13,12,11,14,5]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_52 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,7,6,4,9,12] 3 = true := by
  have hExact : SevenColumn.prefixPredecessors [15,7,6,4,9,12] = [[7,13,12,11,14,5]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([15,7,6,4,9,12], [[7,13,12,11,14,5]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_53 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,7,6,4,9,13] 3 = true := by
  have hExact : SevenColumn.prefixPredecessors [15,7,6,4,9,13] = [[7,13,12,11,14,6]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([15,7,6,4,9,13], [[7,13,12,11,14,6]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_54 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,7,6,4,9,14] 3 = true := by
  have hExact : SevenColumn.prefixPredecessors [15,7,6,4,9,14] = [[7,13,12,11,14,6]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([15,7,6,4,9,14], [[7,13,12,11,14,6]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_55 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,7,6,4,9,15] 3 = true := by
  have hExact : SevenColumn.prefixPredecessors [15,7,6,4,9,15] = [[7,13,12,11,14,7]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([15,7,6,4,9,15], [[7,13,12,11,14,7]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_56 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,7,6,4,9,16] 3 = true := by
  have hExact : SevenColumn.prefixPredecessors [15,7,6,4,9,16] = [[7,13,12,11,14,7]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([15,7,6,4,9,16], [[7,13,12,11,14,7]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_57 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,7,15,4,9,10] 3 = true := by
  have hExact : SevenColumn.prefixPredecessors [15,7,15,4,9,10] = [[7,13,17,1,9,15],[7,13,17,1,14,14]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([15,7,15,4,9,10], [[7,13,17,1,9,15],[7,13,17,1,14,14]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_58 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,7,15,4,9,11] 3 = true := by
  have hExact : SevenColumn.prefixPredecessors [15,7,15,4,9,11] = [[7,13,17,1,9,15],[7,13,17,1,14,15]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([15,7,15,4,9,11], [[7,13,17,1,9,15],[7,13,17,1,14,15]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_59 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,7,15,4,9,12] 3 = true := by
  have hExact : SevenColumn.prefixPredecessors [15,7,15,4,9,12] = [[7,13,17,1,9,16],[7,13,17,1,14,15]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([15,7,15,4,9,12], [[7,13,17,1,9,16],[7,13,17,1,14,15]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_60 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,7,15,4,9,13] 3 = true := by
  have hExact : SevenColumn.prefixPredecessors [15,7,15,4,9,13] = [[7,13,17,1,9,16],[7,13,17,1,14,16]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([15,7,15,4,9,13], [[7,13,17,1,9,16],[7,13,17,1,14,16]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_61 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,7,15,4,9,14] 3 = true := by
  have hExact : SevenColumn.prefixPredecessors [15,7,15,4,9,14] = [[7,13,17,1,9,17],[7,13,17,1,14,16]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([15,7,15,4,9,14], [[7,13,17,1,9,17],[7,13,17,1,14,16]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_62 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,7,15,4,9,15] 3 = true := by
  have hExact : SevenColumn.prefixPredecessors [15,7,15,4,9,15] = [[7,13,17,1,9,17],[7,13,17,1,14,17]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([15,7,15,4,9,15], [[7,13,17,1,9,17],[7,13,17,1,14,17]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_63 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,7,15,4,9,16] 3 = true := by
  have hExact : SevenColumn.prefixPredecessors [15,7,15,4,9,16] = [[7,13,17,1,9,18],[7,13,17,1,14,17]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([15,7,15,4,9,16], [[7,13,17,1,9,18],[7,13,17,1,14,17]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_64 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,16,6,4,9,10] 1 = true := by
  have hExact : SevenColumn.prefixPredecessors [15,16,6,4,9,10] = [[7,18,2,12,4,5],[7,18,2,12,9,4]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([15,16,6,4,9,10], [[7,18,2,12,4,5],[7,18,2,12,9,4]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_65 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,16,6,4,9,11] 1 = true := by
  have hExact : SevenColumn.prefixPredecessors [15,16,6,4,9,11] = [[7,18,2,12,4,5],[7,18,2,12,9,5]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([15,16,6,4,9,11], [[7,18,2,12,4,5],[7,18,2,12,9,5]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_66 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,16,6,4,9,12] 1 = true := by
  have hExact : SevenColumn.prefixPredecessors [15,16,6,4,9,12] = [[7,18,2,12,4,6],[7,18,2,12,9,5]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([15,16,6,4,9,12], [[7,18,2,12,4,6],[7,18,2,12,9,5]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_67 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,16,6,4,9,13] 1 = true := by
  have hExact : SevenColumn.prefixPredecessors [15,16,6,4,9,13] = [[7,18,2,12,4,6],[7,18,2,12,9,6]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([15,16,6,4,9,13], [[7,18,2,12,4,6],[7,18,2,12,9,6]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_68 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,16,6,4,9,14] 1 = true := by
  have hExact : SevenColumn.prefixPredecessors [15,16,6,4,9,14] = [[7,18,2,12,4,7],[7,18,2,12,9,6]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([15,16,6,4,9,14], [[7,18,2,12,4,7],[7,18,2,12,9,6]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_69 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,16,6,4,9,15] 1 = true := by
  have hExact : SevenColumn.prefixPredecessors [15,16,6,4,9,15] = [[7,18,2,12,4,7],[7,18,2,12,9,7]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([15,16,6,4,9,15], [[7,18,2,12,4,7],[7,18,2,12,9,7]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_70 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,16,6,4,9,16] 1 = true := by
  have hExact : SevenColumn.prefixPredecessors [15,16,6,4,9,16] = [[7,18,2,12,4,8],[7,18,2,12,9,7]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([15,16,6,4,9,16], [[7,18,2,12,4,8],[7,18,2,12,9,7]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_71 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,16,15,4,9,10] 1 = true := by
  have hExact : SevenColumn.prefixPredecessors [15,16,15,4,9,10] = [[7,18,7,2,4,15]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([15,16,15,4,9,10], [[7,18,7,2,4,15]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_72 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,16,15,4,9,11] 1 = true := by
  have hExact : SevenColumn.prefixPredecessors [15,16,15,4,9,11] = [[7,18,7,2,4,15]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([15,16,15,4,9,11], [[7,18,7,2,4,15]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_73 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,16,15,4,9,12] 1 = true := by
  have hExact : SevenColumn.prefixPredecessors [15,16,15,4,9,12] = [[7,18,7,2,4,16]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([15,16,15,4,9,12], [[7,18,7,2,4,16]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_74 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,16,15,4,9,13] 1 = true := by
  have hExact : SevenColumn.prefixPredecessors [15,16,15,4,9,13] = [[7,18,7,2,4,16]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([15,16,15,4,9,13], [[7,18,7,2,4,16]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_75 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,16,15,4,9,14] 1 = true := by
  have hExact : SevenColumn.prefixPredecessors [15,16,15,4,9,14] = [[7,18,7,2,4,17]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([15,16,15,4,9,14], [[7,18,7,2,4,17]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_76 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,16,15,4,9,15] 1 = true := by
  have hExact : SevenColumn.prefixPredecessors [15,16,15,4,9,15] = [[7,18,7,2,4,17]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([15,16,15,4,9,15], [[7,18,7,2,4,17]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_77 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,16,15,4,9,16] 1 = true := by
  have hExact : SevenColumn.prefixPredecessors [15,16,15,4,9,16] = [[7,18,7,2,4,18]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.checked_rows
      (show ([15,16,15,4,9,16], [[7,18,7,2,4,18]]) ∈
        _root_.Direct196Nongrowth.FirstJSixColumnDescendantPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

theorem checked_rows : CheckedRows rankTree SevenColumn.prefixPredecessors := by
  change (((((((True ∧ checkRow rankTree SevenColumn.prefixPredecessors [1,13,7,17,7,9] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [1,13,7,17,7,14] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [1,13,7,17,7,15] 0 = true ∧ (True ∧ checkRow rankTree SevenColumn.prefixPredecessors [1,13,7,17,7,16] 0 = true ∧ True)) ∧ checkRow rankTree SevenColumn.prefixPredecessors [1,18,7,7,13,5] 0 = true ∧ (((True ∧ checkRow rankTree SevenColumn.prefixPredecessors [1,18,7,7,13,6] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [1,18,8,10,1,18] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [1,18,8,10,3,3] 0 = true ∧ (True ∧ checkRow rankTree SevenColumn.prefixPredecessors [1,18,8,10,3,4] 0 = true ∧ True))) ∧ checkRow rankTree SevenColumn.prefixPredecessors [3,6,16,14,16,9] 1 = true ∧ ((((True ∧ checkRow rankTree SevenColumn.prefixPredecessors [3,6,16,14,16,10] 1 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [3,6,16,14,16,11] 1 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [3,6,16,14,16,12] 1 = true ∧ (True ∧ checkRow rankTree SevenColumn.prefixPredecessors [3,16,15,15,6,12] 1 = true ∧ True)) ∧ checkRow rankTree SevenColumn.prefixPredecessors [3,16,15,15,6,13] 1 = true ∧ (((True ∧ checkRow rankTree SevenColumn.prefixPredecessors [3,16,18,0,4,17] 1 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [3,16,18,0,4,18] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [3,16,18,0,7,7] 1 = true ∧ (True ∧ checkRow rankTree SevenColumn.prefixPredecessors [3,16,18,0,7,8] 1 = true ∧ True)))) ∧ checkRow rankTree SevenColumn.prefixPredecessors [6,13,13,10,14,0] 4 = true ∧ (((((True ∧ checkRow rankTree SevenColumn.prefixPredecessors [6,13,13,10,14,1] 4 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [6,13,13,10,14,2] 4 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [6,13,13,10,14,3] 4 = true ∧ (True ∧ checkRow rankTree SevenColumn.prefixPredecessors [6,13,13,10,14,4] 4 = true ∧ True)) ∧ checkRow rankTree SevenColumn.prefixPredecessors [6,13,13,10,14,5] 4 = true ∧ (((True ∧ checkRow rankTree SevenColumn.prefixPredecessors [6,13,13,10,14,6] 4 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [7,13,12,11,14,4] 2 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [7,13,12,11,14,5] 2 = true ∧ (True ∧ checkRow rankTree SevenColumn.prefixPredecessors [7,13,12,11,14,6] 2 = true ∧ True))) ∧ checkRow rankTree SevenColumn.prefixPredecessors [7,13,12,11,14,7] 2 = true ∧ ((((True ∧ checkRow rankTree SevenColumn.prefixPredecessors [7,13,17,1,9,15] 2 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [7,13,17,1,9,16] 1 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [7,13,17,1,9,17] 1 = true ∧ (True ∧ checkRow rankTree SevenColumn.prefixPredecessors [7,13,17,1,9,18] 0 = true ∧ True)) ∧ checkRow rankTree SevenColumn.prefixPredecessors [7,13,17,1,14,14] 2 = true ∧ (((True ∧ checkRow rankTree SevenColumn.prefixPredecessors [7,13,17,1,14,15] 2 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [7,13,17,1,14,16] 2 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [7,13,17,1,14,17] 2 = true ∧ (True ∧ checkRow rankTree SevenColumn.prefixPredecessors [7,18,2,12,4,5] 0 = true ∧ True))))) ∧ checkRow rankTree SevenColumn.prefixPredecessors [7,18,2,12,4,6] 0 = true ∧ ((((((True ∧ checkRow rankTree SevenColumn.prefixPredecessors [7,18,2,12,4,7] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [7,18,2,12,4,8] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [7,18,2,12,9,4] 0 = true ∧ (True ∧ checkRow rankTree SevenColumn.prefixPredecessors [7,18,2,12,9,5] 0 = true ∧ True)) ∧ checkRow rankTree SevenColumn.prefixPredecessors [7,18,2,12,9,6] 0 = true ∧ (((True ∧ checkRow rankTree SevenColumn.prefixPredecessors [7,18,2,12,9,7] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [7,18,7,2,4,15] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [7,18,7,2,4,16] 0 = true ∧ (True ∧ checkRow rankTree SevenColumn.prefixPredecessors [7,18,7,2,4,17] 0 = true ∧ True))) ∧ checkRow rankTree SevenColumn.prefixPredecessors [7,18,7,2,4,18] 0 = true ∧ ((((True ∧ checkRow rankTree SevenColumn.prefixPredecessors [15,7,6,4,9,10] 3 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [15,7,6,4,9,11] 3 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [15,7,6,4,9,12] 3 = true ∧ (True ∧ checkRow rankTree SevenColumn.prefixPredecessors [15,7,6,4,9,13] 3 = true ∧ True)) ∧ checkRow rankTree SevenColumn.prefixPredecessors [15,7,6,4,9,14] 3 = true ∧ (((True ∧ checkRow rankTree SevenColumn.prefixPredecessors [15,7,6,4,9,15] 3 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [15,7,6,4,9,16] 3 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [15,7,15,4,9,10] 3 = true ∧ (True ∧ checkRow rankTree SevenColumn.prefixPredecessors [15,7,15,4,9,11] 3 = true ∧ True)))) ∧ checkRow rankTree SevenColumn.prefixPredecessors [15,7,15,4,9,12] 3 = true ∧ (((((True ∧ checkRow rankTree SevenColumn.prefixPredecessors [15,7,15,4,9,13] 3 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [15,7,15,4,9,14] 3 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [15,7,15,4,9,15] 3 = true ∧ (True ∧ checkRow rankTree SevenColumn.prefixPredecessors [15,7,15,4,9,16] 3 = true ∧ True)) ∧ checkRow rankTree SevenColumn.prefixPredecessors [15,16,6,4,9,10] 1 = true ∧ (((True ∧ checkRow rankTree SevenColumn.prefixPredecessors [15,16,6,4,9,11] 1 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [15,16,6,4,9,12] 1 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [15,16,6,4,9,13] 1 = true ∧ (True ∧ checkRow rankTree SevenColumn.prefixPredecessors [15,16,6,4,9,14] 1 = true ∧ True))) ∧ checkRow rankTree SevenColumn.prefixPredecessors [15,16,6,4,9,15] 1 = true ∧ ((((True ∧ checkRow rankTree SevenColumn.prefixPredecessors [15,16,6,4,9,16] 1 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [15,16,15,4,9,10] 1 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [15,16,15,4,9,11] 1 = true ∧ (True ∧ checkRow rankTree SevenColumn.prefixPredecessors [15,16,15,4,9,12] 1 = true ∧ True)) ∧ checkRow rankTree SevenColumn.prefixPredecessors [15,16,15,4,9,13] 1 = true ∧ ((True ∧ checkRow rankTree SevenColumn.prefixPredecessors [15,16,15,4,9,14] 1 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [15,16,15,4,9,15] 1 = true ∧ (True ∧ checkRow rankTree SevenColumn.prefixPredecessors [15,16,15,4,9,16] 1 = true ∧ True))))))
  exact ⟨⟨⟨⟨⟨⟨⟨True.intro, row_0, True.intro⟩, row_1, True.intro⟩, row_2, ⟨True.intro, row_3, True.intro⟩⟩, row_4, ⟨⟨⟨True.intro, row_5, True.intro⟩, row_6, True.intro⟩, row_7, ⟨True.intro, row_8, True.intro⟩⟩⟩, row_9, ⟨⟨⟨⟨True.intro, row_10, True.intro⟩, row_11, True.intro⟩, row_12, ⟨True.intro, row_13, True.intro⟩⟩, row_14, ⟨⟨⟨True.intro, row_15, True.intro⟩, row_16, True.intro⟩, row_17, ⟨True.intro, row_18, True.intro⟩⟩⟩⟩, row_19, ⟨⟨⟨⟨⟨True.intro, row_20, True.intro⟩, row_21, True.intro⟩, row_22, ⟨True.intro, row_23, True.intro⟩⟩, row_24, ⟨⟨⟨True.intro, row_25, True.intro⟩, row_26, True.intro⟩, row_27, ⟨True.intro, row_28, True.intro⟩⟩⟩, row_29, ⟨⟨⟨⟨True.intro, row_30, True.intro⟩, row_31, True.intro⟩, row_32, ⟨True.intro, row_33, True.intro⟩⟩, row_34, ⟨⟨⟨True.intro, row_35, True.intro⟩, row_36, True.intro⟩, row_37, ⟨True.intro, row_38, True.intro⟩⟩⟩⟩⟩, row_39, ⟨⟨⟨⟨⟨⟨True.intro, row_40, True.intro⟩, row_41, True.intro⟩, row_42, ⟨True.intro, row_43, True.intro⟩⟩, row_44, ⟨⟨⟨True.intro, row_45, True.intro⟩, row_46, True.intro⟩, row_47, ⟨True.intro, row_48, True.intro⟩⟩⟩, row_49, ⟨⟨⟨⟨True.intro, row_50, True.intro⟩, row_51, True.intro⟩, row_52, ⟨True.intro, row_53, True.intro⟩⟩, row_54, ⟨⟨⟨True.intro, row_55, True.intro⟩, row_56, True.intro⟩, row_57, ⟨True.intro, row_58, True.intro⟩⟩⟩⟩, row_59, ⟨⟨⟨⟨⟨True.intro, row_60, True.intro⟩, row_61, True.intro⟩, row_62, ⟨True.intro, row_63, True.intro⟩⟩, row_64, ⟨⟨⟨True.intro, row_65, True.intro⟩, row_66, True.intro⟩, row_67, ⟨True.intro, row_68, True.intro⟩⟩⟩, row_69, ⟨⟨⟨⟨True.intro, row_70, True.intro⟩, row_71, True.intro⟩, row_72, ⟨True.intro, row_73, True.intro⟩⟩, row_74, ⟨⟨True.intro, row_75, True.intro⟩, row_76, ⟨True.intro, row_77, True.intro⟩⟩⟩⟩⟩⟩

theorem checked_initials : excludedJ.all (checkInitial rankTree 4) = true := by
  decide

theorem numeric196_after55_no_low_first_J
    (t : Nat) (ht : 55 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) :
    wordPrefix (columnSum d L) 6 ∉ excludedJ := by
  intro hroot
  have hc := (List.all_eq_true.mp checked_initials)
    (wordPrefix (columnSum d L) 6) hroot
  obtain ⟨r, hr, hr4⟩ := checkInitial_sound hc
  have htime := Actual196VariableWidthRank.numeric196_time_le_rank
    rankTree 6 (by omega) (by omega) checked_rows
    t (by omega) d L hd r hr
  omega

#print axioms checked_rows
#print axioms checked_initials
#print axioms numeric196_after55_no_low_first_J
end Direct196Nongrowth.FirstJSixColumnLowTailCertificate
