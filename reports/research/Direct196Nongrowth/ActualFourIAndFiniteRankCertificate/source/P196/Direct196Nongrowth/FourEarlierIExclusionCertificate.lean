import P196.Direct196Nongrowth.EarlierFiveAncestryCuts
import P196.Direct196Nongrowth.FourEarlierFifteenPredecessors
import P196.Direct196Nongrowth.FourEarlierFourteenPredecessors
import P196.Direct196Nongrowth.FourEarlierFiftyPredecessors
import P196.Direct196Nongrowth.FourEarlierSixtySevenPredecessors

/-! SOURCE_ONLY_UNCOMPILED. Forty new saved complete rows and one accepted
rank-zero leaf exclude eleven earlier I prefixes. Old inverse and generic
numeric rank proofs are reused, without a new caller premise. -/
namespace P196.Direct196Nongrowth.FourEarlierIExclusionCertificate
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem exact_table_row (rows : List (Word × List Word)) (p : Word)
    (qs : List Word)
    (checked : rows.all (fun row => decide
      (SevenColumn.prefixPredecessors row.1 = row.2)) = true)
    (member : (p, qs) ∈ rows) : SevenColumn.prefixPredecessors p = qs := by
  exact of_decide_eq_true ((List.all_eq_true.mp checked) (p, qs) member)

private theorem existing_zero_empty :
    SevenColumn.prefixPredecessors [1,2,18,16,17] = [] := by
  have hr : lookup EarlierFiveAncestryCuts.rankTree [1,2,18,16,17] = some 0 := by
    decide
  cases hpred : SevenColumn.prefixPredecessors [1,2,18,16,17] with
  | nil => rfl
  | cons q qs =>
      have hq : q ∈ SevenColumn.prefixPredecessors [1,2,18,16,17] := by
        simp [hpred]
      obtain ⟨s, _hs, hlt⟩ :=
        checkedRows_closed EarlierFiveAncestryCuts.checked_rows hr hq
      omega

def excludedI : List Word := [[2,5,17,14,15],[13,7,8,2,18],[13,7,17,2,9],[13,7,17,2,18],[13,7,17,11,18],[13,16,8,2,9],[13,16,8,2,18],[13,16,8,11,18],[13,16,17,2,9],[13,16,17,2,18],[13,16,17,11,18]]

def rankTree : RankTree :=
  (RankTree.node 2930251 [3,9,4,0,14] 1
    (RankTree.node 2706603 [1,14,11,9,15] 0
    (RankTree.node 2706194 [1,14,10,7,5] 0
    (RankTree.node 2672090 [1,9,10,17,6] 0
    (RankTree.node 2672089 [1,9,10,17,5] 0
    (RankTree.node 2626957 [1,2,18,16,17] 0
    RankTree.empty
    RankTree.empty)
    RankTree.empty)
    (RankTree.node 2698445 [1,13,7,17,8] 0
    (RankTree.node 2672111 [1,9,10,18,8] 0
    RankTree.empty
    RankTree.empty)
    RankTree.empty))
    (RankTree.node 2706217 [1,14,10,8,9] 0
    (RankTree.node 2706196 [1,14,10,7,7] 0
    (RankTree.node 2706195 [1,14,10,7,6] 0
    RankTree.empty
    RankTree.empty)
    RankTree.empty)
    (RankTree.node 2706602 [1,14,11,9,14] 0
    RankTree.empty
    RankTree.empty)))
    (RankTree.node 2929452 [3,9,1,15,13] 1
    (RankTree.node 2914276 [3,6,16,14,18] 1
    (RankTree.node 2777454 [2,5,17,14,15] 1
    (RankTree.node 2706604 [1,14,11,9,16] 0
    RankTree.empty
    RankTree.empty)
    RankTree.empty)
    (RankTree.node 2929450 [3,9,1,15,11] 1
    RankTree.empty
    RankTree.empty))
    (RankTree.node 2930246 [3,9,4,0,9] 1
    (RankTree.node 2929495 [3,9,1,17,18] 1
    (RankTree.node 2929453 [3,9,1,15,14] 1
    RankTree.empty
    RankTree.empty)
    RankTree.empty)
    (RankTree.node 2930249 [3,9,4,0,12] 1
    RankTree.empty
    RankTree.empty))))
    (RankTree.node 4221229 [13,7,8,2,18] 3
    (RankTree.node 3382787 [6,18,3,11,8] 2
    (RankTree.node 3353704 [6,13,18,0,14] 0
    (RankTree.node 3353699 [6,13,18,0,9] 0
    (RankTree.node 3352093 [6,13,13,10,18] 2
    RankTree.empty
    RankTree.empty)
    RankTree.empty)
    (RankTree.node 3382783 [6,18,3,11,4] 2
    (RankTree.node 3353794 [6,13,18,5,9] 0
    RankTree.empty
    RankTree.empty)
    RankTree.empty))
    (RankTree.node 3384398 [6,18,8,1,4] 2
    (RankTree.node 3382873 [6,18,3,15,18] 2
    (RankTree.node 3382788 [6,18,3,11,9] 2
    RankTree.empty
    RankTree.empty)
    RankTree.empty)
    (RankTree.node 3384403 [6,18,8,1,9] 2
    RankTree.empty
    RankTree.empty)))
    (RankTree.node 4282960 [13,16,8,2,18] 3
    (RankTree.node 4224649 [13,7,17,11,18] 1
    (RankTree.node 4224478 [13,7,17,2,18] 0
    (RankTree.node 4224469 [13,7,17,2,9] 1
    RankTree.empty
    RankTree.empty)
    RankTree.empty)
    (RankTree.node 4282951 [13,16,8,2,9] 3
    RankTree.empty
    RankTree.empty))
    (RankTree.node 4286209 [13,16,17,2,18] 3
    (RankTree.node 4286200 [13,16,17,2,9] 3
    (RankTree.node 4283131 [13,16,8,11,18] 3
    RankTree.empty
    RankTree.empty)
    RankTree.empty)
    (RankTree.node 4286380 [13,16,17,11,18] 0
    RankTree.empty
    RankTree.empty)))))

private theorem row_0 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,2,18,16,17] 0 = true := by
  simp only [checkRow, existing_zero_empty, List.all_nil]

private theorem row_1 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,9,10,17,5] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [1,9,10,17,5] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierSixtySevenPredecessors.checked_rows
      (show ([1,9,10,17,5], []) ∈
        _root_.Direct196Nongrowth.FourEarlierSixtySevenPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_2 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,9,10,17,6] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [1,9,10,17,6] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierSixtySevenPredecessors.checked_rows
      (show ([1,9,10,17,6], []) ∈
        _root_.Direct196Nongrowth.FourEarlierSixtySevenPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_3 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,9,10,18,8] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [1,9,10,18,8] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierSixtySevenPredecessors.checked_rows
      (show ([1,9,10,18,8], []) ∈
        _root_.Direct196Nongrowth.FourEarlierSixtySevenPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_4 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,13,7,17,8] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [1,13,7,17,8] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierSixtySevenPredecessors.checked_rows
      (show ([1,13,7,17,8], []) ∈
        _root_.Direct196Nongrowth.FourEarlierSixtySevenPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_5 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,14,10,7,5] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [1,14,10,7,5] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierSixtySevenPredecessors.checked_rows
      (show ([1,14,10,7,5], []) ∈
        _root_.Direct196Nongrowth.FourEarlierSixtySevenPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_6 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,14,10,7,6] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [1,14,10,7,6] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierSixtySevenPredecessors.checked_rows
      (show ([1,14,10,7,6], []) ∈
        _root_.Direct196Nongrowth.FourEarlierSixtySevenPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_7 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,14,10,7,7] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [1,14,10,7,7] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierSixtySevenPredecessors.checked_rows
      (show ([1,14,10,7,7], []) ∈
        _root_.Direct196Nongrowth.FourEarlierSixtySevenPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_8 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,14,10,8,9] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [1,14,10,8,9] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierSixtySevenPredecessors.checked_rows
      (show ([1,14,10,8,9], []) ∈
        _root_.Direct196Nongrowth.FourEarlierSixtySevenPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_9 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,14,11,9,14] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [1,14,11,9,14] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierSixtySevenPredecessors.checked_rows
      (show ([1,14,11,9,14], []) ∈
        _root_.Direct196Nongrowth.FourEarlierSixtySevenPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_10 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,14,11,9,15] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [1,14,11,9,15] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierSixtySevenPredecessors.checked_rows
      (show ([1,14,11,9,15], []) ∈
        _root_.Direct196Nongrowth.FourEarlierSixtySevenPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_11 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,14,11,9,16] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [1,14,11,9,16] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierSixtySevenPredecessors.checked_rows
      (show ([1,14,11,9,16], []) ∈
        _root_.Direct196Nongrowth.FourEarlierSixtySevenPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_12 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,5,17,14,15] 1 = true := by
  have hExact : SevenColumn.prefixPredecessors [2,5,17,14,15] = [[1,2,18,16,17]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierFifteenPredecessors.checked_rows
      (show ([2,5,17,14,15], [[1,2,18,16,17]]) ∈
        _root_.Direct196Nongrowth.FourEarlierFifteenPredecessors.fifteenRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_13 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,6,16,14,18] 1 = true := by
  have hExact : SevenColumn.prefixPredecessors [3,6,16,14,18] = [[1,13,7,17,8]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierFiftyPredecessors.checked_rows
      (show ([3,6,16,14,18], [[1,13,7,17,8]]) ∈
        _root_.Direct196Nongrowth.FourEarlierFiftyPredecessors.fiftyRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_14 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,9,1,15,11] 1 = true := by
  have hExact : SevenColumn.prefixPredecessors [3,9,1,15,11] = [[1,9,10,17,5],[1,14,10,7,5]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierFiftyPredecessors.checked_rows
      (show ([3,9,1,15,11], [[1,9,10,17,5],[1,14,10,7,5]]) ∈
        _root_.Direct196Nongrowth.FourEarlierFiftyPredecessors.fiftyRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_15 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,9,1,15,13] 1 = true := by
  have hExact : SevenColumn.prefixPredecessors [3,9,1,15,13] = [[1,9,10,17,6],[1,14,10,7,6]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierFiftyPredecessors.checked_rows
      (show ([3,9,1,15,13], [[1,9,10,17,6],[1,14,10,7,6]]) ∈
        _root_.Direct196Nongrowth.FourEarlierFiftyPredecessors.fiftyRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_16 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,9,1,15,14] 1 = true := by
  have hExact : SevenColumn.prefixPredecessors [3,9,1,15,14] = [[1,9,10,17,6],[1,14,10,7,7]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierFiftyPredecessors.checked_rows
      (show ([3,9,1,15,14], [[1,9,10,17,6],[1,14,10,7,7]]) ∈
        _root_.Direct196Nongrowth.FourEarlierFiftyPredecessors.fiftyRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_17 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,9,1,17,18] 1 = true := by
  have hExact : SevenColumn.prefixPredecessors [3,9,1,17,18] = [[1,9,10,18,8],[1,14,10,8,9]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierFiftyPredecessors.checked_rows
      (show ([3,9,1,17,18], [[1,9,10,18,8],[1,14,10,8,9]]) ∈
        _root_.Direct196Nongrowth.FourEarlierFiftyPredecessors.fiftyRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_18 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,9,4,0,9] 1 = true := by
  have hExact : SevenColumn.prefixPredecessors [3,9,4,0,9] = [[1,14,11,9,14]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierFiftyPredecessors.checked_rows
      (show ([3,9,4,0,9], [[1,14,11,9,14]]) ∈
        _root_.Direct196Nongrowth.FourEarlierFiftyPredecessors.fiftyRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_19 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,9,4,0,12] 1 = true := by
  have hExact : SevenColumn.prefixPredecessors [3,9,4,0,12] = [[1,14,11,9,15]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierFiftyPredecessors.checked_rows
      (show ([3,9,4,0,12], [[1,14,11,9,15]]) ∈
        _root_.Direct196Nongrowth.FourEarlierFiftyPredecessors.fiftyRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_20 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,9,4,0,14] 1 = true := by
  have hExact : SevenColumn.prefixPredecessors [3,9,4,0,14] = [[1,14,11,9,16]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierFiftyPredecessors.checked_rows
      (show ([3,9,4,0,14], [[1,14,11,9,16]]) ∈
        _root_.Direct196Nongrowth.FourEarlierFiftyPredecessors.fiftyRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_21 :
    checkRow rankTree SevenColumn.prefixPredecessors [6,13,13,10,18] 2 = true := by
  have hExact : SevenColumn.prefixPredecessors [6,13,13,10,18] = [[3,6,16,14,18]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierFourteenPredecessors.checked_rows
      (show ([6,13,13,10,18], [[3,6,16,14,18]]) ∈
        _root_.Direct196Nongrowth.FourEarlierFourteenPredecessors.fourteenRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_22 :
    checkRow rankTree SevenColumn.prefixPredecessors [6,13,18,0,9] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [6,13,18,0,9] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierFourteenPredecessors.checked_rows
      (show ([6,13,18,0,9], []) ∈
        _root_.Direct196Nongrowth.FourEarlierFourteenPredecessors.fourteenRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_23 :
    checkRow rankTree SevenColumn.prefixPredecessors [6,13,18,0,14] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [6,13,18,0,14] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierFourteenPredecessors.checked_rows
      (show ([6,13,18,0,14], []) ∈
        _root_.Direct196Nongrowth.FourEarlierFourteenPredecessors.fourteenRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_24 :
    checkRow rankTree SevenColumn.prefixPredecessors [6,13,18,5,9] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [6,13,18,5,9] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierFourteenPredecessors.checked_rows
      (show ([6,13,18,5,9], []) ∈
        _root_.Direct196Nongrowth.FourEarlierFourteenPredecessors.fourteenRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_25 :
    checkRow rankTree SevenColumn.prefixPredecessors [6,18,3,11,4] 2 = true := by
  have hExact : SevenColumn.prefixPredecessors [6,18,3,11,4] = [[3,9,1,15,11]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierFourteenPredecessors.checked_rows
      (show ([6,18,3,11,4], [[3,9,1,15,11]]) ∈
        _root_.Direct196Nongrowth.FourEarlierFourteenPredecessors.fourteenRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_26 :
    checkRow rankTree SevenColumn.prefixPredecessors [6,18,3,11,8] 2 = true := by
  have hExact : SevenColumn.prefixPredecessors [6,18,3,11,8] = [[3,9,1,15,13]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierFourteenPredecessors.checked_rows
      (show ([6,18,3,11,8], [[3,9,1,15,13]]) ∈
        _root_.Direct196Nongrowth.FourEarlierFourteenPredecessors.fourteenRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_27 :
    checkRow rankTree SevenColumn.prefixPredecessors [6,18,3,11,9] 2 = true := by
  have hExact : SevenColumn.prefixPredecessors [6,18,3,11,9] = [[3,9,1,15,14]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierFourteenPredecessors.checked_rows
      (show ([6,18,3,11,9], [[3,9,1,15,14]]) ∈
        _root_.Direct196Nongrowth.FourEarlierFourteenPredecessors.fourteenRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_28 :
    checkRow rankTree SevenColumn.prefixPredecessors [6,18,3,15,18] 2 = true := by
  have hExact : SevenColumn.prefixPredecessors [6,18,3,15,18] = [[3,9,1,17,18]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierFourteenPredecessors.checked_rows
      (show ([6,18,3,15,18], [[3,9,1,17,18]]) ∈
        _root_.Direct196Nongrowth.FourEarlierFourteenPredecessors.fourteenRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_29 :
    checkRow rankTree SevenColumn.prefixPredecessors [6,18,8,1,4] 2 = true := by
  have hExact : SevenColumn.prefixPredecessors [6,18,8,1,4] = [[3,9,4,0,12]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierFourteenPredecessors.checked_rows
      (show ([6,18,8,1,4], [[3,9,4,0,12]]) ∈
        _root_.Direct196Nongrowth.FourEarlierFourteenPredecessors.fourteenRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_30 :
    checkRow rankTree SevenColumn.prefixPredecessors [6,18,8,1,9] 2 = true := by
  have hExact : SevenColumn.prefixPredecessors [6,18,8,1,9] = [[3,9,4,0,9],[3,9,4,0,14]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierFourteenPredecessors.checked_rows
      (show ([6,18,8,1,9], [[3,9,4,0,9],[3,9,4,0,14]]) ∈
        _root_.Direct196Nongrowth.FourEarlierFourteenPredecessors.fourteenRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_31 :
    checkRow rankTree SevenColumn.prefixPredecessors [13,7,8,2,18] 3 = true := by
  have hExact : SevenColumn.prefixPredecessors [13,7,8,2,18] = [[6,13,13,10,18]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierFifteenPredecessors.checked_rows
      (show ([13,7,8,2,18], [[6,13,13,10,18]]) ∈
        _root_.Direct196Nongrowth.FourEarlierFifteenPredecessors.fifteenRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_32 :
    checkRow rankTree SevenColumn.prefixPredecessors [13,7,17,2,9] 1 = true := by
  have hExact : SevenColumn.prefixPredecessors [13,7,17,2,9] = [[6,13,18,0,9],[6,13,18,0,14]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierFifteenPredecessors.checked_rows
      (show ([13,7,17,2,9], [[6,13,18,0,9],[6,13,18,0,14]]) ∈
        _root_.Direct196Nongrowth.FourEarlierFifteenPredecessors.fifteenRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_33 :
    checkRow rankTree SevenColumn.prefixPredecessors [13,7,17,2,18] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [13,7,17,2,18] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierFifteenPredecessors.checked_rows
      (show ([13,7,17,2,18], []) ∈
        _root_.Direct196Nongrowth.FourEarlierFifteenPredecessors.fifteenRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_34 :
    checkRow rankTree SevenColumn.prefixPredecessors [13,7,17,11,18] 1 = true := by
  have hExact : SevenColumn.prefixPredecessors [13,7,17,11,18] = [[6,13,18,5,9]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierFifteenPredecessors.checked_rows
      (show ([13,7,17,11,18], [[6,13,18,5,9]]) ∈
        _root_.Direct196Nongrowth.FourEarlierFifteenPredecessors.fifteenRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_35 :
    checkRow rankTree SevenColumn.prefixPredecessors [13,16,8,2,9] 3 = true := by
  have hExact : SevenColumn.prefixPredecessors [13,16,8,2,9] = [[6,18,3,11,4],[6,18,3,11,9]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierFifteenPredecessors.checked_rows
      (show ([13,16,8,2,9], [[6,18,3,11,4],[6,18,3,11,9]]) ∈
        _root_.Direct196Nongrowth.FourEarlierFifteenPredecessors.fifteenRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_36 :
    checkRow rankTree SevenColumn.prefixPredecessors [13,16,8,2,18] 3 = true := by
  have hExact : SevenColumn.prefixPredecessors [13,16,8,2,18] = [[6,18,3,11,8]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierFifteenPredecessors.checked_rows
      (show ([13,16,8,2,18], [[6,18,3,11,8]]) ∈
        _root_.Direct196Nongrowth.FourEarlierFifteenPredecessors.fifteenRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_37 :
    checkRow rankTree SevenColumn.prefixPredecessors [13,16,8,11,18] 3 = true := by
  have hExact : SevenColumn.prefixPredecessors [13,16,8,11,18] = [[6,18,3,15,18]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierFifteenPredecessors.checked_rows
      (show ([13,16,8,11,18], [[6,18,3,15,18]]) ∈
        _root_.Direct196Nongrowth.FourEarlierFifteenPredecessors.fifteenRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_38 :
    checkRow rankTree SevenColumn.prefixPredecessors [13,16,17,2,9] 3 = true := by
  have hExact : SevenColumn.prefixPredecessors [13,16,17,2,9] = [[6,18,8,1,4]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierFifteenPredecessors.checked_rows
      (show ([13,16,17,2,9], [[6,18,8,1,4]]) ∈
        _root_.Direct196Nongrowth.FourEarlierFifteenPredecessors.fifteenRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_39 :
    checkRow rankTree SevenColumn.prefixPredecessors [13,16,17,2,18] 3 = true := by
  have hExact : SevenColumn.prefixPredecessors [13,16,17,2,18] = [[6,18,8,1,9]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierFifteenPredecessors.checked_rows
      (show ([13,16,17,2,18], [[6,18,8,1,9]]) ∈
        _root_.Direct196Nongrowth.FourEarlierFifteenPredecessors.fifteenRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_40 :
    checkRow rankTree SevenColumn.prefixPredecessors [13,16,17,11,18] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [13,16,17,11,18] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierFifteenPredecessors.checked_rows
      (show ([13,16,17,11,18], []) ∈
        _root_.Direct196Nongrowth.FourEarlierFifteenPredecessors.fifteenRows by decide)
  simp only [checkRow, hExact] <;> decide

theorem checked_rows : CheckedRows rankTree SevenColumn.prefixPredecessors := by
  change ((((((True ∧ checkRow rankTree SevenColumn.prefixPredecessors [1,2,18,16,17] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [1,9,10,17,5] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [1,9,10,17,6] 0 = true ∧ ((True ∧ checkRow rankTree SevenColumn.prefixPredecessors [1,9,10,18,8] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [1,13,7,17,8] 0 = true ∧ True)) ∧ checkRow rankTree SevenColumn.prefixPredecessors [1,14,10,7,5] 0 = true ∧ (((True ∧ checkRow rankTree SevenColumn.prefixPredecessors [1,14,10,7,6] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [1,14,10,7,7] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [1,14,10,8,9] 0 = true ∧ (True ∧ checkRow rankTree SevenColumn.prefixPredecessors [1,14,11,9,14] 0 = true ∧ True))) ∧ checkRow rankTree SevenColumn.prefixPredecessors [1,14,11,9,15] 0 = true ∧ ((((True ∧ checkRow rankTree SevenColumn.prefixPredecessors [1,14,11,9,16] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [2,5,17,14,15] 1 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [3,6,16,14,18] 1 = true ∧ (True ∧ checkRow rankTree SevenColumn.prefixPredecessors [3,9,1,15,11] 1 = true ∧ True)) ∧ checkRow rankTree SevenColumn.prefixPredecessors [3,9,1,15,13] 1 = true ∧ (((True ∧ checkRow rankTree SevenColumn.prefixPredecessors [3,9,1,15,14] 1 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [3,9,1,17,18] 1 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [3,9,4,0,9] 1 = true ∧ (True ∧ checkRow rankTree SevenColumn.prefixPredecessors [3,9,4,0,12] 1 = true ∧ True)))) ∧ checkRow rankTree SevenColumn.prefixPredecessors [3,9,4,0,14] 1 = true ∧ (((((True ∧ checkRow rankTree SevenColumn.prefixPredecessors [6,13,13,10,18] 2 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [6,13,18,0,9] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [6,13,18,0,14] 0 = true ∧ ((True ∧ checkRow rankTree SevenColumn.prefixPredecessors [6,13,18,5,9] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [6,18,3,11,4] 2 = true ∧ True)) ∧ checkRow rankTree SevenColumn.prefixPredecessors [6,18,3,11,8] 2 = true ∧ (((True ∧ checkRow rankTree SevenColumn.prefixPredecessors [6,18,3,11,9] 2 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [6,18,3,15,18] 2 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [6,18,8,1,4] 2 = true ∧ (True ∧ checkRow rankTree SevenColumn.prefixPredecessors [6,18,8,1,9] 2 = true ∧ True))) ∧ checkRow rankTree SevenColumn.prefixPredecessors [13,7,8,2,18] 3 = true ∧ ((((True ∧ checkRow rankTree SevenColumn.prefixPredecessors [13,7,17,2,9] 1 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [13,7,17,2,18] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [13,7,17,11,18] 1 = true ∧ (True ∧ checkRow rankTree SevenColumn.prefixPredecessors [13,16,8,2,9] 3 = true ∧ True)) ∧ checkRow rankTree SevenColumn.prefixPredecessors [13,16,8,2,18] 3 = true ∧ (((True ∧ checkRow rankTree SevenColumn.prefixPredecessors [13,16,8,11,18] 3 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [13,16,17,2,9] 3 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [13,16,17,2,18] 3 = true ∧ (True ∧ checkRow rankTree SevenColumn.prefixPredecessors [13,16,17,11,18] 0 = true ∧ True)))))
  exact ⟨⟨⟨⟨⟨⟨True.intro, row_0, True.intro⟩, row_1, True.intro⟩, row_2, ⟨⟨True.intro, row_3, True.intro⟩, row_4, True.intro⟩⟩, row_5, ⟨⟨⟨True.intro, row_6, True.intro⟩, row_7, True.intro⟩, row_8, ⟨True.intro, row_9, True.intro⟩⟩⟩, row_10, ⟨⟨⟨⟨True.intro, row_11, True.intro⟩, row_12, True.intro⟩, row_13, ⟨True.intro, row_14, True.intro⟩⟩, row_15, ⟨⟨⟨True.intro, row_16, True.intro⟩, row_17, True.intro⟩, row_18, ⟨True.intro, row_19, True.intro⟩⟩⟩⟩, row_20, ⟨⟨⟨⟨⟨True.intro, row_21, True.intro⟩, row_22, True.intro⟩, row_23, ⟨⟨True.intro, row_24, True.intro⟩, row_25, True.intro⟩⟩, row_26, ⟨⟨⟨True.intro, row_27, True.intro⟩, row_28, True.intro⟩, row_29, ⟨True.intro, row_30, True.intro⟩⟩⟩, row_31, ⟨⟨⟨⟨True.intro, row_32, True.intro⟩, row_33, True.intro⟩, row_34, ⟨True.intro, row_35, True.intro⟩⟩, row_36, ⟨⟨⟨True.intro, row_37, True.intro⟩, row_38, True.intro⟩, row_39, ⟨True.intro, row_40, True.intro⟩⟩⟩⟩⟩

theorem checked_widths : rankTree.All (fun w _r =>
    w.length = 5 ∧ EarlierFiveAncestryCuts.shortWidthConflict w = true) := by
  decide

theorem checked_initials : excludedI.all (checkInitial rankTree 3) = true := by
  decide

theorem numeric_after_four_no_excluded_I
    (n t : Nat) (hn : 0 < n) (ht : 4 ≤ t)
    (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) (hL : 5 ≤ L) :
    ¬ (wordPrefix (columnSum d L) 5 ∈ excludedI) := by
  intro hroot
  have hc := (List.all_eq_true.mp checked_initials)
    (wordPrefix (columnSum d L) 5) hroot
  obtain ⟨r, hr, hr3⟩ := checkInitial_sound hc
  have htime := EarlierFiveAncestryCuts.numeric_time_le_rank
    rankTree checked_rows checked_widths n hn t d L r hd hL hr
  omega

#print axioms checked_rows
#print axioms checked_widths
#print axioms checked_initials
#print axioms numeric_after_four_no_excluded_I
end P196.Direct196Nongrowth.FourEarlierIExclusionCertificate
