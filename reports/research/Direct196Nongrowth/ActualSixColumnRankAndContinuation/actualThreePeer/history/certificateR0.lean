import P196.Direct196Nongrowth.EarlierFiveAncestryCuts
import P196.Direct196Nongrowth.FourEarlierFifteenPredecessors
import P196.Direct196Nongrowth.FourEarlierFourteenPredecessors
import P196.Direct196Nongrowth.FourEarlierFiftyPredecessors
import P196.Direct196Nongrowth.FourEarlierSixtySevenPredecessors
import P196.Direct196Nongrowth.FourEarlierSixtyOnePredecessors
import P196.Direct196Nongrowth.FourEarlierSecondIFocusedPredecessors

/-! SOURCE_ONLY_UNCOMPILED. Twenty saved complete rows give rank five
for the second retained I prefix. Existing inverse rows and the generic
actual-age rank theorem are reused directly. -/
namespace P196.Direct196Nongrowth.FourEarlierSecondIFiniteCertificate
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem exact_table_row (rows : List (Word × List Word)) (p : Word)
    (qs : List Word)
    (checked : rows.all (fun row => decide (SevenColumn.prefixPredecessors row.1 = row.2)) = true)
    (hm : (p, qs) ∈ rows) : SevenColumn.prefixPredecessors p = qs := by
  exact of_decide_eq_true ((List.all_eq_true.mp checked) (p, qs) hm)

def excludedI : List Word := [[13,7,8,11,18]]

def rankTree : RankTree :=
  (RankTree.node 3352178 [6,13,13,15,8] 4
    (RankTree.node 2914318 [3,6,16,17,3] 1
    (RankTree.node 2732993 [1,18,8,11,14] 0
    (RankTree.node 2732588 [1,18,7,9,8] 0
    (RankTree.node 2698467 [1,13,7,18,11] 0
    RankTree.empty
    RankTree.empty)
    RankTree.empty)
    (RankTree.node 2732997 [1,18,8,11,18] 0
    (RankTree.node 2732995 [1,18,8,11,16] 0
    RankTree.empty
    RankTree.empty)
    RankTree.empty))
    (RankTree.node 2983375 [3,16,18,3,14] 1
    (RankTree.node 2983370 [3,16,18,3,9] 1
    (RankTree.node 2982579 [3,16,15,18,16] 1
    RankTree.empty
    RankTree.empty)
    RankTree.empty)
    (RankTree.node 2983378 [3,16,18,3,17] 1
    RankTree.empty
    RankTree.empty)))
    (RankTree.node 4221400 [13,7,8,11,18] 5
    (RankTree.node 3483816 [7,13,17,8,14] 2
    (RankTree.node 3483811 [7,13,17,8,9] 2
    (RankTree.node 3482201 [7,13,12,18,14] 2
    RankTree.empty
    RankTree.empty)
    RankTree.empty)
    (RankTree.node 3514510 [7,18,7,9,4] 0
    RankTree.empty
    RankTree.empty))
    (RankTree.node 4543175 [15,16,6,18,9] 0
    (RankTree.node 4484693 [15,7,15,18,9] 3
    (RankTree.node 4481444 [15,7,6,18,9] 3
    RankTree.empty
    RankTree.empty)
    RankTree.empty)
    (RankTree.node 4546424 [15,16,15,18,9] 1
    RankTree.empty
    RankTree.empty))))

private theorem row_0 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,13,7,18,11] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [1,13,7,18,11] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierSixtySevenPredecessors.checked_rows
      (show ([1,13,7,18,11], []) ∈
        _root_.Direct196Nongrowth.FourEarlierSixtySevenPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_1 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,18,7,9,8] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [1,18,7,9,8] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierSecondIFocusedPredecessors.checked_rows
      (show ([1,18,7,9,8], []) ∈
        _root_.Direct196Nongrowth.FourEarlierSecondIFocusedPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_2 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,18,8,11,14] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [1,18,8,11,14] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierSecondIFocusedPredecessors.checked_rows
      (show ([1,18,8,11,14], []) ∈
        _root_.Direct196Nongrowth.FourEarlierSecondIFocusedPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_3 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,18,8,11,16] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [1,18,8,11,16] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierSecondIFocusedPredecessors.checked_rows
      (show ([1,18,8,11,16], []) ∈
        _root_.Direct196Nongrowth.FourEarlierSecondIFocusedPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_4 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,18,8,11,18] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [1,18,8,11,18] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierSecondIFocusedPredecessors.checked_rows
      (show ([1,18,8,11,18], []) ∈
        _root_.Direct196Nongrowth.FourEarlierSecondIFocusedPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_5 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,6,16,17,3] 1 = true := by
  have hExact : SevenColumn.prefixPredecessors [3,6,16,17,3] = [[1,13,7,18,11]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierFiftyPredecessors.checked_rows
      (show ([3,6,16,17,3], [[1,13,7,18,11]]) ∈
        _root_.Direct196Nongrowth.FourEarlierFiftyPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_6 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,16,15,18,16] 1 = true := by
  have hExact : SevenColumn.prefixPredecessors [3,16,15,18,16] = [[1,18,7,9,8]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierSixtyOnePredecessors.checked_rows
      (show ([3,16,15,18,16], [[1,18,7,9,8]]) ∈
        _root_.Direct196Nongrowth.FourEarlierSixtyOnePredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_7 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,16,18,3,9] 1 = true := by
  have hExact : SevenColumn.prefixPredecessors [3,16,18,3,9] = [[1,18,8,11,14]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierSixtyOnePredecessors.checked_rows
      (show ([3,16,18,3,9], [[1,18,8,11,14]]) ∈
        _root_.Direct196Nongrowth.FourEarlierSixtyOnePredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_8 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,16,18,3,14] 1 = true := by
  have hExact : SevenColumn.prefixPredecessors [3,16,18,3,14] = [[1,18,8,11,16]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierSixtyOnePredecessors.checked_rows
      (show ([3,16,18,3,14], [[1,18,8,11,16]]) ∈
        _root_.Direct196Nongrowth.FourEarlierSixtyOnePredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_9 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,16,18,3,17] 1 = true := by
  have hExact : SevenColumn.prefixPredecessors [3,16,18,3,17] = [[1,18,8,11,18]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierSixtyOnePredecessors.checked_rows
      (show ([3,16,18,3,17], [[1,18,8,11,18]]) ∈
        _root_.Direct196Nongrowth.FourEarlierSixtyOnePredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_10 :
    checkRow rankTree SevenColumn.prefixPredecessors [6,13,13,15,8] 4 = true := by
  have hExact : SevenColumn.prefixPredecessors [6,13,13,15,8] = [[3,6,16,17,3],[15,7,6,18,9],[15,7,15,18,9],[15,16,6,18,9],[15,16,15,18,9]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierFourteenPredecessors.checked_rows
      (show ([6,13,13,15,8], [[3,6,16,17,3],[15,7,6,18,9],[15,7,15,18,9],[15,16,6,18,9],[15,16,15,18,9]]) ∈
        _root_.Direct196Nongrowth.FourEarlierFourteenPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_11 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,13,12,18,14] 2 = true := by
  have hExact : SevenColumn.prefixPredecessors [7,13,12,18,14] = [[3,16,15,18,16]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierSixtySevenPredecessors.checked_rows
      (show ([7,13,12,18,14], [[3,16,15,18,16]]) ∈
        _root_.Direct196Nongrowth.FourEarlierSixtySevenPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_12 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,13,17,8,9] 2 = true := by
  have hExact : SevenColumn.prefixPredecessors [7,13,17,8,9] = [[3,16,18,3,9],[3,16,18,3,14]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierSixtySevenPredecessors.checked_rows
      (show ([7,13,17,8,9], [[3,16,18,3,9],[3,16,18,3,14]]) ∈
        _root_.Direct196Nongrowth.FourEarlierSixtySevenPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_13 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,13,17,8,14] 2 = true := by
  have hExact : SevenColumn.prefixPredecessors [7,13,17,8,14] = [[3,16,18,3,17]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierSixtySevenPredecessors.checked_rows
      (show ([7,13,17,8,14], [[3,16,18,3,17]]) ∈
        _root_.Direct196Nongrowth.FourEarlierSixtySevenPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_14 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,18,7,9,4] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [7,18,7,9,4] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierSixtySevenPredecessors.checked_rows
      (show ([7,18,7,9,4], []) ∈
        _root_.Direct196Nongrowth.FourEarlierSixtySevenPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_15 :
    checkRow rankTree SevenColumn.prefixPredecessors [13,7,8,11,18] 5 = true := by
  have hExact : SevenColumn.prefixPredecessors [13,7,8,11,18] = [[6,13,13,15,8]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierFifteenPredecessors.checked_rows
      (show ([13,7,8,11,18], [[6,13,13,15,8]]) ∈
        _root_.Direct196Nongrowth.FourEarlierFifteenPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_16 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,7,6,18,9] 3 = true := by
  have hExact : SevenColumn.prefixPredecessors [15,7,6,18,9] = [[7,13,12,18,14]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierFiftyPredecessors.checked_rows
      (show ([15,7,6,18,9], [[7,13,12,18,14]]) ∈
        _root_.Direct196Nongrowth.FourEarlierFiftyPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_17 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,7,15,18,9] 3 = true := by
  have hExact : SevenColumn.prefixPredecessors [15,7,15,18,9] = [[7,13,17,8,9],[7,13,17,8,14]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierFiftyPredecessors.checked_rows
      (show ([15,7,15,18,9], [[7,13,17,8,9],[7,13,17,8,14]]) ∈
        _root_.Direct196Nongrowth.FourEarlierFiftyPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_18 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,16,6,18,9] 0 = true := by
  have hExact : SevenColumn.prefixPredecessors [15,16,6,18,9] = [] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierFiftyPredecessors.checked_rows
      (show ([15,16,6,18,9], []) ∈
        _root_.Direct196Nongrowth.FourEarlierFiftyPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

private theorem row_19 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,16,15,18,9] 1 = true := by
  have hExact : SevenColumn.prefixPredecessors [15,16,15,18,9] = [[7,18,7,9,4]] :=
    exact_table_row _ _ _ _root_.Direct196Nongrowth.FourEarlierFiftyPredecessors.checked_rows
      (show ([15,16,15,18,9], [[7,18,7,9,4]]) ∈
        _root_.Direct196Nongrowth.FourEarlierFiftyPredecessors.frontierRows by decide)
  simp only [checkRow, hExact] <;> decide

theorem checked_rows : CheckedRows rankTree SevenColumn.prefixPredecessors := by
  change (((((True ∧ checkRow rankTree SevenColumn.prefixPredecessors [1,13,7,18,11] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [1,18,7,9,8] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [1,18,8,11,14] 0 = true ∧ ((True ∧ checkRow rankTree SevenColumn.prefixPredecessors [1,18,8,11,16] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [1,18,8,11,18] 0 = true ∧ True)) ∧ checkRow rankTree SevenColumn.prefixPredecessors [3,6,16,17,3] 1 = true ∧ (((True ∧ checkRow rankTree SevenColumn.prefixPredecessors [3,16,15,18,16] 1 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [3,16,18,3,9] 1 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [3,16,18,3,14] 1 = true ∧ (True ∧ checkRow rankTree SevenColumn.prefixPredecessors [3,16,18,3,17] 1 = true ∧ True))) ∧ checkRow rankTree SevenColumn.prefixPredecessors [6,13,13,15,8] 4 = true ∧ ((((True ∧ checkRow rankTree SevenColumn.prefixPredecessors [7,13,12,18,14] 2 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [7,13,17,8,9] 2 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [7,13,17,8,14] 2 = true ∧ (True ∧ checkRow rankTree SevenColumn.prefixPredecessors [7,18,7,9,4] 0 = true ∧ True)) ∧ checkRow rankTree SevenColumn.prefixPredecessors [13,7,8,11,18] 5 = true ∧ (((True ∧ checkRow rankTree SevenColumn.prefixPredecessors [15,7,6,18,9] 3 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [15,7,15,18,9] 3 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [15,16,6,18,9] 0 = true ∧ (True ∧ checkRow rankTree SevenColumn.prefixPredecessors [15,16,15,18,9] 1 = true ∧ True))))
  exact ⟨⟨⟨⟨⟨True.intro, row_0, True.intro⟩, row_1, True.intro⟩, row_2, ⟨⟨True.intro, row_3, True.intro⟩, row_4, True.intro⟩⟩, row_5, ⟨⟨⟨True.intro, row_6, True.intro⟩, row_7, True.intro⟩, row_8, ⟨True.intro, row_9, True.intro⟩⟩⟩, row_10, ⟨⟨⟨⟨True.intro, row_11, True.intro⟩, row_12, True.intro⟩, row_13, ⟨True.intro, row_14, True.intro⟩⟩, row_15, ⟨⟨⟨True.intro, row_16, True.intro⟩, row_17, True.intro⟩, row_18, ⟨True.intro, row_19, True.intro⟩⟩⟩⟩

theorem checked_widths : rankTree.All (fun w _r =>
    w.length = 5 ∧ EarlierFiveAncestryCuts.shortWidthConflict w = true) := by
  decide

theorem checked_initials : excludedI.all (checkInitial rankTree 5) = true := by
  decide

theorem numeric_after_six_ne_second_I
    (n t : Nat) (hn : 0 < n) (ht : 6 ≤ t)
    (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) (hL : 5 ≤ L) :
    wordPrefix (columnSum d L) 5 ≠ [13,7,8,11,18] := by
  intro heq
  have hroot : wordPrefix (columnSum d L) 5 ∈ excludedI := by
    simp [excludedI, heq]
  have hc := (List.all_eq_true.mp checked_initials)
    (wordPrefix (columnSum d L) 5) hroot
  obtain ⟨r, hr, hr5⟩ := checkInitial_sound hc
  have htime := EarlierFiveAncestryCuts.numeric_time_le_rank
    rankTree checked_rows checked_widths n hn t d L r hd hL hr
  omega

#print axioms checked_rows
#print axioms checked_widths
#print axioms checked_initials
#print axioms numeric_after_six_ne_second_I
end P196.Direct196Nongrowth.FourEarlierSecondIFiniteCertificate
