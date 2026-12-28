import P196.Direct196Nongrowth.EarlierFiveAncestryCuts
import P196.Direct196Nongrowth.FourEarlierFifteenPredecessors
import P196.Direct196Nongrowth.FourEarlierFourteenPredecessors
import P196.Direct196Nongrowth.FourEarlierFiftyPredecessors

/-! SOURCE_ONLY_UNCOMPILED. Six new empty inverse rows are reused from the
saved complete tables. The accepted generic numeric rank/width transport
is imported directly; no old inverse certificate is recomputed. -/
namespace P196.Direct196Nongrowth.FourEarlierEmptyRankCuts
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def emptyRoots : List Word := [[13,7,17,2,18],[13,16,17,11,18],[6,13,18,0,9],[6,13,18,0,14],[6,13,18,5,9],[15,16,6,18,9]]

private theorem exact_row (rows : List (Word × List Word)) (p : Word)
    (qs : List Word)
    (checked : rows.all (fun row => decide
      (SevenColumn.prefixPredecessors row.1 = row.2)) = true)
    (member : (p, qs) ∈ rows) : SevenColumn.prefixPredecessors p = qs := by
  exact of_decide_eq_true ((List.all_eq_true.mp checked) (p, qs) member)

private theorem empty_0 : SevenColumn.prefixPredecessors [13,7,17,2,18] = [] := by
  exact exact_row _ _ _ _root_.Direct196Nongrowth.FourEarlierFifteenPredecessors.checked_rows
    (show ([13,7,17,2,18], []) ∈ _root_.Direct196Nongrowth.FourEarlierFifteenPredecessors.fifteenRows by decide)

private theorem empty_1 : SevenColumn.prefixPredecessors [13,16,17,11,18] = [] := by
  exact exact_row _ _ _ _root_.Direct196Nongrowth.FourEarlierFifteenPredecessors.checked_rows
    (show ([13,16,17,11,18], []) ∈ _root_.Direct196Nongrowth.FourEarlierFifteenPredecessors.fifteenRows by decide)

private theorem empty_2 : SevenColumn.prefixPredecessors [6,13,18,0,9] = [] := by
  exact exact_row _ _ _ _root_.Direct196Nongrowth.FourEarlierFourteenPredecessors.checked_rows
    (show ([6,13,18,0,9], []) ∈ _root_.Direct196Nongrowth.FourEarlierFourteenPredecessors.fourteenRows by decide)

private theorem empty_3 : SevenColumn.prefixPredecessors [6,13,18,0,14] = [] := by
  exact exact_row _ _ _ _root_.Direct196Nongrowth.FourEarlierFourteenPredecessors.checked_rows
    (show ([6,13,18,0,14], []) ∈ _root_.Direct196Nongrowth.FourEarlierFourteenPredecessors.fourteenRows by decide)

private theorem empty_4 : SevenColumn.prefixPredecessors [6,13,18,5,9] = [] := by
  exact exact_row _ _ _ _root_.Direct196Nongrowth.FourEarlierFourteenPredecessors.checked_rows
    (show ([6,13,18,5,9], []) ∈ _root_.Direct196Nongrowth.FourEarlierFourteenPredecessors.fourteenRows by decide)

private theorem empty_5 : SevenColumn.prefixPredecessors [15,16,6,18,9] = [] := by
  exact exact_row _ _ _ _root_.Direct196Nongrowth.FourEarlierFiftyPredecessors.checked_rows
    (show ([15,16,6,18,9], []) ∈ _root_.Direct196Nongrowth.FourEarlierFiftyPredecessors.fiftyRows by decide)

def rankTree : RankTree :=
  (RankTree.node 4224478 [13,7,17,2,18] 0
    (RankTree.node 3353704 [6,13,18,0,14] 0
    (RankTree.node 3353699 [6,13,18,0,9] 0
    RankTree.empty
    RankTree.empty)
    (RankTree.node 3353794 [6,13,18,5,9] 0
    RankTree.empty
    RankTree.empty))
    (RankTree.node 4543175 [15,16,6,18,9] 0
    (RankTree.node 4286380 [13,16,17,11,18] 0
    RankTree.empty
    RankTree.empty)
    RankTree.empty))

theorem checked_rows : CheckedRows rankTree SevenColumn.prefixPredecessors := by
  simp [CheckedRows, rankTree, RankTree.All, checkRow,
    empty_0, empty_1, empty_2, empty_3, empty_4, empty_5]

theorem checked_widths : rankTree.All (fun w _r =>
    w.length = 5 ∧ EarlierFiveAncestryCuts.shortWidthConflict w = true) := by
  decide

theorem checked_initials :
    emptyRoots.all (fun w => decide (lookup rankTree w = some 0)) = true := by
  decide

theorem numeric_after_one_no_empty_parent
    (n t : Nat) (hn : 0 < n) (ht : 1 ≤ t)
    (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) (hL : 5 ≤ L) :
    ¬ (wordPrefix (columnSum d L) 5 ∈ emptyRoots) := by
  intro hroot
  have hr : lookup rankTree (wordPrefix (columnSum d L) 5) = some 0 :=
    of_decide_eq_true ((List.all_eq_true.mp checked_initials)
      (wordPrefix (columnSum d L) 5) hroot)
  have htime := EarlierFiveAncestryCuts.numeric_time_le_rank
    rankTree checked_rows checked_widths n hn t d L 0 hd hL hr
  omega

#print axioms checked_rows
#print axioms checked_widths
#print axioms checked_initials
#print axioms numeric_after_one_no_empty_parent
end P196.Direct196Nongrowth.FourEarlierEmptyRankCuts
