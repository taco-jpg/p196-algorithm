import P196.Direct196Nongrowth.FourEarlierEmptyRankCuts

/-! SOURCE_ONLY_UNCOMPILED. Two new rank-one roots reuse the earlier empty
certificate and the saved complete fifteen-row table, without inverse replay. -/
namespace P196.Direct196Nongrowth.FourEarlierSecondRankCuts
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def cutRoots : List Word := [[13,7,17,2,9],[13,7,17,11,18]]

private theorem old_empty (p : Word)
    (hp : p ∈ FourEarlierEmptyRankCuts.emptyRoots) :
    SevenColumn.prefixPredecessors p = [] := by
  have hr : lookup FourEarlierEmptyRankCuts.rankTree p = some 0 :=
    of_decide_eq_true ((List.all_eq_true.mp FourEarlierEmptyRankCuts.checked_initials) p hp)
  cases hpred : SevenColumn.prefixPredecessors p with
  | nil => rfl
  | cons q qs =>
      have hq : q ∈ SevenColumn.prefixPredecessors p := by simp [hpred]
      obtain ⟨s, _hs, hlt⟩ :=
        checkedRows_closed FourEarlierEmptyRankCuts.checked_rows hr hq
      omega

private theorem first_exact :
    SevenColumn.prefixPredecessors [13,7,17,2,9] =
      [[6,13,18,0,9],[6,13,18,0,14]] := by
  exact of_decide_eq_true
    ((List.all_eq_true.mp _root_.Direct196Nongrowth.FourEarlierFifteenPredecessors.checked_rows)
      ([13,7,17,2,9], [[6,13,18,0,9],[6,13,18,0,14]]) (by decide))

private theorem second_exact :
    SevenColumn.prefixPredecessors [13,7,17,11,18] =
      [[6,13,18,5,9]] := by
  exact of_decide_eq_true
    ((List.all_eq_true.mp _root_.Direct196Nongrowth.FourEarlierFifteenPredecessors.checked_rows)
      ([13,7,17,11,18], [[6,13,18,5,9]]) (by decide))

def rankTree : RankTree :=
  (RankTree.node 3353794 [6,13,18,5,9] 0
    (RankTree.node 3353704 [6,13,18,0,14] 0
    (RankTree.node 3353699 [6,13,18,0,9] 0
    RankTree.empty
    RankTree.empty)
    RankTree.empty)
    (RankTree.node 4224649 [13,7,17,11,18] 1
    (RankTree.node 4224469 [13,7,17,2,9] 1
    RankTree.empty
    RankTree.empty)
    RankTree.empty))

private theorem row_0 :
    checkRow rankTree SevenColumn.prefixPredecessors [6,13,18,0,9] 0 = true := by
  have h := old_empty [6,13,18,0,9] (by decide)
  simp only [checkRow, h, List.all_nil]

private theorem row_1 :
    checkRow rankTree SevenColumn.prefixPredecessors [6,13,18,0,14] 0 = true := by
  have h := old_empty [6,13,18,0,14] (by decide)
  simp only [checkRow, h, List.all_nil]

private theorem row_2 :
    checkRow rankTree SevenColumn.prefixPredecessors [6,13,18,5,9] 0 = true := by
  have h := old_empty [6,13,18,5,9] (by decide)
  simp only [checkRow, h, List.all_nil]

private theorem row_3 :
    checkRow rankTree SevenColumn.prefixPredecessors [13,7,17,2,9] 1 = true := by
  simp only [checkRow, first_exact] <;> decide

private theorem row_4 :
    checkRow rankTree SevenColumn.prefixPredecessors [13,7,17,11,18] 1 = true := by
  simp only [checkRow, second_exact] <;> decide

theorem checked_rows : CheckedRows rankTree SevenColumn.prefixPredecessors := by
  change (((True ∧ checkRow rankTree SevenColumn.prefixPredecessors [6,13,18,0,9] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [6,13,18,0,14] 0 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [6,13,18,5,9] 0 = true ∧ ((True ∧ checkRow rankTree SevenColumn.prefixPredecessors [13,7,17,2,9] 1 = true ∧ True) ∧ checkRow rankTree SevenColumn.prefixPredecessors [13,7,17,11,18] 1 = true ∧ True))
  exact ⟨⟨⟨True.intro, row_0, True.intro⟩, row_1, True.intro⟩, row_2, ⟨⟨True.intro, row_3, True.intro⟩, row_4, True.intro⟩⟩

theorem checked_widths : rankTree.All (fun w _r =>
    w.length = 5 ∧ EarlierFiveAncestryCuts.shortWidthConflict w = true) := by
  decide

theorem checked_initials :
    cutRoots.all (fun w => decide (lookup rankTree w = some 1)) = true := by
  decide

theorem numeric_after_two_no_rank_one_parent
    (n t : Nat) (hn : 0 < n) (ht : 2 ≤ t)
    (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) (hL : 5 ≤ L) :
    ¬ (wordPrefix (columnSum d L) 5 ∈ cutRoots) := by
  intro hroot
  have hr : lookup rankTree (wordPrefix (columnSum d L) 5) = some 1 :=
    of_decide_eq_true ((List.all_eq_true.mp checked_initials)
      (wordPrefix (columnSum d L) 5) hroot)
  have htime := EarlierFiveAncestryCuts.numeric_time_le_rank
    rankTree checked_rows checked_widths n hn t d L 1 hd hL hr
  omega

#print axioms checked_rows
#print axioms checked_widths
#print axioms checked_initials
#print axioms numeric_after_two_no_rank_one_parent
end P196.Direct196Nongrowth.FourEarlierSecondRankCuts
