import P196.Direct196Nongrowth.OElevenSavedRankCuts

/-!
Four saved certificate nodes supplement the existing O35 tree. The complete
rows and ranks are copied from projection 167f34c89f0d8a7e912c1783ad58468fade0d40d.
No inverse enumeration or rank propagation was executed in constructing this
module. The four private fast-row obligations await native verification.
The P ending in four uses the existing O35 tree; it is not re-enumerated.
-/
namespace P196.Direct196Nongrowth.OThreeNongrowingPCuts
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def rankTree : RankTree :=
  RankTree.node 3128073 [5,0,1,0,8] 2
    (RankTree.node 2805335 [2,10,0,0,4] 1
      (RankTree.node 2640717 [1,5,0,0,2] 0 RankTree.empty RankTree.empty)
      RankTree.empty)
    (RankTree.node 3128074 [5,0,1,0,9] 2 RankTree.empty RankTree.empty)

private theorem fast_row_000 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,5,0,0,2] 0 = true := by
  decide +kernel

private theorem fast_row_001 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [2,10,0,0,4] 1 = true := by
  decide +kernel

private theorem fast_row_002 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,0,1,0,8] 2 = true := by
  decide +kernel

private theorem fast_row_003 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [5,0,1,0,9] 2 = true := by
  decide +kernel

private theorem checked_fast_rows :
    CheckedRows rankTree SevenColumn.fastPrefixPredecessors := by
  exact ⟨⟨⟨True.intro, fast_row_000, True.intro⟩, fast_row_001, True.intro⟩,
    fast_row_002, ⟨True.intro, fast_row_003, True.intro⟩⟩

theorem checked_rows :
    CheckedRows rankTree SevenColumn.prefixPredecessors := by
  exact checkedRows_of_complete_enumeration
    (tree := rankTree)
    (pred := SevenColumn.prefixPredecessors)
    (fast := SevenColumn.fastPrefixPredecessors)
    checked_fast_rows
    (fun p q h =>
      (SevenColumn.fastPrefixPredecessors_mem_iff (p := p) (s := q)).mpr h)

theorem checked_widths :
    rankTree.All (fun w _r => w.length = 5 ∧
      P196.Direct196Nongrowth.EarlierFiveAncestryCuts.shortWidthConflict w = true) := by
  decide

theorem lookup_p_roots :
    lookup P196.Direct196Nongrowth.OElevenSavedRankCuts.rankTree [5,0,1,0,4] = some 2 ∧
    lookup rankTree [5,0,1,0,8] = some 2 ∧
    lookup rankTree [5,0,1,0,9] = some 2 := by
  decide

private theorem age_three_conflict (t : Nat) (ht : 3 ≤ t) (hRank : t ≤ 2) :
    False := by
  omega

/-- The three nongrowing candidates cannot be actual positive-seed rows at
age at least three. This is conditional on the imported and new certificate
proofs; it does not assert that any candidate is realized. -/
theorem numeric_after_three_no_p_five_zero_one
    (n t : Nat) (hn : 0 < n) (ht : 3 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hL : 5 ≤ L) :
    ¬ (wordPrefix (columnSum d L) 5 = [5,0,1,0,4] ∨
       wordPrefix (columnSum d L) 5 = [5,0,1,0,8] ∨
       wordPrefix (columnSum d L) 5 = [5,0,1,0,9]) := by
  intro hBad
  rcases hBad with hFour | hEight | hNine
  · have hLookup := lookup_p_roots.1
    rw [← hFour] at hLookup
    have hTime :=
      P196.Direct196Nongrowth.EarlierFiveAncestryCuts.numeric_time_le_rank
        P196.Direct196Nongrowth.OElevenSavedRankCuts.rankTree
        P196.Direct196Nongrowth.OElevenSavedRankCuts.checked_rows
        P196.Direct196Nongrowth.OElevenSavedRankCuts.checked_widths
        n hn t d L 2 hd hL hLookup
    exact age_three_conflict t ht hTime
  · have hLookup := lookup_p_roots.2.1
    rw [← hEight] at hLookup
    have hTime :=
      P196.Direct196Nongrowth.EarlierFiveAncestryCuts.numeric_time_le_rank
        rankTree checked_rows checked_widths n hn t d L 2 hd hL hLookup
    exact age_three_conflict t ht hTime
  · have hLookup := lookup_p_roots.2.2
    rw [← hNine] at hLookup
    have hTime :=
      P196.Direct196Nongrowth.EarlierFiveAncestryCuts.numeric_time_le_rank
        rankTree checked_rows checked_widths n hn t d L 2 hd hL hLookup
    exact age_three_conflict t ht hTime

end P196.Direct196Nongrowth.OThreeNongrowingPCuts
