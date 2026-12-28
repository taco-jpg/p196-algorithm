import P196.Direct196Nongrowth.FSixteenHighTailRankCertificate

/-!
SOURCE_ONLY_UNCOMPILED. The root [6,8,2,4,14] has saved rank8.
Projection48790d2f6d5ea485d0fb25d7d4522dfbb04b45d1 copies the complete101-node
saved closure. Seventy-eight nodes overlap the earlier F16 certificate.
This module inherits the entire134-node F16 certificate and adds only23
new rows. Old predecessor enumerations are not evaluated again: their
proofs are transported through exact lookup preservation. The new rows
use complete fast enumeration and the existing completeness theorem.
No new inverse search or rank propagation was used to construct the data.
-/
namespace P196.Direct196Nongrowth.GFourteenRankEightCertificate
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def rankTree : RankTree :=
(RankTree.node 3289561 [6,4,11,6,15] 2
(RankTree.node 2882836 [3,2,5,13,4] 1
(RankTree.node 2683531 [1,11,4,11,9] 0
(RankTree.node 2682617 [1,11,2,1,7] 0
(RankTree.node 2675758 [1,10,2,1,7] 0
(RankTree.node 2675756 [1,10,2,1,5] 0
(RankTree.node 2675736 [1,10,2,0,4] 0
(RankTree.node 2675735 [1,10,2,0,3] 0
RankTree.empty
RankTree.empty)
RankTree.empty)
(RankTree.node 2675757 [1,10,2,1,6] 0
RankTree.empty
RankTree.empty))
(RankTree.node 2682615 [1,11,2,1,5] 0
(RankTree.node 2682595 [1,11,2,0,4] 0
(RankTree.node 2682594 [1,11,2,0,3] 0
RankTree.empty
RankTree.empty)
RankTree.empty)
(RankTree.node 2682616 [1,11,2,1,6] 0
RankTree.empty
RankTree.empty)))
(RankTree.node 2683503 [1,11,4,10,0] 0
(RankTree.node 2682717 [1,11,2,6,12] 0
(RankTree.node 2682697 [1,11,2,5,11] 0
(RankTree.node 2682696 [1,11,2,5,10] 0
RankTree.empty
RankTree.empty)
RankTree.empty)
(RankTree.node 2682718 [1,11,2,6,13] 0
RankTree.empty
RankTree.empty))
(RankTree.node 2683525 [1,11,4,11,3] 0
(RankTree.node 2683524 [1,11,4,11,2] 0
(RankTree.node 2683504 [1,11,4,10,1] 0
RankTree.empty
RankTree.empty)
RankTree.empty)
(RankTree.node 2683526 [1,11,4,11,4] 0
RankTree.empty
RankTree.empty))))
(RankTree.node 2868918 [3,0,5,2,13] 1
(RankTree.node 2735889 [1,18,16,12,3] 0
(RankTree.node 2688750 [1,12,0,1,3] 0
(RankTree.node 2683934 [1,11,5,13,13] 0
(RankTree.node 2683933 [1,11,5,13,12] 0
RankTree.empty
RankTree.empty)
RankTree.empty)
(RankTree.node 2688751 [1,12,0,1,4] 0
RankTree.empty
RankTree.empty))
(RankTree.node 2868876 [3,0,5,0,9] 1
(RankTree.node 2868875 [3,0,5,0,8] 1
(RankTree.node 2868873 [3,0,5,0,6] 1
RankTree.empty
RankTree.empty)
RankTree.empty)
(RankTree.node 2868916 [3,0,5,2,11] 1
RankTree.empty
RankTree.empty)))
(RankTree.node 2882634 [3,2,5,2,11] 1
(RankTree.node 2882593 [3,2,5,0,8] 1
(RankTree.node 2882591 [3,2,5,0,6] 1
(RankTree.node 2868919 [3,0,5,2,14] 1
RankTree.empty
RankTree.empty)
RankTree.empty)
(RankTree.node 2882594 [3,2,5,0,9] 1
RankTree.empty
RankTree.empty))
(RankTree.node 2882794 [3,2,5,11,0] 1
(RankTree.node 2882637 [3,2,5,2,14] 1
(RankTree.node 2882636 [3,2,5,2,13] 1
RankTree.empty
RankTree.empty)
RankTree.empty)
(RankTree.node 2882796 [3,2,5,11,2] 1
RankTree.empty
RankTree.empty)))))
(RankTree.node 3261733 [6,0,10,5,3] 2
(RankTree.node 2885253 [3,2,12,7,8] 4
(RankTree.node 2884394 [3,2,10,0,4] 1
(RankTree.node 2884391 [3,2,10,0,1] 1
(RankTree.node 2882839 [3,2,5,13,7] 1
(RankTree.node 2882837 [3,2,5,13,5] 1
RankTree.empty
RankTree.empty)
RankTree.empty)
(RankTree.node 2884393 [3,2,10,0,3] 1
RankTree.empty
RankTree.empty))
(RankTree.node 2884437 [3,2,10,2,9] 4
(RankTree.node 2884436 [3,2,10,2,8] 4
(RankTree.node 2884434 [3,2,10,2,6] 4
RankTree.empty
RankTree.empty)
RankTree.empty)
(RankTree.node 2885251 [3,2,12,7,6] 4
RankTree.empty
RankTree.empty)))
(RankTree.node 3261647 [6,0,10,0,12] 2
(RankTree.node 2894906 [3,4,1,2,9] 7
(RankTree.node 2894905 [3,4,1,2,8] 7
(RankTree.node 2894904 [3,4,1,2,7] 7
RankTree.empty
RankTree.empty)
RankTree.empty)
(RankTree.node 2988821 [3,17,14,5,7] 1
RankTree.empty
RankTree.empty))
(RankTree.node 3261653 [6,0,10,0,18] 2
(RankTree.node 3261652 [6,0,10,0,17] 2
(RankTree.node 3261648 [6,0,10,0,13] 2
RankTree.empty
RankTree.empty)
RankTree.empty)
(RankTree.node 3261732 [6,0,10,5,2] 2
RankTree.empty
RankTree.empty))))
(RankTree.node 3289172 [6,4,10,5,6] 2
(RankTree.node 3289087 [6,4,10,0,16] 2
(RankTree.node 3289083 [6,4,10,0,12] 2
(RankTree.node 3261738 [6,0,10,5,8] 2
(RankTree.node 3261737 [6,0,10,5,7] 2
RankTree.empty
RankTree.empty)
RankTree.empty)
(RankTree.node 3289084 [6,4,10,0,13] 2
RankTree.empty
RankTree.empty))
(RankTree.node 3289168 [6,4,10,5,2] 2
(RankTree.node 3289089 [6,4,10,0,18] 2
(RankTree.node 3289088 [6,4,10,0,17] 2
RankTree.empty
RankTree.empty)
RankTree.empty)
(RankTree.node 3289169 [6,4,10,5,3] 2
RankTree.empty
RankTree.empty)))
(RankTree.node 3289475 [6,4,11,2,5] 2
(RankTree.node 3289470 [6,4,11,2,0] 0
(RankTree.node 3289174 [6,4,10,5,8] 2
(RankTree.node 3289173 [6,4,10,5,7] 2
RankTree.empty
RankTree.empty)
RankTree.empty)
(RankTree.node 3289471 [6,4,11,2,1] 2
RankTree.empty
RankTree.empty))
(RankTree.node 3289556 [6,4,11,6,10] 2
(RankTree.node 3289476 [6,4,11,2,6] 2
RankTree.empty
RankTree.empty)
(RankTree.node 3289557 [6,4,11,6,11] 2
RankTree.empty
RankTree.empty))))))
(RankTree.node 4101735 [12,9,0,2,15] 3
(RankTree.node 4046855 [12,1,0,2,7] 3
(RankTree.node 3294061 [6,5,4,15,12] 5
(RankTree.node 3292347 [6,5,0,1,8] 2
(RankTree.node 3292342 [6,5,0,1,3] 2
(RankTree.node 3292341 [6,5,0,1,2] 2
(RankTree.node 3289562 [6,4,11,6,16] 2
RankTree.empty
RankTree.empty)
RankTree.empty)
(RankTree.node 3292346 [6,5,0,1,7] 2
RankTree.empty
RankTree.empty))
(RankTree.node 3292432 [6,5,0,5,17] 5
(RankTree.node 3292428 [6,5,0,5,13] 5
(RankTree.node 3292427 [6,5,0,5,12] 5
RankTree.empty
RankTree.empty)
RankTree.empty)
(RankTree.node 3292433 [6,5,0,5,18] 5
RankTree.empty
RankTree.empty)))
(RankTree.node 3313712 [6,8,2,4,17] 8
(RankTree.node 3294066 [6,5,4,15,17] 5
(RankTree.node 3294065 [6,5,4,15,16] 5
(RankTree.node 3294062 [6,5,4,15,13] 5
RankTree.empty
RankTree.empty)
RankTree.empty)
(RankTree.node 3313709 [6,8,2,4,14] 8
RankTree.empty
RankTree.empty))
(RankTree.node 4046853 [12,1,0,2,5] 3
(RankTree.node 3494703 [7,15,9,11,14] 2
(RankTree.node 3313713 [6,8,2,4,18] 8
RankTree.empty
RankTree.empty)
RankTree.empty)
(RankTree.node 4046854 [12,1,0,2,6] 3
RankTree.empty
RankTree.empty))))
(RankTree.node 4101683 [12,9,0,0,1] 0
(RankTree.node 4047025 [12,1,0,11,6] 3
(RankTree.node 4046864 [12,1,0,2,16] 3
(RankTree.node 4046863 [12,1,0,2,15] 3
(RankTree.node 4046862 [12,1,0,2,14] 3
RankTree.empty
RankTree.empty)
RankTree.empty)
(RankTree.node 4047024 [12,1,0,11,5] 3
RankTree.empty
RankTree.empty))
(RankTree.node 4047034 [12,1,0,11,15] 3
(RankTree.node 4047033 [12,1,0,11,14] 3
(RankTree.node 4047026 [12,1,0,11,7] 3
RankTree.empty
RankTree.empty)
RankTree.empty)
(RankTree.node 4047035 [12,1,0,11,16] 3
RankTree.empty
RankTree.empty)))
(RankTree.node 4101695 [12,9,0,0,13] 0
(RankTree.node 4101692 [12,9,0,0,10] 0
(RankTree.node 4101686 [12,9,0,0,4] 0
(RankTree.node 4101685 [12,9,0,0,3] 0
RankTree.empty
RankTree.empty)
RankTree.empty)
(RankTree.node 4101694 [12,9,0,0,12] 0
RankTree.empty
RankTree.empty))
(RankTree.node 4101727 [12,9,0,2,7] 3
(RankTree.node 4101726 [12,9,0,2,6] 3
(RankTree.node 4101724 [12,9,0,2,4] 3
RankTree.empty
RankTree.empty)
RankTree.empty)
(RankTree.node 4101733 [12,9,0,2,13] 3
RankTree.empty
RankTree.empty)))))
(RankTree.node 4108594 [12,10,0,2,15] 3
(RankTree.node 4102509 [12,9,2,5,10] 3
(RankTree.node 4101904 [12,9,0,11,13] 3
(RankTree.node 4101897 [12,9,0,11,6] 3
(RankTree.node 4101895 [12,9,0,11,4] 3
(RankTree.node 4101736 [12,9,0,2,16] 3
RankTree.empty
RankTree.empty)
RankTree.empty)
(RankTree.node 4101898 [12,9,0,11,7] 3
RankTree.empty
RankTree.empty))
(RankTree.node 4102500 [12,9,2,5,1] 1
(RankTree.node 4101907 [12,9,0,11,16] 3
(RankTree.node 4101906 [12,9,0,11,15] 3
RankTree.empty
RankTree.empty)
RankTree.empty)
(RankTree.node 4102502 [12,9,2,5,3] 3
RankTree.empty
RankTree.empty)))
(RankTree.node 4102682 [12,9,2,14,12] 3
(RankTree.node 4102673 [12,9,2,14,3] 3
(RankTree.node 4102671 [12,9,2,14,1] 3
(RankTree.node 4102511 [12,9,2,5,12] 3
RankTree.empty
RankTree.empty)
RankTree.empty)
(RankTree.node 4102680 [12,9,2,14,10] 3
RankTree.empty
RankTree.empty))
(RankTree.node 4108586 [12,10,0,2,7] 3
(RankTree.node 4108585 [12,10,0,2,6] 3
(RankTree.node 4108584 [12,10,0,2,5] 3
RankTree.empty
RankTree.empty)
RankTree.empty)
(RankTree.node 4108593 [12,10,0,2,14] 3
RankTree.empty
RankTree.empty))))
(RankTree.node 4112006 [12,10,9,11,7] 6
(RankTree.node 4108764 [12,10,0,11,14] 6
(RankTree.node 4108756 [12,10,0,11,6] 6
(RankTree.node 4108755 [12,10,0,11,5] 6
(RankTree.node 4108595 [12,10,0,2,16] 3
RankTree.empty
RankTree.empty)
RankTree.empty)
(RankTree.node 4108757 [12,10,0,11,7] 6
RankTree.empty
RankTree.empty))
(RankTree.node 4112004 [12,10,9,11,5] 6
(RankTree.node 4108766 [12,10,0,11,16] 6
(RankTree.node 4108765 [12,10,0,11,15] 6
RankTree.empty
RankTree.empty)
RankTree.empty)
(RankTree.node 4112005 [12,10,9,11,6] 6
RankTree.empty
RankTree.empty)))
(RankTree.node 4151326 [12,16,4,9,16] 9
(RankTree.node 4112015 [12,10,9,11,16] 6
(RankTree.node 4112014 [12,10,9,11,15] 6
(RankTree.node 4112013 [12,10,9,11,14] 6
RankTree.empty
RankTree.empty)
RankTree.empty)
(RankTree.node 4151324 [12,16,4,9,14] 9
RankTree.empty
RankTree.empty))
(RankTree.node 4444717 [15,2,0,4,9] 0
(RankTree.node 4151328 [12,16,4,9,18] 0
RankTree.empty
RankTree.empty)
(RankTree.node 4506448 [15,11,0,4,9] 3
RankTree.empty
RankTree.empty)))))))

private theorem inherited_lookups :
    FSixteenHighTailRankCertificate.rankTree.All
      (fun p r => lookup rankTree p = some r) := by
  decide +kernel

private theorem inherited_row (p : Word) (r : Nat)
    (hp : lookup FSixteenHighTailRankCertificate.rankTree p = some r) :
    checkRow rankTree SevenColumn.fastPrefixPredecessors p r = true := by
  apply List.all_eq_true.mpr
  intro q hq
  obtain ⟨s,hs,hslt⟩ :=
    checkedRows_closed FSixteenHighTailRankCertificate.checked_fast_rows hp hq
  have hNew : lookup rankTree q = some s :=
    lookup_all inherited_lookups hs
  simpa only [checkBelow,hNew,decide_eq_true_eq] using hslt

private theorem inherited_width (p : Word) (r : Nat)
    (hp : lookup FSixteenHighTailRankCertificate.rankTree p = some r) :
    p.length = 5 ∧ EarlierFiveAncestryCuts.shortWidthConflict p = true :=
  lookup_all FSixteenHighTailRankCertificate.checked_widths hp

private theorem new_fast_row_000 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,12,0,1,3] 0 = true := by
  decide +kernel

private theorem new_fast_row_001 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,18,16,12,3] 0 = true := by
  decide +kernel

private theorem new_fast_row_002 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,4,1,2,7] 7 = true := by
  decide +kernel

private theorem new_fast_row_003 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,17,14,5,7] 1 = true := by
  decide +kernel

private theorem new_fast_row_004 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,0,10,0,12] 2 = true := by
  decide +kernel

private theorem new_fast_row_005 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,0,10,5,2] 2 = true := by
  decide +kernel

private theorem new_fast_row_006 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,5,0,1,2] 2 = true := by
  decide +kernel

private theorem new_fast_row_007 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,5,0,5,12] 5 = true := by
  decide +kernel

private theorem new_fast_row_008 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,5,4,15,16] 5 = true := by
  decide +kernel

private theorem new_fast_row_009 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,8,2,4,14] 8 = true := by
  decide +kernel

private theorem new_fast_row_010 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [7,15,9,11,14] 2 = true := by
  decide +kernel

private theorem new_fast_row_011 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,1,0,2,5] 3 = true := by
  decide +kernel

private theorem new_fast_row_012 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,1,0,2,14] 3 = true := by
  decide +kernel

private theorem new_fast_row_013 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,1,0,11,5] 3 = true := by
  decide +kernel

private theorem new_fast_row_014 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,1,0,11,14] 3 = true := by
  decide +kernel

private theorem new_fast_row_015 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,10,0,2,5] 3 = true := by
  decide +kernel

private theorem new_fast_row_016 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,10,0,2,14] 3 = true := by
  decide +kernel

private theorem new_fast_row_017 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,10,0,11,5] 6 = true := by
  decide +kernel

private theorem new_fast_row_018 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,10,0,11,14] 6 = true := by
  decide +kernel

private theorem new_fast_row_019 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,10,9,11,5] 6 = true := by
  decide +kernel

private theorem new_fast_row_020 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,10,9,11,14] 6 = true := by
  decide +kernel

private theorem new_fast_row_021 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [15,2,0,4,9] 0 = true := by
  decide +kernel

private theorem new_fast_row_022 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [15,11,0,4,9] 3 = true := by
  decide +kernel

theorem checked_fast_rows :
    CheckedRows rankTree SevenColumn.fastPrefixPredecessors := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨True.intro, (inherited_row [1,10,2,0,3] 0 (by decide +kernel)), True.intro⟩, (inherited_row [1,10,2,0,4] 0 (by decide +kernel)), True.intro⟩, (inherited_row [1,10,2,1,5] 0 (by decide +kernel)), ⟨True.intro, (inherited_row [1,10,2,1,6] 0 (by decide +kernel)), True.intro⟩⟩, (inherited_row [1,10,2,1,7] 0 (by decide +kernel)), ⟨⟨⟨True.intro, (inherited_row [1,11,2,0,3] 0 (by decide +kernel)), True.intro⟩, (inherited_row [1,11,2,0,4] 0 (by decide +kernel)), True.intro⟩, (inherited_row [1,11,2,1,5] 0 (by decide +kernel)), ⟨True.intro, (inherited_row [1,11,2,1,6] 0 (by decide +kernel)), True.intro⟩⟩⟩, (inherited_row [1,11,2,1,7] 0 (by decide +kernel)), ⟨⟨⟨⟨True.intro, (inherited_row [1,11,2,5,10] 0 (by decide +kernel)), True.intro⟩, (inherited_row [1,11,2,5,11] 0 (by decide +kernel)), True.intro⟩, (inherited_row [1,11,2,6,12] 0 (by decide +kernel)), ⟨True.intro, (inherited_row [1,11,2,6,13] 0 (by decide +kernel)), True.intro⟩⟩, (inherited_row [1,11,4,10,0] 0 (by decide +kernel)), ⟨⟨⟨True.intro, (inherited_row [1,11,4,10,1] 0 (by decide +kernel)), True.intro⟩, (inherited_row [1,11,4,11,2] 0 (by decide +kernel)), True.intro⟩, (inherited_row [1,11,4,11,3] 0 (by decide +kernel)), ⟨True.intro, (inherited_row [1,11,4,11,4] 0 (by decide +kernel)), True.intro⟩⟩⟩⟩, (inherited_row [1,11,4,11,9] 0 (by decide +kernel)), ⟨⟨⟨⟨⟨True.intro, (inherited_row [1,11,5,13,12] 0 (by decide +kernel)), True.intro⟩, (inherited_row [1,11,5,13,13] 0 (by decide +kernel)), True.intro⟩, new_fast_row_000, ⟨True.intro, (inherited_row [1,12,0,1,4] 0 (by decide +kernel)), True.intro⟩⟩, new_fast_row_001, ⟨⟨⟨True.intro, (inherited_row [3,0,5,0,6] 1 (by decide +kernel)), True.intro⟩, (inherited_row [3,0,5,0,8] 1 (by decide +kernel)), True.intro⟩, (inherited_row [3,0,5,0,9] 1 (by decide +kernel)), ⟨True.intro, (inherited_row [3,0,5,2,11] 1 (by decide +kernel)), True.intro⟩⟩⟩, (inherited_row [3,0,5,2,13] 1 (by decide +kernel)), ⟨⟨⟨⟨True.intro, (inherited_row [3,0,5,2,14] 1 (by decide +kernel)), True.intro⟩, (inherited_row [3,2,5,0,6] 1 (by decide +kernel)), True.intro⟩, (inherited_row [3,2,5,0,8] 1 (by decide +kernel)), ⟨True.intro, (inherited_row [3,2,5,0,9] 1 (by decide +kernel)), True.intro⟩⟩, (inherited_row [3,2,5,2,11] 1 (by decide +kernel)), ⟨⟨⟨True.intro, (inherited_row [3,2,5,2,13] 1 (by decide +kernel)), True.intro⟩, (inherited_row [3,2,5,2,14] 1 (by decide +kernel)), True.intro⟩, (inherited_row [3,2,5,11,0] 1 (by decide +kernel)), ⟨True.intro, (inherited_row [3,2,5,11,2] 1 (by decide +kernel)), True.intro⟩⟩⟩⟩⟩, (inherited_row [3,2,5,13,4] 1 (by decide +kernel)), ⟨⟨⟨⟨⟨⟨True.intro, (inherited_row [3,2,5,13,5] 1 (by decide +kernel)), True.intro⟩, (inherited_row [3,2,5,13,7] 1 (by decide +kernel)), True.intro⟩, (inherited_row [3,2,10,0,1] 1 (by decide +kernel)), ⟨True.intro, (inherited_row [3,2,10,0,3] 1 (by decide +kernel)), True.intro⟩⟩, (inherited_row [3,2,10,0,4] 1 (by decide +kernel)), ⟨⟨⟨True.intro, (inherited_row [3,2,10,2,6] 4 (by decide +kernel)), True.intro⟩, (inherited_row [3,2,10,2,8] 4 (by decide +kernel)), True.intro⟩, (inherited_row [3,2,10,2,9] 4 (by decide +kernel)), ⟨True.intro, (inherited_row [3,2,12,7,6] 4 (by decide +kernel)), True.intro⟩⟩⟩, (inherited_row [3,2,12,7,8] 4 (by decide +kernel)), ⟨⟨⟨⟨True.intro, new_fast_row_002, True.intro⟩, (inherited_row [3,4,1,2,8] 7 (by decide +kernel)), True.intro⟩, (inherited_row [3,4,1,2,9] 7 (by decide +kernel)), ⟨True.intro, new_fast_row_003, True.intro⟩⟩, new_fast_row_004, ⟨⟨⟨True.intro, (inherited_row [6,0,10,0,13] 2 (by decide +kernel)), True.intro⟩, (inherited_row [6,0,10,0,17] 2 (by decide +kernel)), True.intro⟩, (inherited_row [6,0,10,0,18] 2 (by decide +kernel)), ⟨True.intro, new_fast_row_005, True.intro⟩⟩⟩⟩, (inherited_row [6,0,10,5,3] 2 (by decide +kernel)), ⟨⟨⟨⟨⟨True.intro, (inherited_row [6,0,10,5,7] 2 (by decide +kernel)), True.intro⟩, (inherited_row [6,0,10,5,8] 2 (by decide +kernel)), True.intro⟩, (inherited_row [6,4,10,0,12] 2 (by decide +kernel)), ⟨True.intro, (inherited_row [6,4,10,0,13] 2 (by decide +kernel)), True.intro⟩⟩, (inherited_row [6,4,10,0,16] 2 (by decide +kernel)), ⟨⟨⟨True.intro, (inherited_row [6,4,10,0,17] 2 (by decide +kernel)), True.intro⟩, (inherited_row [6,4,10,0,18] 2 (by decide +kernel)), True.intro⟩, (inherited_row [6,4,10,5,2] 2 (by decide +kernel)), ⟨True.intro, (inherited_row [6,4,10,5,3] 2 (by decide +kernel)), True.intro⟩⟩⟩, (inherited_row [6,4,10,5,6] 2 (by decide +kernel)), ⟨⟨⟨⟨True.intro, (inherited_row [6,4,10,5,7] 2 (by decide +kernel)), True.intro⟩, (inherited_row [6,4,10,5,8] 2 (by decide +kernel)), True.intro⟩, (inherited_row [6,4,11,2,0] 0 (by decide +kernel)), ⟨True.intro, (inherited_row [6,4,11,2,1] 2 (by decide +kernel)), True.intro⟩⟩, (inherited_row [6,4,11,2,5] 2 (by decide +kernel)), ⟨⟨True.intro, (inherited_row [6,4,11,2,6] 2 (by decide +kernel)), True.intro⟩, (inherited_row [6,4,11,6,10] 2 (by decide +kernel)), ⟨True.intro, (inherited_row [6,4,11,6,11] 2 (by decide +kernel)), True.intro⟩⟩⟩⟩⟩⟩, (inherited_row [6,4,11,6,15] 2 (by decide +kernel)), ⟨⟨⟨⟨⟨⟨⟨True.intro, (inherited_row [6,4,11,6,16] 2 (by decide +kernel)), True.intro⟩, new_fast_row_006, True.intro⟩, (inherited_row [6,5,0,1,3] 2 (by decide +kernel)), ⟨True.intro, (inherited_row [6,5,0,1,7] 2 (by decide +kernel)), True.intro⟩⟩, (inherited_row [6,5,0,1,8] 2 (by decide +kernel)), ⟨⟨⟨True.intro, new_fast_row_007, True.intro⟩, (inherited_row [6,5,0,5,13] 5 (by decide +kernel)), True.intro⟩, (inherited_row [6,5,0,5,17] 5 (by decide +kernel)), ⟨True.intro, (inherited_row [6,5,0,5,18] 5 (by decide +kernel)), True.intro⟩⟩⟩, (inherited_row [6,5,4,15,12] 5 (by decide +kernel)), ⟨⟨⟨⟨True.intro, (inherited_row [6,5,4,15,13] 5 (by decide +kernel)), True.intro⟩, new_fast_row_008, True.intro⟩, (inherited_row [6,5,4,15,17] 5 (by decide +kernel)), ⟨True.intro, new_fast_row_009, True.intro⟩⟩, (inherited_row [6,8,2,4,17] 8 (by decide +kernel)), ⟨⟨⟨True.intro, (inherited_row [6,8,2,4,18] 8 (by decide +kernel)), True.intro⟩, new_fast_row_010, True.intro⟩, new_fast_row_011, ⟨True.intro, (inherited_row [12,1,0,2,6] 3 (by decide +kernel)), True.intro⟩⟩⟩⟩, (inherited_row [12,1,0,2,7] 3 (by decide +kernel)), ⟨⟨⟨⟨⟨True.intro, new_fast_row_012, True.intro⟩, (inherited_row [12,1,0,2,15] 3 (by decide +kernel)), True.intro⟩, (inherited_row [12,1,0,2,16] 3 (by decide +kernel)), ⟨True.intro, new_fast_row_013, True.intro⟩⟩, (inherited_row [12,1,0,11,6] 3 (by decide +kernel)), ⟨⟨⟨True.intro, (inherited_row [12,1,0,11,7] 3 (by decide +kernel)), True.intro⟩, new_fast_row_014, True.intro⟩, (inherited_row [12,1,0,11,15] 3 (by decide +kernel)), ⟨True.intro, (inherited_row [12,1,0,11,16] 3 (by decide +kernel)), True.intro⟩⟩⟩, (inherited_row [12,9,0,0,1] 0 (by decide +kernel)), ⟨⟨⟨⟨True.intro, (inherited_row [12,9,0,0,3] 0 (by decide +kernel)), True.intro⟩, (inherited_row [12,9,0,0,4] 0 (by decide +kernel)), True.intro⟩, (inherited_row [12,9,0,0,10] 0 (by decide +kernel)), ⟨True.intro, (inherited_row [12,9,0,0,12] 0 (by decide +kernel)), True.intro⟩⟩, (inherited_row [12,9,0,0,13] 0 (by decide +kernel)), ⟨⟨⟨True.intro, (inherited_row [12,9,0,2,4] 3 (by decide +kernel)), True.intro⟩, (inherited_row [12,9,0,2,6] 3 (by decide +kernel)), True.intro⟩, (inherited_row [12,9,0,2,7] 3 (by decide +kernel)), ⟨True.intro, (inherited_row [12,9,0,2,13] 3 (by decide +kernel)), True.intro⟩⟩⟩⟩⟩, (inherited_row [12,9,0,2,15] 3 (by decide +kernel)), ⟨⟨⟨⟨⟨⟨True.intro, (inherited_row [12,9,0,2,16] 3 (by decide +kernel)), True.intro⟩, (inherited_row [12,9,0,11,4] 3 (by decide +kernel)), True.intro⟩, (inherited_row [12,9,0,11,6] 3 (by decide +kernel)), ⟨True.intro, (inherited_row [12,9,0,11,7] 3 (by decide +kernel)), True.intro⟩⟩, (inherited_row [12,9,0,11,13] 3 (by decide +kernel)), ⟨⟨⟨True.intro, (inherited_row [12,9,0,11,15] 3 (by decide +kernel)), True.intro⟩, (inherited_row [12,9,0,11,16] 3 (by decide +kernel)), True.intro⟩, (inherited_row [12,9,2,5,1] 1 (by decide +kernel)), ⟨True.intro, (inherited_row [12,9,2,5,3] 3 (by decide +kernel)), True.intro⟩⟩⟩, (inherited_row [12,9,2,5,10] 3 (by decide +kernel)), ⟨⟨⟨⟨True.intro, (inherited_row [12,9,2,5,12] 3 (by decide +kernel)), True.intro⟩, (inherited_row [12,9,2,14,1] 3 (by decide +kernel)), True.intro⟩, (inherited_row [12,9,2,14,3] 3 (by decide +kernel)), ⟨True.intro, (inherited_row [12,9,2,14,10] 3 (by decide +kernel)), True.intro⟩⟩, (inherited_row [12,9,2,14,12] 3 (by decide +kernel)), ⟨⟨⟨True.intro, new_fast_row_015, True.intro⟩, (inherited_row [12,10,0,2,6] 3 (by decide +kernel)), True.intro⟩, (inherited_row [12,10,0,2,7] 3 (by decide +kernel)), ⟨True.intro, new_fast_row_016, True.intro⟩⟩⟩⟩, (inherited_row [12,10,0,2,15] 3 (by decide +kernel)), ⟨⟨⟨⟨⟨True.intro, (inherited_row [12,10,0,2,16] 3 (by decide +kernel)), True.intro⟩, new_fast_row_017, True.intro⟩, (inherited_row [12,10,0,11,6] 6 (by decide +kernel)), ⟨True.intro, (inherited_row [12,10,0,11,7] 6 (by decide +kernel)), True.intro⟩⟩, new_fast_row_018, ⟨⟨⟨True.intro, (inherited_row [12,10,0,11,15] 6 (by decide +kernel)), True.intro⟩, (inherited_row [12,10,0,11,16] 6 (by decide +kernel)), True.intro⟩, new_fast_row_019, ⟨True.intro, (inherited_row [12,10,9,11,6] 6 (by decide +kernel)), True.intro⟩⟩⟩, (inherited_row [12,10,9,11,7] 6 (by decide +kernel)), ⟨⟨⟨⟨True.intro, new_fast_row_020, True.intro⟩, (inherited_row [12,10,9,11,15] 6 (by decide +kernel)), True.intro⟩, (inherited_row [12,10,9,11,16] 6 (by decide +kernel)), ⟨True.intro, (inherited_row [12,16,4,9,14] 9 (by decide +kernel)), True.intro⟩⟩, (inherited_row [12,16,4,9,16] 9 (by decide +kernel)), ⟨⟨True.intro, (inherited_row [12,16,4,9,18] 0 (by decide +kernel)), True.intro⟩, new_fast_row_021, ⟨True.intro, new_fast_row_022, True.intro⟩⟩⟩⟩⟩⟩⟩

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
      EarlierFiveAncestryCuts.shortWidthConflict w = true) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨True.intro, (inherited_width [1,10,2,0,3] 0 (by decide +kernel)), True.intro⟩, (inherited_width [1,10,2,0,4] 0 (by decide +kernel)), True.intro⟩, (inherited_width [1,10,2,1,5] 0 (by decide +kernel)), ⟨True.intro, (inherited_width [1,10,2,1,6] 0 (by decide +kernel)), True.intro⟩⟩, (inherited_width [1,10,2,1,7] 0 (by decide +kernel)), ⟨⟨⟨True.intro, (inherited_width [1,11,2,0,3] 0 (by decide +kernel)), True.intro⟩, (inherited_width [1,11,2,0,4] 0 (by decide +kernel)), True.intro⟩, (inherited_width [1,11,2,1,5] 0 (by decide +kernel)), ⟨True.intro, (inherited_width [1,11,2,1,6] 0 (by decide +kernel)), True.intro⟩⟩⟩, (inherited_width [1,11,2,1,7] 0 (by decide +kernel)), ⟨⟨⟨⟨True.intro, (inherited_width [1,11,2,5,10] 0 (by decide +kernel)), True.intro⟩, (inherited_width [1,11,2,5,11] 0 (by decide +kernel)), True.intro⟩, (inherited_width [1,11,2,6,12] 0 (by decide +kernel)), ⟨True.intro, (inherited_width [1,11,2,6,13] 0 (by decide +kernel)), True.intro⟩⟩, (inherited_width [1,11,4,10,0] 0 (by decide +kernel)), ⟨⟨⟨True.intro, (inherited_width [1,11,4,10,1] 0 (by decide +kernel)), True.intro⟩, (inherited_width [1,11,4,11,2] 0 (by decide +kernel)), True.intro⟩, (inherited_width [1,11,4,11,3] 0 (by decide +kernel)), ⟨True.intro, (inherited_width [1,11,4,11,4] 0 (by decide +kernel)), True.intro⟩⟩⟩⟩, (inherited_width [1,11,4,11,9] 0 (by decide +kernel)), ⟨⟨⟨⟨⟨True.intro, (inherited_width [1,11,5,13,12] 0 (by decide +kernel)), True.intro⟩, (inherited_width [1,11,5,13,13] 0 (by decide +kernel)), True.intro⟩, (by decide +kernel), ⟨True.intro, (inherited_width [1,12,0,1,4] 0 (by decide +kernel)), True.intro⟩⟩, (by decide +kernel), ⟨⟨⟨True.intro, (inherited_width [3,0,5,0,6] 1 (by decide +kernel)), True.intro⟩, (inherited_width [3,0,5,0,8] 1 (by decide +kernel)), True.intro⟩, (inherited_width [3,0,5,0,9] 1 (by decide +kernel)), ⟨True.intro, (inherited_width [3,0,5,2,11] 1 (by decide +kernel)), True.intro⟩⟩⟩, (inherited_width [3,0,5,2,13] 1 (by decide +kernel)), ⟨⟨⟨⟨True.intro, (inherited_width [3,0,5,2,14] 1 (by decide +kernel)), True.intro⟩, (inherited_width [3,2,5,0,6] 1 (by decide +kernel)), True.intro⟩, (inherited_width [3,2,5,0,8] 1 (by decide +kernel)), ⟨True.intro, (inherited_width [3,2,5,0,9] 1 (by decide +kernel)), True.intro⟩⟩, (inherited_width [3,2,5,2,11] 1 (by decide +kernel)), ⟨⟨⟨True.intro, (inherited_width [3,2,5,2,13] 1 (by decide +kernel)), True.intro⟩, (inherited_width [3,2,5,2,14] 1 (by decide +kernel)), True.intro⟩, (inherited_width [3,2,5,11,0] 1 (by decide +kernel)), ⟨True.intro, (inherited_width [3,2,5,11,2] 1 (by decide +kernel)), True.intro⟩⟩⟩⟩⟩, (inherited_width [3,2,5,13,4] 1 (by decide +kernel)), ⟨⟨⟨⟨⟨⟨True.intro, (inherited_width [3,2,5,13,5] 1 (by decide +kernel)), True.intro⟩, (inherited_width [3,2,5,13,7] 1 (by decide +kernel)), True.intro⟩, (inherited_width [3,2,10,0,1] 1 (by decide +kernel)), ⟨True.intro, (inherited_width [3,2,10,0,3] 1 (by decide +kernel)), True.intro⟩⟩, (inherited_width [3,2,10,0,4] 1 (by decide +kernel)), ⟨⟨⟨True.intro, (inherited_width [3,2,10,2,6] 4 (by decide +kernel)), True.intro⟩, (inherited_width [3,2,10,2,8] 4 (by decide +kernel)), True.intro⟩, (inherited_width [3,2,10,2,9] 4 (by decide +kernel)), ⟨True.intro, (inherited_width [3,2,12,7,6] 4 (by decide +kernel)), True.intro⟩⟩⟩, (inherited_width [3,2,12,7,8] 4 (by decide +kernel)), ⟨⟨⟨⟨True.intro, (by decide +kernel), True.intro⟩, (inherited_width [3,4,1,2,8] 7 (by decide +kernel)), True.intro⟩, (inherited_width [3,4,1,2,9] 7 (by decide +kernel)), ⟨True.intro, (by decide +kernel), True.intro⟩⟩, (by decide +kernel), ⟨⟨⟨True.intro, (inherited_width [6,0,10,0,13] 2 (by decide +kernel)), True.intro⟩, (inherited_width [6,0,10,0,17] 2 (by decide +kernel)), True.intro⟩, (inherited_width [6,0,10,0,18] 2 (by decide +kernel)), ⟨True.intro, (by decide +kernel), True.intro⟩⟩⟩⟩, (inherited_width [6,0,10,5,3] 2 (by decide +kernel)), ⟨⟨⟨⟨⟨True.intro, (inherited_width [6,0,10,5,7] 2 (by decide +kernel)), True.intro⟩, (inherited_width [6,0,10,5,8] 2 (by decide +kernel)), True.intro⟩, (inherited_width [6,4,10,0,12] 2 (by decide +kernel)), ⟨True.intro, (inherited_width [6,4,10,0,13] 2 (by decide +kernel)), True.intro⟩⟩, (inherited_width [6,4,10,0,16] 2 (by decide +kernel)), ⟨⟨⟨True.intro, (inherited_width [6,4,10,0,17] 2 (by decide +kernel)), True.intro⟩, (inherited_width [6,4,10,0,18] 2 (by decide +kernel)), True.intro⟩, (inherited_width [6,4,10,5,2] 2 (by decide +kernel)), ⟨True.intro, (inherited_width [6,4,10,5,3] 2 (by decide +kernel)), True.intro⟩⟩⟩, (inherited_width [6,4,10,5,6] 2 (by decide +kernel)), ⟨⟨⟨⟨True.intro, (inherited_width [6,4,10,5,7] 2 (by decide +kernel)), True.intro⟩, (inherited_width [6,4,10,5,8] 2 (by decide +kernel)), True.intro⟩, (inherited_width [6,4,11,2,0] 0 (by decide +kernel)), ⟨True.intro, (inherited_width [6,4,11,2,1] 2 (by decide +kernel)), True.intro⟩⟩, (inherited_width [6,4,11,2,5] 2 (by decide +kernel)), ⟨⟨True.intro, (inherited_width [6,4,11,2,6] 2 (by decide +kernel)), True.intro⟩, (inherited_width [6,4,11,6,10] 2 (by decide +kernel)), ⟨True.intro, (inherited_width [6,4,11,6,11] 2 (by decide +kernel)), True.intro⟩⟩⟩⟩⟩⟩, (inherited_width [6,4,11,6,15] 2 (by decide +kernel)), ⟨⟨⟨⟨⟨⟨⟨True.intro, (inherited_width [6,4,11,6,16] 2 (by decide +kernel)), True.intro⟩, (by decide +kernel), True.intro⟩, (inherited_width [6,5,0,1,3] 2 (by decide +kernel)), ⟨True.intro, (inherited_width [6,5,0,1,7] 2 (by decide +kernel)), True.intro⟩⟩, (inherited_width [6,5,0,1,8] 2 (by decide +kernel)), ⟨⟨⟨True.intro, (by decide +kernel), True.intro⟩, (inherited_width [6,5,0,5,13] 5 (by decide +kernel)), True.intro⟩, (inherited_width [6,5,0,5,17] 5 (by decide +kernel)), ⟨True.intro, (inherited_width [6,5,0,5,18] 5 (by decide +kernel)), True.intro⟩⟩⟩, (inherited_width [6,5,4,15,12] 5 (by decide +kernel)), ⟨⟨⟨⟨True.intro, (inherited_width [6,5,4,15,13] 5 (by decide +kernel)), True.intro⟩, (by decide +kernel), True.intro⟩, (inherited_width [6,5,4,15,17] 5 (by decide +kernel)), ⟨True.intro, (by decide +kernel), True.intro⟩⟩, (inherited_width [6,8,2,4,17] 8 (by decide +kernel)), ⟨⟨⟨True.intro, (inherited_width [6,8,2,4,18] 8 (by decide +kernel)), True.intro⟩, (by decide +kernel), True.intro⟩, (by decide +kernel), ⟨True.intro, (inherited_width [12,1,0,2,6] 3 (by decide +kernel)), True.intro⟩⟩⟩⟩, (inherited_width [12,1,0,2,7] 3 (by decide +kernel)), ⟨⟨⟨⟨⟨True.intro, (by decide +kernel), True.intro⟩, (inherited_width [12,1,0,2,15] 3 (by decide +kernel)), True.intro⟩, (inherited_width [12,1,0,2,16] 3 (by decide +kernel)), ⟨True.intro, (by decide +kernel), True.intro⟩⟩, (inherited_width [12,1,0,11,6] 3 (by decide +kernel)), ⟨⟨⟨True.intro, (inherited_width [12,1,0,11,7] 3 (by decide +kernel)), True.intro⟩, (by decide +kernel), True.intro⟩, (inherited_width [12,1,0,11,15] 3 (by decide +kernel)), ⟨True.intro, (inherited_width [12,1,0,11,16] 3 (by decide +kernel)), True.intro⟩⟩⟩, (inherited_width [12,9,0,0,1] 0 (by decide +kernel)), ⟨⟨⟨⟨True.intro, (inherited_width [12,9,0,0,3] 0 (by decide +kernel)), True.intro⟩, (inherited_width [12,9,0,0,4] 0 (by decide +kernel)), True.intro⟩, (inherited_width [12,9,0,0,10] 0 (by decide +kernel)), ⟨True.intro, (inherited_width [12,9,0,0,12] 0 (by decide +kernel)), True.intro⟩⟩, (inherited_width [12,9,0,0,13] 0 (by decide +kernel)), ⟨⟨⟨True.intro, (inherited_width [12,9,0,2,4] 3 (by decide +kernel)), True.intro⟩, (inherited_width [12,9,0,2,6] 3 (by decide +kernel)), True.intro⟩, (inherited_width [12,9,0,2,7] 3 (by decide +kernel)), ⟨True.intro, (inherited_width [12,9,0,2,13] 3 (by decide +kernel)), True.intro⟩⟩⟩⟩⟩, (inherited_width [12,9,0,2,15] 3 (by decide +kernel)), ⟨⟨⟨⟨⟨⟨True.intro, (inherited_width [12,9,0,2,16] 3 (by decide +kernel)), True.intro⟩, (inherited_width [12,9,0,11,4] 3 (by decide +kernel)), True.intro⟩, (inherited_width [12,9,0,11,6] 3 (by decide +kernel)), ⟨True.intro, (inherited_width [12,9,0,11,7] 3 (by decide +kernel)), True.intro⟩⟩, (inherited_width [12,9,0,11,13] 3 (by decide +kernel)), ⟨⟨⟨True.intro, (inherited_width [12,9,0,11,15] 3 (by decide +kernel)), True.intro⟩, (inherited_width [12,9,0,11,16] 3 (by decide +kernel)), True.intro⟩, (inherited_width [12,9,2,5,1] 1 (by decide +kernel)), ⟨True.intro, (inherited_width [12,9,2,5,3] 3 (by decide +kernel)), True.intro⟩⟩⟩, (inherited_width [12,9,2,5,10] 3 (by decide +kernel)), ⟨⟨⟨⟨True.intro, (inherited_width [12,9,2,5,12] 3 (by decide +kernel)), True.intro⟩, (inherited_width [12,9,2,14,1] 3 (by decide +kernel)), True.intro⟩, (inherited_width [12,9,2,14,3] 3 (by decide +kernel)), ⟨True.intro, (inherited_width [12,9,2,14,10] 3 (by decide +kernel)), True.intro⟩⟩, (inherited_width [12,9,2,14,12] 3 (by decide +kernel)), ⟨⟨⟨True.intro, (by decide +kernel), True.intro⟩, (inherited_width [12,10,0,2,6] 3 (by decide +kernel)), True.intro⟩, (inherited_width [12,10,0,2,7] 3 (by decide +kernel)), ⟨True.intro, (by decide +kernel), True.intro⟩⟩⟩⟩, (inherited_width [12,10,0,2,15] 3 (by decide +kernel)), ⟨⟨⟨⟨⟨True.intro, (inherited_width [12,10,0,2,16] 3 (by decide +kernel)), True.intro⟩, (by decide +kernel), True.intro⟩, (inherited_width [12,10,0,11,6] 6 (by decide +kernel)), ⟨True.intro, (inherited_width [12,10,0,11,7] 6 (by decide +kernel)), True.intro⟩⟩, (by decide +kernel), ⟨⟨⟨True.intro, (inherited_width [12,10,0,11,15] 6 (by decide +kernel)), True.intro⟩, (inherited_width [12,10,0,11,16] 6 (by decide +kernel)), True.intro⟩, (by decide +kernel), ⟨True.intro, (inherited_width [12,10,9,11,6] 6 (by decide +kernel)), True.intro⟩⟩⟩, (inherited_width [12,10,9,11,7] 6 (by decide +kernel)), ⟨⟨⟨⟨True.intro, (by decide +kernel), True.intro⟩, (inherited_width [12,10,9,11,15] 6 (by decide +kernel)), True.intro⟩, (inherited_width [12,10,9,11,16] 6 (by decide +kernel)), ⟨True.intro, (inherited_width [12,16,4,9,14] 9 (by decide +kernel)), True.intro⟩⟩, (inherited_width [12,16,4,9,16] 9 (by decide +kernel)), ⟨⟨True.intro, (inherited_width [12,16,4,9,18] 0 (by decide +kernel)), True.intro⟩, (by decide +kernel), ⟨True.intro, (by decide +kernel), True.intro⟩⟩⟩⟩⟩⟩⟩

theorem lookup_g_fourteen :
    lookup rankTree [6,8,2,4,14] = some 8 := by
  decide +kernel

private theorem rank_age_conflict (t : Nat)
    (ht : 9 ≤ t) (htr : t ≤ 8) : False := by
  omega

/-- The supplied canonical row of any positive-seed orbit, at age at least
nine, cannot have this exact five-column prefix. No occurrence is asserted. -/
theorem numeric_after_nine_no_g_fourteen
    (n t : Nat) (hn : 0 < n) (ht : 9 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hL : 5 ≤ L) :
    wordPrefix (columnSum d L) 5 ≠ [6,8,2,4,14] := by
  intro hbad
  have hr : lookup rankTree (wordPrefix (columnSum d L) 5) = some 8 := by
    rw [hbad]
    exact lookup_g_fourteen
  have htime :=
    EarlierFiveAncestryCuts.numeric_time_le_rank
      rankTree checked_rows checked_widths n hn t d L 8 hd hL hr
  exact rank_age_conflict t ht htime

end P196.Direct196Nongrowth.GFourteenRankEightCertificate
