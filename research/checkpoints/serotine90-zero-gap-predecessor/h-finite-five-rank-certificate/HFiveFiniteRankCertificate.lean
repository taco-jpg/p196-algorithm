import P196.Direct196Nongrowth.FSixteenHighTailRankCertificate

/-!
SOURCE_ONLY_UNCOMPILED.
The five H roots have saved ranks7,3,3,3,3. Their115-node saved closure
has37 nodes in the existing134-node F16 certificate. This module keeps
that entire F16 tree and adds only78 saved nodes, giving212 nodes.
Projection a32ba49fb4a5e323fd42174e72d3a32fb3312fd4 is copied from the
already-saved4096-row result; no inverse enumeration or rank propagation
was run during construction. All saved ranks remain literal.
The134 inherited row proofs are transported by lookup preservation.
Only78 new complete-fast-row proof obligations are generated below;
their decide +kernel proofs are unexecuted in this source-only packet.
The numeric theorem reuses the existing canonical age/width transport.
-/

namespace P196.Direct196Nongrowth.HFiveFiniteRankCertificate
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open SevenColumnProjection SevenColumn.Certificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def rankTree : RankTree :=
(RankTree.node 3289557 [6,4,11,6,11] 2
(RankTree.node 2882837 [3,2,5,13,5] 1
(RankTree.node 2688749 [1,12,0,1,2] 0
(RankTree.node 2682697 [1,11,2,5,11] 0
(RankTree.node 2682593 [1,11,2,0,2] 0
(RankTree.node 2675756 [1,10,2,1,5] 0
(RankTree.node 2675735 [1,10,2,0,3] 0
(RankTree.node 2675734 [1,10,2,0,2] 0
RankTree.empty
RankTree.empty)
(RankTree.node 2675736 [1,10,2,0,4] 0
RankTree.empty
RankTree.empty))
(RankTree.node 2675758 [1,10,2,1,7] 0
(RankTree.node 2675757 [1,10,2,1,6] 0
RankTree.empty
RankTree.empty)
RankTree.empty))
(RankTree.node 2682616 [1,11,2,1,6] 0
(RankTree.node 2682595 [1,11,2,0,4] 0
(RankTree.node 2682594 [1,11,2,0,3] 0
RankTree.empty
RankTree.empty)
(RankTree.node 2682615 [1,11,2,1,5] 0
RankTree.empty
RankTree.empty))
(RankTree.node 2682696 [1,11,2,5,10] 0
(RankTree.node 2682617 [1,11,2,1,7] 0
RankTree.empty
RankTree.empty)
RankTree.empty)))
(RankTree.node 2683524 [1,11,4,11,2] 0
(RankTree.node 2682719 [1,11,2,6,14] 0
(RankTree.node 2682717 [1,11,2,6,12] 0
(RankTree.node 2682714 [1,11,2,6,9] 0
RankTree.empty
RankTree.empty)
(RankTree.node 2682718 [1,11,2,6,13] 0
RankTree.empty
RankTree.empty))
(RankTree.node 2683504 [1,11,4,10,1] 0
(RankTree.node 2683503 [1,11,4,10,0] 0
RankTree.empty
RankTree.empty)
RankTree.empty))
(RankTree.node 2683531 [1,11,4,11,9] 0
(RankTree.node 2683526 [1,11,4,11,4] 0
(RankTree.node 2683525 [1,11,4,11,3] 0
RankTree.empty
RankTree.empty)
RankTree.empty)
(RankTree.node 2683934 [1,11,5,13,13] 0
(RankTree.node 2683933 [1,11,5,13,12] 0
RankTree.empty
RankTree.empty)
RankTree.empty))))
(RankTree.node 2868918 [3,0,5,2,13] 1
(RankTree.node 2868873 [3,0,5,0,6] 1
(RankTree.node 2735910 [1,18,16,13,5] 0
(RankTree.node 2735888 [1,18,16,12,2] 0
(RankTree.node 2688751 [1,12,0,1,4] 0
RankTree.empty
RankTree.empty)
(RankTree.node 2735889 [1,18,16,12,3] 0
RankTree.empty
RankTree.empty))
(RankTree.node 2868872 [3,0,5,0,5] 1
(RankTree.node 2735911 [1,18,16,13,6] 0
RankTree.empty
RankTree.empty)
RankTree.empty))
(RankTree.node 2868915 [3,0,5,2,10] 1
(RankTree.node 2868875 [3,0,5,0,8] 1
(RankTree.node 2868874 [3,0,5,0,7] 1
RankTree.empty
RankTree.empty)
(RankTree.node 2868876 [3,0,5,0,9] 1
RankTree.empty
RankTree.empty))
(RankTree.node 2868917 [3,0,5,2,12] 1
(RankTree.node 2868916 [3,0,5,2,11] 1
RankTree.empty
RankTree.empty)
RankTree.empty)))
(RankTree.node 2882634 [3,2,5,2,11] 1
(RankTree.node 2882593 [3,2,5,0,8] 1
(RankTree.node 2882590 [3,2,5,0,5] 1
(RankTree.node 2868919 [3,0,5,2,14] 1
RankTree.empty
RankTree.empty)
(RankTree.node 2882591 [3,2,5,0,6] 1
RankTree.empty
RankTree.empty))
(RankTree.node 2882633 [3,2,5,2,10] 1
(RankTree.node 2882594 [3,2,5,0,9] 1
RankTree.empty
RankTree.empty)
RankTree.empty))
(RankTree.node 2882794 [3,2,5,11,0] 1
(RankTree.node 2882637 [3,2,5,2,14] 1
(RankTree.node 2882636 [3,2,5,2,13] 1
RankTree.empty
RankTree.empty)
RankTree.empty)
(RankTree.node 2882836 [3,2,5,13,4] 1
(RankTree.node 2882796 [3,2,5,11,2] 1
RankTree.empty
RankTree.empty)
RankTree.empty)))))
(RankTree.node 3261650 [6,0,10,0,15] 2
(RankTree.node 2885250 [3,2,12,7,5] 4
(RankTree.node 2884393 [3,2,10,0,3] 1
(RankTree.node 2884390 [3,2,10,0,0] 1
(RankTree.node 2882839 [3,2,5,13,7] 1
(RankTree.node 2882838 [3,2,5,13,6] 1
RankTree.empty
RankTree.empty)
(RankTree.node 2882841 [3,2,5,13,9] 1
RankTree.empty
RankTree.empty))
(RankTree.node 2884392 [3,2,10,0,2] 1
(RankTree.node 2884391 [3,2,10,0,1] 1
RankTree.empty
RankTree.empty)
RankTree.empty))
(RankTree.node 2884435 [3,2,10,2,7] 4
(RankTree.node 2884433 [3,2,10,2,5] 4
(RankTree.node 2884394 [3,2,10,0,4] 1
RankTree.empty
RankTree.empty)
(RankTree.node 2884434 [3,2,10,2,6] 4
RankTree.empty
RankTree.empty))
(RankTree.node 2884437 [3,2,10,2,9] 4
(RankTree.node 2884436 [3,2,10,2,8] 4
RankTree.empty
RankTree.empty)
RankTree.empty)))
(RankTree.node 2988820 [3,17,14,5,6] 1
(RankTree.node 2894901 [3,4,1,2,4] 7
(RankTree.node 2885252 [3,2,12,7,7] 4
(RankTree.node 2885251 [3,2,12,7,6] 4
RankTree.empty
RankTree.empty)
(RankTree.node 2885253 [3,2,12,7,8] 4
RankTree.empty
RankTree.empty))
(RankTree.node 2894906 [3,4,1,2,9] 7
(RankTree.node 2894905 [3,4,1,2,8] 7
RankTree.empty
RankTree.empty)
RankTree.empty))
(RankTree.node 2988865 [3,17,14,7,13] 1
(RankTree.node 2988863 [3,17,14,7,11] 1
(RankTree.node 2988822 [3,17,14,5,8] 1
RankTree.empty
RankTree.empty)
RankTree.empty)
(RankTree.node 3261648 [6,0,10,0,13] 2
(RankTree.node 3261646 [6,0,10,0,11] 2
RankTree.empty
RankTree.empty)
RankTree.empty))))
(RankTree.node 3289089 [6,4,10,0,18] 2
(RankTree.node 3261738 [6,0,10,5,8] 2
(RankTree.node 3261733 [6,0,10,5,3] 2
(RankTree.node 3261653 [6,0,10,0,18] 2
(RankTree.node 3261652 [6,0,10,0,17] 2
RankTree.empty
RankTree.empty)
(RankTree.node 3261731 [6,0,10,5,1] 2
RankTree.empty
RankTree.empty))
(RankTree.node 3261737 [6,0,10,5,7] 2
(RankTree.node 3261735 [6,0,10,5,5] 2
RankTree.empty
RankTree.empty)
RankTree.empty))
(RankTree.node 3289084 [6,4,10,0,13] 2
(RankTree.node 3289083 [6,4,10,0,12] 2
(RankTree.node 3289082 [6,4,10,0,11] 2
RankTree.empty
RankTree.empty)
RankTree.empty)
(RankTree.node 3289088 [6,4,10,0,17] 2
(RankTree.node 3289087 [6,4,10,0,16] 2
RankTree.empty
RankTree.empty)
RankTree.empty)))
(RankTree.node 3289470 [6,4,11,2,0] 0
(RankTree.node 3289172 [6,4,10,5,6] 2
(RankTree.node 3289168 [6,4,10,5,2] 2
(RankTree.node 3289167 [6,4,10,5,1] 2
RankTree.empty
RankTree.empty)
(RankTree.node 3289169 [6,4,10,5,3] 2
RankTree.empty
RankTree.empty))
(RankTree.node 3289174 [6,4,10,5,8] 2
(RankTree.node 3289173 [6,4,10,5,7] 2
RankTree.empty
RankTree.empty)
RankTree.empty))
(RankTree.node 3289476 [6,4,11,2,6] 2
(RankTree.node 3289475 [6,4,11,2,5] 2
(RankTree.node 3289471 [6,4,11,2,1] 2
RankTree.empty
RankTree.empty)
RankTree.empty)
(RankTree.node 3289556 [6,4,11,6,10] 2
(RankTree.node 3289555 [6,4,11,6,9] 2
RankTree.empty
RankTree.empty)
RankTree.empty))))))
(RankTree.node 4101734 [12,9,0,2,14] 3
(RankTree.node 4046855 [12,1,0,2,7] 3
(RankTree.node 3294059 [6,5,4,15,10] 5
(RankTree.node 3292346 [6,5,0,1,7] 2
(RankTree.node 3292340 [6,5,0,1,1] 2
(RankTree.node 3289561 [6,4,11,6,15] 2
(RankTree.node 3289560 [6,4,11,6,14] 2
RankTree.empty
RankTree.empty)
(RankTree.node 3289562 [6,4,11,6,16] 2
RankTree.empty
RankTree.empty))
(RankTree.node 3292344 [6,5,0,1,5] 2
(RankTree.node 3292342 [6,5,0,1,3] 2
RankTree.empty
RankTree.empty)
RankTree.empty))
(RankTree.node 3292430 [6,5,0,5,15] 5
(RankTree.node 3292426 [6,5,0,5,11] 5
(RankTree.node 3292347 [6,5,0,1,8] 2
RankTree.empty
RankTree.empty)
(RankTree.node 3292428 [6,5,0,5,13] 5
RankTree.empty
RankTree.empty))
(RankTree.node 3292433 [6,5,0,5,18] 5
(RankTree.node 3292432 [6,5,0,5,17] 5
RankTree.empty
RankTree.empty)
RankTree.empty)))
(RankTree.node 3494701 [7,15,9,11,12] 2
(RankTree.node 3294066 [6,5,4,15,17] 5
(RankTree.node 3294062 [6,5,4,15,13] 5
(RankTree.node 3294061 [6,5,4,15,12] 5
RankTree.empty
RankTree.empty)
(RankTree.node 3294064 [6,5,4,15,15] 5
RankTree.empty
RankTree.empty))
(RankTree.node 3313713 [6,8,2,4,18] 8
(RankTree.node 3313712 [6,8,2,4,17] 8
RankTree.empty
RankTree.empty)
RankTree.empty))
(RankTree.node 3494790 [7,15,9,16,6] 2
(RankTree.node 3494786 [7,15,9,16,2] 2
(RankTree.node 3494705 [7,15,9,11,16] 2
RankTree.empty
RankTree.empty)
RankTree.empty)
(RankTree.node 4046854 [12,1,0,2,6] 3
(RankTree.node 4046850 [12,1,0,2,2] 3
RankTree.empty
RankTree.empty)
RankTree.empty))))
(RankTree.node 4101685 [12,9,0,0,3] 0
(RankTree.node 4047030 [12,1,0,11,11] 3
(RankTree.node 4047021 [12,1,0,11,2] 3
(RankTree.node 4046863 [12,1,0,2,15] 3
(RankTree.node 4046859 [12,1,0,2,11] 3
RankTree.empty
RankTree.empty)
(RankTree.node 4046864 [12,1,0,2,16] 3
RankTree.empty
RankTree.empty))
(RankTree.node 4047026 [12,1,0,11,7] 3
(RankTree.node 4047025 [12,1,0,11,6] 3
RankTree.empty
RankTree.empty)
RankTree.empty))
(RankTree.node 4101682 [12,9,0,0,0] 0
(RankTree.node 4047035 [12,1,0,11,16] 3
(RankTree.node 4047034 [12,1,0,11,15] 3
RankTree.empty
RankTree.empty)
RankTree.empty)
(RankTree.node 4101684 [12,9,0,0,2] 0
(RankTree.node 4101683 [12,9,0,0,1] 0
RankTree.empty
RankTree.empty)
RankTree.empty)))
(RankTree.node 4101724 [12,9,0,2,4] 3
(RankTree.node 4101694 [12,9,0,0,12] 0
(RankTree.node 4101692 [12,9,0,0,10] 0
(RankTree.node 4101686 [12,9,0,0,4] 0
RankTree.empty
RankTree.empty)
(RankTree.node 4101693 [12,9,0,0,11] 0
RankTree.empty
RankTree.empty))
(RankTree.node 4101723 [12,9,0,2,3] 3
(RankTree.node 4101695 [12,9,0,0,13] 0
RankTree.empty
RankTree.empty)
RankTree.empty))
(RankTree.node 4101727 [12,9,0,2,7] 3
(RankTree.node 4101726 [12,9,0,2,6] 3
(RankTree.node 4101725 [12,9,0,2,5] 3
RankTree.empty
RankTree.empty)
RankTree.empty)
(RankTree.node 4101733 [12,9,0,2,13] 3
(RankTree.node 4101732 [12,9,0,2,12] 3
RankTree.empty
RankTree.empty)
RankTree.empty)))))
(RankTree.node 4102682 [12,9,2,14,12] 3
(RankTree.node 4102500 [12,9,2,5,1] 1
(RankTree.node 4101898 [12,9,0,11,7] 3
(RankTree.node 4101895 [12,9,0,11,4] 3
(RankTree.node 4101736 [12,9,0,2,16] 3
(RankTree.node 4101735 [12,9,0,2,15] 3
RankTree.empty
RankTree.empty)
(RankTree.node 4101894 [12,9,0,11,3] 3
RankTree.empty
RankTree.empty))
(RankTree.node 4101897 [12,9,0,11,6] 3
(RankTree.node 4101896 [12,9,0,11,5] 3
RankTree.empty
RankTree.empty)
RankTree.empty))
(RankTree.node 4101906 [12,9,0,11,15] 3
(RankTree.node 4101904 [12,9,0,11,13] 3
(RankTree.node 4101903 [12,9,0,11,12] 3
RankTree.empty
RankTree.empty)
(RankTree.node 4101905 [12,9,0,11,14] 3
RankTree.empty
RankTree.empty))
(RankTree.node 4102499 [12,9,2,5,0] 1
(RankTree.node 4101907 [12,9,0,11,16] 3
RankTree.empty
RankTree.empty)
RankTree.empty)))
(RankTree.node 4102671 [12,9,2,14,1] 3
(RankTree.node 4102510 [12,9,2,5,11] 3
(RankTree.node 4102502 [12,9,2,5,3] 3
(RankTree.node 4102501 [12,9,2,5,2] 3
RankTree.empty
RankTree.empty)
(RankTree.node 4102509 [12,9,2,5,10] 3
RankTree.empty
RankTree.empty))
(RankTree.node 4102670 [12,9,2,14,0] 3
(RankTree.node 4102511 [12,9,2,5,12] 3
RankTree.empty
RankTree.empty)
RankTree.empty))
(RankTree.node 4102679 [12,9,2,14,9] 3
(RankTree.node 4102673 [12,9,2,14,3] 3
(RankTree.node 4102672 [12,9,2,14,2] 3
RankTree.empty
RankTree.empty)
RankTree.empty)
(RankTree.node 4102681 [12,9,2,14,11] 3
(RankTree.node 4102680 [12,9,2,14,10] 3
RankTree.empty
RankTree.empty)
RankTree.empty))))
(RankTree.node 4112001 [12,10,9,11,2] 6
(RankTree.node 4108752 [12,10,0,11,2] 6
(RankTree.node 4108590 [12,10,0,2,11] 3
(RankTree.node 4108585 [12,10,0,2,6] 3
(RankTree.node 4108581 [12,10,0,2,2] 3
RankTree.empty
RankTree.empty)
(RankTree.node 4108586 [12,10,0,2,7] 3
RankTree.empty
RankTree.empty))
(RankTree.node 4108595 [12,10,0,2,16] 3
(RankTree.node 4108594 [12,10,0,2,15] 3
RankTree.empty
RankTree.empty)
RankTree.empty))
(RankTree.node 4108761 [12,10,0,11,11] 6
(RankTree.node 4108757 [12,10,0,11,7] 6
(RankTree.node 4108756 [12,10,0,11,6] 6
RankTree.empty
RankTree.empty)
RankTree.empty)
(RankTree.node 4108766 [12,10,0,11,16] 6
(RankTree.node 4108765 [12,10,0,11,15] 6
RankTree.empty
RankTree.empty)
RankTree.empty)))
(RankTree.node 4151326 [12,16,4,9,16] 9
(RankTree.node 4112014 [12,10,9,11,15] 6
(RankTree.node 4112006 [12,10,9,11,7] 6
(RankTree.node 4112005 [12,10,9,11,6] 6
RankTree.empty
RankTree.empty)
(RankTree.node 4112010 [12,10,9,11,11] 6
RankTree.empty
RankTree.empty))
(RankTree.node 4151324 [12,16,4,9,14] 9
(RankTree.node 4112015 [12,10,9,11,16] 6
RankTree.empty
RankTree.empty)
RankTree.empty))
(RankTree.node 4506453 [15,11,0,4,14] 3
(RankTree.node 4506444 [15,11,0,4,5] 3
(RankTree.node 4151328 [12,16,4,9,18] 0
RankTree.empty
RankTree.empty)
RankTree.empty)
(RankTree.node 4506624 [15,11,0,13,14] 3
(RankTree.node 4506615 [15,11,0,13,5] 3
RankTree.empty
RankTree.empty)
RankTree.empty)))))))

def finiteHRoots : List Word := [[3,4,1,2,4],[15,11,0,4,5],[15,11,0,4,14],[15,11,0,13,5],[15,11,0,13,14]]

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
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,10,2,0,2] 0 = true := by
  decide +kernel

private theorem new_fast_row_001 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,11,2,0,2] 0 = true := by
  decide +kernel

private theorem new_fast_row_002 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,11,2,6,9] 0 = true := by
  decide +kernel

private theorem new_fast_row_003 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,11,2,6,14] 0 = true := by
  decide +kernel

private theorem new_fast_row_004 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,12,0,1,2] 0 = true := by
  decide +kernel

private theorem new_fast_row_005 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,18,16,12,2] 0 = true := by
  decide +kernel

private theorem new_fast_row_006 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,18,16,12,3] 0 = true := by
  decide +kernel

private theorem new_fast_row_007 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,18,16,13,5] 0 = true := by
  decide +kernel

private theorem new_fast_row_008 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,18,16,13,6] 0 = true := by
  decide +kernel

private theorem new_fast_row_009 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,0,5,0,5] 1 = true := by
  decide +kernel

private theorem new_fast_row_010 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,0,5,0,7] 1 = true := by
  decide +kernel

private theorem new_fast_row_011 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,0,5,2,10] 1 = true := by
  decide +kernel

private theorem new_fast_row_012 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,0,5,2,12] 1 = true := by
  decide +kernel

private theorem new_fast_row_013 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,2,5,0,5] 1 = true := by
  decide +kernel

private theorem new_fast_row_014 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,2,5,2,10] 1 = true := by
  decide +kernel

private theorem new_fast_row_015 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,2,5,13,6] 1 = true := by
  decide +kernel

private theorem new_fast_row_016 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,2,5,13,9] 1 = true := by
  decide +kernel

private theorem new_fast_row_017 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,2,10,0,0] 1 = true := by
  decide +kernel

private theorem new_fast_row_018 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,2,10,0,2] 1 = true := by
  decide +kernel

private theorem new_fast_row_019 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,2,10,2,5] 4 = true := by
  decide +kernel

private theorem new_fast_row_020 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,2,10,2,7] 4 = true := by
  decide +kernel

private theorem new_fast_row_021 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,2,12,7,5] 4 = true := by
  decide +kernel

private theorem new_fast_row_022 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,2,12,7,7] 4 = true := by
  decide +kernel

private theorem new_fast_row_023 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,4,1,2,4] 7 = true := by
  decide +kernel

private theorem new_fast_row_024 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,17,14,5,6] 1 = true := by
  decide +kernel

private theorem new_fast_row_025 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,17,14,5,8] 1 = true := by
  decide +kernel

private theorem new_fast_row_026 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,17,14,7,11] 1 = true := by
  decide +kernel

private theorem new_fast_row_027 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,17,14,7,13] 1 = true := by
  decide +kernel

private theorem new_fast_row_028 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,0,10,0,11] 2 = true := by
  decide +kernel

private theorem new_fast_row_029 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,0,10,0,15] 2 = true := by
  decide +kernel

private theorem new_fast_row_030 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,0,10,5,1] 2 = true := by
  decide +kernel

private theorem new_fast_row_031 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,0,10,5,5] 2 = true := by
  decide +kernel

private theorem new_fast_row_032 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,4,10,0,11] 2 = true := by
  decide +kernel

private theorem new_fast_row_033 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,4,10,5,1] 2 = true := by
  decide +kernel

private theorem new_fast_row_034 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,4,11,6,9] 2 = true := by
  decide +kernel

private theorem new_fast_row_035 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,4,11,6,14] 2 = true := by
  decide +kernel

private theorem new_fast_row_036 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,5,0,1,1] 2 = true := by
  decide +kernel

private theorem new_fast_row_037 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,5,0,1,5] 2 = true := by
  decide +kernel

private theorem new_fast_row_038 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,5,0,5,11] 5 = true := by
  decide +kernel

private theorem new_fast_row_039 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,5,0,5,15] 5 = true := by
  decide +kernel

private theorem new_fast_row_040 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,5,4,15,10] 5 = true := by
  decide +kernel

private theorem new_fast_row_041 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,5,4,15,15] 5 = true := by
  decide +kernel

private theorem new_fast_row_042 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [7,15,9,11,12] 2 = true := by
  decide +kernel

private theorem new_fast_row_043 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [7,15,9,11,16] 2 = true := by
  decide +kernel

private theorem new_fast_row_044 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [7,15,9,16,2] 2 = true := by
  decide +kernel

private theorem new_fast_row_045 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [7,15,9,16,6] 2 = true := by
  decide +kernel

private theorem new_fast_row_046 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,1,0,2,2] 3 = true := by
  decide +kernel

private theorem new_fast_row_047 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,1,0,2,11] 3 = true := by
  decide +kernel

private theorem new_fast_row_048 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,1,0,11,2] 3 = true := by
  decide +kernel

private theorem new_fast_row_049 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,1,0,11,11] 3 = true := by
  decide +kernel

private theorem new_fast_row_050 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,9,0,0,0] 0 = true := by
  decide +kernel

private theorem new_fast_row_051 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,9,0,0,2] 0 = true := by
  decide +kernel

private theorem new_fast_row_052 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,9,0,0,11] 0 = true := by
  decide +kernel

private theorem new_fast_row_053 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,9,0,2,3] 3 = true := by
  decide +kernel

private theorem new_fast_row_054 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,9,0,2,5] 3 = true := by
  decide +kernel

private theorem new_fast_row_055 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,9,0,2,12] 3 = true := by
  decide +kernel

private theorem new_fast_row_056 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,9,0,2,14] 3 = true := by
  decide +kernel

private theorem new_fast_row_057 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,9,0,11,3] 3 = true := by
  decide +kernel

private theorem new_fast_row_058 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,9,0,11,5] 3 = true := by
  decide +kernel

private theorem new_fast_row_059 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,9,0,11,12] 3 = true := by
  decide +kernel

private theorem new_fast_row_060 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,9,0,11,14] 3 = true := by
  decide +kernel

private theorem new_fast_row_061 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,9,2,5,0] 1 = true := by
  decide +kernel

private theorem new_fast_row_062 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,9,2,5,2] 3 = true := by
  decide +kernel

private theorem new_fast_row_063 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,9,2,5,11] 3 = true := by
  decide +kernel

private theorem new_fast_row_064 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,9,2,14,0] 3 = true := by
  decide +kernel

private theorem new_fast_row_065 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,9,2,14,2] 3 = true := by
  decide +kernel

private theorem new_fast_row_066 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,9,2,14,9] 3 = true := by
  decide +kernel

private theorem new_fast_row_067 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,9,2,14,11] 3 = true := by
  decide +kernel

private theorem new_fast_row_068 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,10,0,2,2] 3 = true := by
  decide +kernel

private theorem new_fast_row_069 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,10,0,2,11] 3 = true := by
  decide +kernel

private theorem new_fast_row_070 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,10,0,11,2] 6 = true := by
  decide +kernel

private theorem new_fast_row_071 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,10,0,11,11] 6 = true := by
  decide +kernel

private theorem new_fast_row_072 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,10,9,11,2] 6 = true := by
  decide +kernel

private theorem new_fast_row_073 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,10,9,11,11] 6 = true := by
  decide +kernel

private theorem new_fast_row_074 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [15,11,0,4,5] 3 = true := by
  decide +kernel

private theorem new_fast_row_075 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [15,11,0,4,14] 3 = true := by
  decide +kernel

private theorem new_fast_row_076 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [15,11,0,13,5] 3 = true := by
  decide +kernel

private theorem new_fast_row_077 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [15,11,0,13,14] 3 = true := by
  decide +kernel

theorem checked_fast_rows :
    CheckedRows rankTree SevenColumn.fastPrefixPredecessors := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨True.intro, new_fast_row_000, True.intro⟩, (inherited_row [1,10,2,0,3] 0 (by decide +kernel)), ⟨True.intro, (inherited_row [1,10,2,0,4] 0 (by decide +kernel)), True.intro⟩⟩, (inherited_row [1,10,2,1,5] 0 (by decide +kernel)), ⟨⟨True.intro, (inherited_row [1,10,2,1,6] 0 (by decide +kernel)), True.intro⟩, (inherited_row [1,10,2,1,7] 0 (by decide +kernel)), True.intro⟩⟩, new_fast_row_001, ⟨⟨⟨True.intro, (inherited_row [1,11,2,0,3] 0 (by decide +kernel)), True.intro⟩, (inherited_row [1,11,2,0,4] 0 (by decide +kernel)), ⟨True.intro, (inherited_row [1,11,2,1,5] 0 (by decide +kernel)), True.intro⟩⟩, (inherited_row [1,11,2,1,6] 0 (by decide +kernel)), ⟨⟨True.intro, (inherited_row [1,11,2,1,7] 0 (by decide +kernel)), True.intro⟩, (inherited_row [1,11,2,5,10] 0 (by decide +kernel)), True.intro⟩⟩⟩, (inherited_row [1,11,2,5,11] 0 (by decide +kernel)), ⟨⟨⟨⟨True.intro, new_fast_row_002, True.intro⟩, (inherited_row [1,11,2,6,12] 0 (by decide +kernel)), ⟨True.intro, (inherited_row [1,11,2,6,13] 0 (by decide +kernel)), True.intro⟩⟩, new_fast_row_003, ⟨⟨True.intro, (inherited_row [1,11,4,10,0] 0 (by decide +kernel)), True.intro⟩, (inherited_row [1,11,4,10,1] 0 (by decide +kernel)), True.intro⟩⟩, (inherited_row [1,11,4,11,2] 0 (by decide +kernel)), ⟨⟨⟨True.intro, (inherited_row [1,11,4,11,3] 0 (by decide +kernel)), True.intro⟩, (inherited_row [1,11,4,11,4] 0 (by decide +kernel)), True.intro⟩, (inherited_row [1,11,4,11,9] 0 (by decide +kernel)), ⟨⟨True.intro, (inherited_row [1,11,5,13,12] 0 (by decide +kernel)), True.intro⟩, (inherited_row [1,11,5,13,13] 0 (by decide +kernel)), True.intro⟩⟩⟩⟩, new_fast_row_004, ⟨⟨⟨⟨⟨True.intro, (inherited_row [1,12,0,1,4] 0 (by decide +kernel)), True.intro⟩, new_fast_row_005, ⟨True.intro, new_fast_row_006, True.intro⟩⟩, new_fast_row_007, ⟨⟨True.intro, new_fast_row_008, True.intro⟩, new_fast_row_009, True.intro⟩⟩, (inherited_row [3,0,5,0,6] 1 (by decide +kernel)), ⟨⟨⟨True.intro, new_fast_row_010, True.intro⟩, (inherited_row [3,0,5,0,8] 1 (by decide +kernel)), ⟨True.intro, (inherited_row [3,0,5,0,9] 1 (by decide +kernel)), True.intro⟩⟩, new_fast_row_011, ⟨⟨True.intro, (inherited_row [3,0,5,2,11] 1 (by decide +kernel)), True.intro⟩, new_fast_row_012, True.intro⟩⟩⟩, (inherited_row [3,0,5,2,13] 1 (by decide +kernel)), ⟨⟨⟨⟨True.intro, (inherited_row [3,0,5,2,14] 1 (by decide +kernel)), True.intro⟩, new_fast_row_013, ⟨True.intro, (inherited_row [3,2,5,0,6] 1 (by decide +kernel)), True.intro⟩⟩, (inherited_row [3,2,5,0,8] 1 (by decide +kernel)), ⟨⟨True.intro, (inherited_row [3,2,5,0,9] 1 (by decide +kernel)), True.intro⟩, new_fast_row_014, True.intro⟩⟩, (inherited_row [3,2,5,2,11] 1 (by decide +kernel)), ⟨⟨⟨True.intro, (inherited_row [3,2,5,2,13] 1 (by decide +kernel)), True.intro⟩, (inherited_row [3,2,5,2,14] 1 (by decide +kernel)), True.intro⟩, (inherited_row [3,2,5,11,0] 1 (by decide +kernel)), ⟨⟨True.intro, (inherited_row [3,2,5,11,2] 1 (by decide +kernel)), True.intro⟩, (inherited_row [3,2,5,13,4] 1 (by decide +kernel)), True.intro⟩⟩⟩⟩⟩, (inherited_row [3,2,5,13,5] 1 (by decide +kernel)), ⟨⟨⟨⟨⟨⟨True.intro, new_fast_row_015, True.intro⟩, (inherited_row [3,2,5,13,7] 1 (by decide +kernel)), ⟨True.intro, new_fast_row_016, True.intro⟩⟩, new_fast_row_017, ⟨⟨True.intro, (inherited_row [3,2,10,0,1] 1 (by decide +kernel)), True.intro⟩, new_fast_row_018, True.intro⟩⟩, (inherited_row [3,2,10,0,3] 1 (by decide +kernel)), ⟨⟨⟨True.intro, (inherited_row [3,2,10,0,4] 1 (by decide +kernel)), True.intro⟩, new_fast_row_019, ⟨True.intro, (inherited_row [3,2,10,2,6] 4 (by decide +kernel)), True.intro⟩⟩, new_fast_row_020, ⟨⟨True.intro, (inherited_row [3,2,10,2,8] 4 (by decide +kernel)), True.intro⟩, (inherited_row [3,2,10,2,9] 4 (by decide +kernel)), True.intro⟩⟩⟩, new_fast_row_021, ⟨⟨⟨⟨True.intro, (inherited_row [3,2,12,7,6] 4 (by decide +kernel)), True.intro⟩, new_fast_row_022, ⟨True.intro, (inherited_row [3,2,12,7,8] 4 (by decide +kernel)), True.intro⟩⟩, new_fast_row_023, ⟨⟨True.intro, (inherited_row [3,4,1,2,8] 7 (by decide +kernel)), True.intro⟩, (inherited_row [3,4,1,2,9] 7 (by decide +kernel)), True.intro⟩⟩, new_fast_row_024, ⟨⟨⟨True.intro, new_fast_row_025, True.intro⟩, new_fast_row_026, True.intro⟩, new_fast_row_027, ⟨⟨True.intro, new_fast_row_028, True.intro⟩, (inherited_row [6,0,10,0,13] 2 (by decide +kernel)), True.intro⟩⟩⟩⟩, new_fast_row_029, ⟨⟨⟨⟨⟨True.intro, (inherited_row [6,0,10,0,17] 2 (by decide +kernel)), True.intro⟩, (inherited_row [6,0,10,0,18] 2 (by decide +kernel)), ⟨True.intro, new_fast_row_030, True.intro⟩⟩, (inherited_row [6,0,10,5,3] 2 (by decide +kernel)), ⟨⟨True.intro, new_fast_row_031, True.intro⟩, (inherited_row [6,0,10,5,7] 2 (by decide +kernel)), True.intro⟩⟩, (inherited_row [6,0,10,5,8] 2 (by decide +kernel)), ⟨⟨⟨True.intro, new_fast_row_032, True.intro⟩, (inherited_row [6,4,10,0,12] 2 (by decide +kernel)), True.intro⟩, (inherited_row [6,4,10,0,13] 2 (by decide +kernel)), ⟨⟨True.intro, (inherited_row [6,4,10,0,16] 2 (by decide +kernel)), True.intro⟩, (inherited_row [6,4,10,0,17] 2 (by decide +kernel)), True.intro⟩⟩⟩, (inherited_row [6,4,10,0,18] 2 (by decide +kernel)), ⟨⟨⟨⟨True.intro, new_fast_row_033, True.intro⟩, (inherited_row [6,4,10,5,2] 2 (by decide +kernel)), ⟨True.intro, (inherited_row [6,4,10,5,3] 2 (by decide +kernel)), True.intro⟩⟩, (inherited_row [6,4,10,5,6] 2 (by decide +kernel)), ⟨⟨True.intro, (inherited_row [6,4,10,5,7] 2 (by decide +kernel)), True.intro⟩, (inherited_row [6,4,10,5,8] 2 (by decide +kernel)), True.intro⟩⟩, (inherited_row [6,4,11,2,0] 0 (by decide +kernel)), ⟨⟨⟨True.intro, (inherited_row [6,4,11,2,1] 2 (by decide +kernel)), True.intro⟩, (inherited_row [6,4,11,2,5] 2 (by decide +kernel)), True.intro⟩, (inherited_row [6,4,11,2,6] 2 (by decide +kernel)), ⟨⟨True.intro, new_fast_row_034, True.intro⟩, (inherited_row [6,4,11,6,10] 2 (by decide +kernel)), True.intro⟩⟩⟩⟩⟩⟩, (inherited_row [6,4,11,6,11] 2 (by decide +kernel)), ⟨⟨⟨⟨⟨⟨⟨True.intro, new_fast_row_035, True.intro⟩, (inherited_row [6,4,11,6,15] 2 (by decide +kernel)), ⟨True.intro, (inherited_row [6,4,11,6,16] 2 (by decide +kernel)), True.intro⟩⟩, new_fast_row_036, ⟨⟨True.intro, (inherited_row [6,5,0,1,3] 2 (by decide +kernel)), True.intro⟩, new_fast_row_037, True.intro⟩⟩, (inherited_row [6,5,0,1,7] 2 (by decide +kernel)), ⟨⟨⟨True.intro, (inherited_row [6,5,0,1,8] 2 (by decide +kernel)), True.intro⟩, new_fast_row_038, ⟨True.intro, (inherited_row [6,5,0,5,13] 5 (by decide +kernel)), True.intro⟩⟩, new_fast_row_039, ⟨⟨True.intro, (inherited_row [6,5,0,5,17] 5 (by decide +kernel)), True.intro⟩, (inherited_row [6,5,0,5,18] 5 (by decide +kernel)), True.intro⟩⟩⟩, new_fast_row_040, ⟨⟨⟨⟨True.intro, (inherited_row [6,5,4,15,12] 5 (by decide +kernel)), True.intro⟩, (inherited_row [6,5,4,15,13] 5 (by decide +kernel)), ⟨True.intro, new_fast_row_041, True.intro⟩⟩, (inherited_row [6,5,4,15,17] 5 (by decide +kernel)), ⟨⟨True.intro, (inherited_row [6,8,2,4,17] 8 (by decide +kernel)), True.intro⟩, (inherited_row [6,8,2,4,18] 8 (by decide +kernel)), True.intro⟩⟩, new_fast_row_042, ⟨⟨⟨True.intro, new_fast_row_043, True.intro⟩, new_fast_row_044, True.intro⟩, new_fast_row_045, ⟨⟨True.intro, new_fast_row_046, True.intro⟩, (inherited_row [12,1,0,2,6] 3 (by decide +kernel)), True.intro⟩⟩⟩⟩, (inherited_row [12,1,0,2,7] 3 (by decide +kernel)), ⟨⟨⟨⟨⟨True.intro, new_fast_row_047, True.intro⟩, (inherited_row [12,1,0,2,15] 3 (by decide +kernel)), ⟨True.intro, (inherited_row [12,1,0,2,16] 3 (by decide +kernel)), True.intro⟩⟩, new_fast_row_048, ⟨⟨True.intro, (inherited_row [12,1,0,11,6] 3 (by decide +kernel)), True.intro⟩, (inherited_row [12,1,0,11,7] 3 (by decide +kernel)), True.intro⟩⟩, new_fast_row_049, ⟨⟨⟨True.intro, (inherited_row [12,1,0,11,15] 3 (by decide +kernel)), True.intro⟩, (inherited_row [12,1,0,11,16] 3 (by decide +kernel)), True.intro⟩, new_fast_row_050, ⟨⟨True.intro, (inherited_row [12,9,0,0,1] 0 (by decide +kernel)), True.intro⟩, new_fast_row_051, True.intro⟩⟩⟩, (inherited_row [12,9,0,0,3] 0 (by decide +kernel)), ⟨⟨⟨⟨True.intro, (inherited_row [12,9,0,0,4] 0 (by decide +kernel)), True.intro⟩, (inherited_row [12,9,0,0,10] 0 (by decide +kernel)), ⟨True.intro, new_fast_row_052, True.intro⟩⟩, (inherited_row [12,9,0,0,12] 0 (by decide +kernel)), ⟨⟨True.intro, (inherited_row [12,9,0,0,13] 0 (by decide +kernel)), True.intro⟩, new_fast_row_053, True.intro⟩⟩, (inherited_row [12,9,0,2,4] 3 (by decide +kernel)), ⟨⟨⟨True.intro, new_fast_row_054, True.intro⟩, (inherited_row [12,9,0,2,6] 3 (by decide +kernel)), True.intro⟩, (inherited_row [12,9,0,2,7] 3 (by decide +kernel)), ⟨⟨True.intro, new_fast_row_055, True.intro⟩, (inherited_row [12,9,0,2,13] 3 (by decide +kernel)), True.intro⟩⟩⟩⟩⟩, new_fast_row_056, ⟨⟨⟨⟨⟨⟨True.intro, (inherited_row [12,9,0,2,15] 3 (by decide +kernel)), True.intro⟩, (inherited_row [12,9,0,2,16] 3 (by decide +kernel)), ⟨True.intro, new_fast_row_057, True.intro⟩⟩, (inherited_row [12,9,0,11,4] 3 (by decide +kernel)), ⟨⟨True.intro, new_fast_row_058, True.intro⟩, (inherited_row [12,9,0,11,6] 3 (by decide +kernel)), True.intro⟩⟩, (inherited_row [12,9,0,11,7] 3 (by decide +kernel)), ⟨⟨⟨True.intro, new_fast_row_059, True.intro⟩, (inherited_row [12,9,0,11,13] 3 (by decide +kernel)), ⟨True.intro, new_fast_row_060, True.intro⟩⟩, (inherited_row [12,9,0,11,15] 3 (by decide +kernel)), ⟨⟨True.intro, (inherited_row [12,9,0,11,16] 3 (by decide +kernel)), True.intro⟩, new_fast_row_061, True.intro⟩⟩⟩, (inherited_row [12,9,2,5,1] 1 (by decide +kernel)), ⟨⟨⟨⟨True.intro, new_fast_row_062, True.intro⟩, (inherited_row [12,9,2,5,3] 3 (by decide +kernel)), ⟨True.intro, (inherited_row [12,9,2,5,10] 3 (by decide +kernel)), True.intro⟩⟩, new_fast_row_063, ⟨⟨True.intro, (inherited_row [12,9,2,5,12] 3 (by decide +kernel)), True.intro⟩, new_fast_row_064, True.intro⟩⟩, (inherited_row [12,9,2,14,1] 3 (by decide +kernel)), ⟨⟨⟨True.intro, new_fast_row_065, True.intro⟩, (inherited_row [12,9,2,14,3] 3 (by decide +kernel)), True.intro⟩, new_fast_row_066, ⟨⟨True.intro, (inherited_row [12,9,2,14,10] 3 (by decide +kernel)), True.intro⟩, new_fast_row_067, True.intro⟩⟩⟩⟩, (inherited_row [12,9,2,14,12] 3 (by decide +kernel)), ⟨⟨⟨⟨⟨True.intro, new_fast_row_068, True.intro⟩, (inherited_row [12,10,0,2,6] 3 (by decide +kernel)), ⟨True.intro, (inherited_row [12,10,0,2,7] 3 (by decide +kernel)), True.intro⟩⟩, new_fast_row_069, ⟨⟨True.intro, (inherited_row [12,10,0,2,15] 3 (by decide +kernel)), True.intro⟩, (inherited_row [12,10,0,2,16] 3 (by decide +kernel)), True.intro⟩⟩, new_fast_row_070, ⟨⟨⟨True.intro, (inherited_row [12,10,0,11,6] 6 (by decide +kernel)), True.intro⟩, (inherited_row [12,10,0,11,7] 6 (by decide +kernel)), True.intro⟩, new_fast_row_071, ⟨⟨True.intro, (inherited_row [12,10,0,11,15] 6 (by decide +kernel)), True.intro⟩, (inherited_row [12,10,0,11,16] 6 (by decide +kernel)), True.intro⟩⟩⟩, new_fast_row_072, ⟨⟨⟨⟨True.intro, (inherited_row [12,10,9,11,6] 6 (by decide +kernel)), True.intro⟩, (inherited_row [12,10,9,11,7] 6 (by decide +kernel)), ⟨True.intro, new_fast_row_073, True.intro⟩⟩, (inherited_row [12,10,9,11,15] 6 (by decide +kernel)), ⟨⟨True.intro, (inherited_row [12,10,9,11,16] 6 (by decide +kernel)), True.intro⟩, (inherited_row [12,16,4,9,14] 9 (by decide +kernel)), True.intro⟩⟩, (inherited_row [12,16,4,9,16] 9 (by decide +kernel)), ⟨⟨⟨True.intro, (inherited_row [12,16,4,9,18] 0 (by decide +kernel)), True.intro⟩, new_fast_row_074, True.intro⟩, new_fast_row_075, ⟨⟨True.intro, new_fast_row_076, True.intro⟩, new_fast_row_077, True.intro⟩⟩⟩⟩⟩⟩⟩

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
  exact ⟨⟨⟨⟨⟨⟨⟨⟨True.intro, (by decide +kernel), True.intro⟩, (inherited_width [1,10,2,0,3] 0 (by decide +kernel)), ⟨True.intro, (inherited_width [1,10,2,0,4] 0 (by decide +kernel)), True.intro⟩⟩, (inherited_width [1,10,2,1,5] 0 (by decide +kernel)), ⟨⟨True.intro, (inherited_width [1,10,2,1,6] 0 (by decide +kernel)), True.intro⟩, (inherited_width [1,10,2,1,7] 0 (by decide +kernel)), True.intro⟩⟩, (by decide +kernel), ⟨⟨⟨True.intro, (inherited_width [1,11,2,0,3] 0 (by decide +kernel)), True.intro⟩, (inherited_width [1,11,2,0,4] 0 (by decide +kernel)), ⟨True.intro, (inherited_width [1,11,2,1,5] 0 (by decide +kernel)), True.intro⟩⟩, (inherited_width [1,11,2,1,6] 0 (by decide +kernel)), ⟨⟨True.intro, (inherited_width [1,11,2,1,7] 0 (by decide +kernel)), True.intro⟩, (inherited_width [1,11,2,5,10] 0 (by decide +kernel)), True.intro⟩⟩⟩, (inherited_width [1,11,2,5,11] 0 (by decide +kernel)), ⟨⟨⟨⟨True.intro, (by decide +kernel), True.intro⟩, (inherited_width [1,11,2,6,12] 0 (by decide +kernel)), ⟨True.intro, (inherited_width [1,11,2,6,13] 0 (by decide +kernel)), True.intro⟩⟩, (by decide +kernel), ⟨⟨True.intro, (inherited_width [1,11,4,10,0] 0 (by decide +kernel)), True.intro⟩, (inherited_width [1,11,4,10,1] 0 (by decide +kernel)), True.intro⟩⟩, (inherited_width [1,11,4,11,2] 0 (by decide +kernel)), ⟨⟨⟨True.intro, (inherited_width [1,11,4,11,3] 0 (by decide +kernel)), True.intro⟩, (inherited_width [1,11,4,11,4] 0 (by decide +kernel)), True.intro⟩, (inherited_width [1,11,4,11,9] 0 (by decide +kernel)), ⟨⟨True.intro, (inherited_width [1,11,5,13,12] 0 (by decide +kernel)), True.intro⟩, (inherited_width [1,11,5,13,13] 0 (by decide +kernel)), True.intro⟩⟩⟩⟩, (by decide +kernel), ⟨⟨⟨⟨⟨True.intro, (inherited_width [1,12,0,1,4] 0 (by decide +kernel)), True.intro⟩, (by decide +kernel), ⟨True.intro, (by decide +kernel), True.intro⟩⟩, (by decide +kernel), ⟨⟨True.intro, (by decide +kernel), True.intro⟩, (by decide +kernel), True.intro⟩⟩, (inherited_width [3,0,5,0,6] 1 (by decide +kernel)), ⟨⟨⟨True.intro, (by decide +kernel), True.intro⟩, (inherited_width [3,0,5,0,8] 1 (by decide +kernel)), ⟨True.intro, (inherited_width [3,0,5,0,9] 1 (by decide +kernel)), True.intro⟩⟩, (by decide +kernel), ⟨⟨True.intro, (inherited_width [3,0,5,2,11] 1 (by decide +kernel)), True.intro⟩, (by decide +kernel), True.intro⟩⟩⟩, (inherited_width [3,0,5,2,13] 1 (by decide +kernel)), ⟨⟨⟨⟨True.intro, (inherited_width [3,0,5,2,14] 1 (by decide +kernel)), True.intro⟩, (by decide +kernel), ⟨True.intro, (inherited_width [3,2,5,0,6] 1 (by decide +kernel)), True.intro⟩⟩, (inherited_width [3,2,5,0,8] 1 (by decide +kernel)), ⟨⟨True.intro, (inherited_width [3,2,5,0,9] 1 (by decide +kernel)), True.intro⟩, (by decide +kernel), True.intro⟩⟩, (inherited_width [3,2,5,2,11] 1 (by decide +kernel)), ⟨⟨⟨True.intro, (inherited_width [3,2,5,2,13] 1 (by decide +kernel)), True.intro⟩, (inherited_width [3,2,5,2,14] 1 (by decide +kernel)), True.intro⟩, (inherited_width [3,2,5,11,0] 1 (by decide +kernel)), ⟨⟨True.intro, (inherited_width [3,2,5,11,2] 1 (by decide +kernel)), True.intro⟩, (inherited_width [3,2,5,13,4] 1 (by decide +kernel)), True.intro⟩⟩⟩⟩⟩, (inherited_width [3,2,5,13,5] 1 (by decide +kernel)), ⟨⟨⟨⟨⟨⟨True.intro, (by decide +kernel), True.intro⟩, (inherited_width [3,2,5,13,7] 1 (by decide +kernel)), ⟨True.intro, (by decide +kernel), True.intro⟩⟩, (by decide +kernel), ⟨⟨True.intro, (inherited_width [3,2,10,0,1] 1 (by decide +kernel)), True.intro⟩, (by decide +kernel), True.intro⟩⟩, (inherited_width [3,2,10,0,3] 1 (by decide +kernel)), ⟨⟨⟨True.intro, (inherited_width [3,2,10,0,4] 1 (by decide +kernel)), True.intro⟩, (by decide +kernel), ⟨True.intro, (inherited_width [3,2,10,2,6] 4 (by decide +kernel)), True.intro⟩⟩, (by decide +kernel), ⟨⟨True.intro, (inherited_width [3,2,10,2,8] 4 (by decide +kernel)), True.intro⟩, (inherited_width [3,2,10,2,9] 4 (by decide +kernel)), True.intro⟩⟩⟩, (by decide +kernel), ⟨⟨⟨⟨True.intro, (inherited_width [3,2,12,7,6] 4 (by decide +kernel)), True.intro⟩, (by decide +kernel), ⟨True.intro, (inherited_width [3,2,12,7,8] 4 (by decide +kernel)), True.intro⟩⟩, (by decide +kernel), ⟨⟨True.intro, (inherited_width [3,4,1,2,8] 7 (by decide +kernel)), True.intro⟩, (inherited_width [3,4,1,2,9] 7 (by decide +kernel)), True.intro⟩⟩, (by decide +kernel), ⟨⟨⟨True.intro, (by decide +kernel), True.intro⟩, (by decide +kernel), True.intro⟩, (by decide +kernel), ⟨⟨True.intro, (by decide +kernel), True.intro⟩, (inherited_width [6,0,10,0,13] 2 (by decide +kernel)), True.intro⟩⟩⟩⟩, (by decide +kernel), ⟨⟨⟨⟨⟨True.intro, (inherited_width [6,0,10,0,17] 2 (by decide +kernel)), True.intro⟩, (inherited_width [6,0,10,0,18] 2 (by decide +kernel)), ⟨True.intro, (by decide +kernel), True.intro⟩⟩, (inherited_width [6,0,10,5,3] 2 (by decide +kernel)), ⟨⟨True.intro, (by decide +kernel), True.intro⟩, (inherited_width [6,0,10,5,7] 2 (by decide +kernel)), True.intro⟩⟩, (inherited_width [6,0,10,5,8] 2 (by decide +kernel)), ⟨⟨⟨True.intro, (by decide +kernel), True.intro⟩, (inherited_width [6,4,10,0,12] 2 (by decide +kernel)), True.intro⟩, (inherited_width [6,4,10,0,13] 2 (by decide +kernel)), ⟨⟨True.intro, (inherited_width [6,4,10,0,16] 2 (by decide +kernel)), True.intro⟩, (inherited_width [6,4,10,0,17] 2 (by decide +kernel)), True.intro⟩⟩⟩, (inherited_width [6,4,10,0,18] 2 (by decide +kernel)), ⟨⟨⟨⟨True.intro, (by decide +kernel), True.intro⟩, (inherited_width [6,4,10,5,2] 2 (by decide +kernel)), ⟨True.intro, (inherited_width [6,4,10,5,3] 2 (by decide +kernel)), True.intro⟩⟩, (inherited_width [6,4,10,5,6] 2 (by decide +kernel)), ⟨⟨True.intro, (inherited_width [6,4,10,5,7] 2 (by decide +kernel)), True.intro⟩, (inherited_width [6,4,10,5,8] 2 (by decide +kernel)), True.intro⟩⟩, (inherited_width [6,4,11,2,0] 0 (by decide +kernel)), ⟨⟨⟨True.intro, (inherited_width [6,4,11,2,1] 2 (by decide +kernel)), True.intro⟩, (inherited_width [6,4,11,2,5] 2 (by decide +kernel)), True.intro⟩, (inherited_width [6,4,11,2,6] 2 (by decide +kernel)), ⟨⟨True.intro, (by decide +kernel), True.intro⟩, (inherited_width [6,4,11,6,10] 2 (by decide +kernel)), True.intro⟩⟩⟩⟩⟩⟩, (inherited_width [6,4,11,6,11] 2 (by decide +kernel)), ⟨⟨⟨⟨⟨⟨⟨True.intro, (by decide +kernel), True.intro⟩, (inherited_width [6,4,11,6,15] 2 (by decide +kernel)), ⟨True.intro, (inherited_width [6,4,11,6,16] 2 (by decide +kernel)), True.intro⟩⟩, (by decide +kernel), ⟨⟨True.intro, (inherited_width [6,5,0,1,3] 2 (by decide +kernel)), True.intro⟩, (by decide +kernel), True.intro⟩⟩, (inherited_width [6,5,0,1,7] 2 (by decide +kernel)), ⟨⟨⟨True.intro, (inherited_width [6,5,0,1,8] 2 (by decide +kernel)), True.intro⟩, (by decide +kernel), ⟨True.intro, (inherited_width [6,5,0,5,13] 5 (by decide +kernel)), True.intro⟩⟩, (by decide +kernel), ⟨⟨True.intro, (inherited_width [6,5,0,5,17] 5 (by decide +kernel)), True.intro⟩, (inherited_width [6,5,0,5,18] 5 (by decide +kernel)), True.intro⟩⟩⟩, (by decide +kernel), ⟨⟨⟨⟨True.intro, (inherited_width [6,5,4,15,12] 5 (by decide +kernel)), True.intro⟩, (inherited_width [6,5,4,15,13] 5 (by decide +kernel)), ⟨True.intro, (by decide +kernel), True.intro⟩⟩, (inherited_width [6,5,4,15,17] 5 (by decide +kernel)), ⟨⟨True.intro, (inherited_width [6,8,2,4,17] 8 (by decide +kernel)), True.intro⟩, (inherited_width [6,8,2,4,18] 8 (by decide +kernel)), True.intro⟩⟩, (by decide +kernel), ⟨⟨⟨True.intro, (by decide +kernel), True.intro⟩, (by decide +kernel), True.intro⟩, (by decide +kernel), ⟨⟨True.intro, (by decide +kernel), True.intro⟩, (inherited_width [12,1,0,2,6] 3 (by decide +kernel)), True.intro⟩⟩⟩⟩, (inherited_width [12,1,0,2,7] 3 (by decide +kernel)), ⟨⟨⟨⟨⟨True.intro, (by decide +kernel), True.intro⟩, (inherited_width [12,1,0,2,15] 3 (by decide +kernel)), ⟨True.intro, (inherited_width [12,1,0,2,16] 3 (by decide +kernel)), True.intro⟩⟩, (by decide +kernel), ⟨⟨True.intro, (inherited_width [12,1,0,11,6] 3 (by decide +kernel)), True.intro⟩, (inherited_width [12,1,0,11,7] 3 (by decide +kernel)), True.intro⟩⟩, (by decide +kernel), ⟨⟨⟨True.intro, (inherited_width [12,1,0,11,15] 3 (by decide +kernel)), True.intro⟩, (inherited_width [12,1,0,11,16] 3 (by decide +kernel)), True.intro⟩, (by decide +kernel), ⟨⟨True.intro, (inherited_width [12,9,0,0,1] 0 (by decide +kernel)), True.intro⟩, (by decide +kernel), True.intro⟩⟩⟩, (inherited_width [12,9,0,0,3] 0 (by decide +kernel)), ⟨⟨⟨⟨True.intro, (inherited_width [12,9,0,0,4] 0 (by decide +kernel)), True.intro⟩, (inherited_width [12,9,0,0,10] 0 (by decide +kernel)), ⟨True.intro, (by decide +kernel), True.intro⟩⟩, (inherited_width [12,9,0,0,12] 0 (by decide +kernel)), ⟨⟨True.intro, (inherited_width [12,9,0,0,13] 0 (by decide +kernel)), True.intro⟩, (by decide +kernel), True.intro⟩⟩, (inherited_width [12,9,0,2,4] 3 (by decide +kernel)), ⟨⟨⟨True.intro, (by decide +kernel), True.intro⟩, (inherited_width [12,9,0,2,6] 3 (by decide +kernel)), True.intro⟩, (inherited_width [12,9,0,2,7] 3 (by decide +kernel)), ⟨⟨True.intro, (by decide +kernel), True.intro⟩, (inherited_width [12,9,0,2,13] 3 (by decide +kernel)), True.intro⟩⟩⟩⟩⟩, (by decide +kernel), ⟨⟨⟨⟨⟨⟨True.intro, (inherited_width [12,9,0,2,15] 3 (by decide +kernel)), True.intro⟩, (inherited_width [12,9,0,2,16] 3 (by decide +kernel)), ⟨True.intro, (by decide +kernel), True.intro⟩⟩, (inherited_width [12,9,0,11,4] 3 (by decide +kernel)), ⟨⟨True.intro, (by decide +kernel), True.intro⟩, (inherited_width [12,9,0,11,6] 3 (by decide +kernel)), True.intro⟩⟩, (inherited_width [12,9,0,11,7] 3 (by decide +kernel)), ⟨⟨⟨True.intro, (by decide +kernel), True.intro⟩, (inherited_width [12,9,0,11,13] 3 (by decide +kernel)), ⟨True.intro, (by decide +kernel), True.intro⟩⟩, (inherited_width [12,9,0,11,15] 3 (by decide +kernel)), ⟨⟨True.intro, (inherited_width [12,9,0,11,16] 3 (by decide +kernel)), True.intro⟩, (by decide +kernel), True.intro⟩⟩⟩, (inherited_width [12,9,2,5,1] 1 (by decide +kernel)), ⟨⟨⟨⟨True.intro, (by decide +kernel), True.intro⟩, (inherited_width [12,9,2,5,3] 3 (by decide +kernel)), ⟨True.intro, (inherited_width [12,9,2,5,10] 3 (by decide +kernel)), True.intro⟩⟩, (by decide +kernel), ⟨⟨True.intro, (inherited_width [12,9,2,5,12] 3 (by decide +kernel)), True.intro⟩, (by decide +kernel), True.intro⟩⟩, (inherited_width [12,9,2,14,1] 3 (by decide +kernel)), ⟨⟨⟨True.intro, (by decide +kernel), True.intro⟩, (inherited_width [12,9,2,14,3] 3 (by decide +kernel)), True.intro⟩, (by decide +kernel), ⟨⟨True.intro, (inherited_width [12,9,2,14,10] 3 (by decide +kernel)), True.intro⟩, (by decide +kernel), True.intro⟩⟩⟩⟩, (inherited_width [12,9,2,14,12] 3 (by decide +kernel)), ⟨⟨⟨⟨⟨True.intro, (by decide +kernel), True.intro⟩, (inherited_width [12,10,0,2,6] 3 (by decide +kernel)), ⟨True.intro, (inherited_width [12,10,0,2,7] 3 (by decide +kernel)), True.intro⟩⟩, (by decide +kernel), ⟨⟨True.intro, (inherited_width [12,10,0,2,15] 3 (by decide +kernel)), True.intro⟩, (inherited_width [12,10,0,2,16] 3 (by decide +kernel)), True.intro⟩⟩, (by decide +kernel), ⟨⟨⟨True.intro, (inherited_width [12,10,0,11,6] 6 (by decide +kernel)), True.intro⟩, (inherited_width [12,10,0,11,7] 6 (by decide +kernel)), True.intro⟩, (by decide +kernel), ⟨⟨True.intro, (inherited_width [12,10,0,11,15] 6 (by decide +kernel)), True.intro⟩, (inherited_width [12,10,0,11,16] 6 (by decide +kernel)), True.intro⟩⟩⟩, (by decide +kernel), ⟨⟨⟨⟨True.intro, (inherited_width [12,10,9,11,6] 6 (by decide +kernel)), True.intro⟩, (inherited_width [12,10,9,11,7] 6 (by decide +kernel)), ⟨True.intro, (by decide +kernel), True.intro⟩⟩, (inherited_width [12,10,9,11,15] 6 (by decide +kernel)), ⟨⟨True.intro, (inherited_width [12,10,9,11,16] 6 (by decide +kernel)), True.intro⟩, (inherited_width [12,16,4,9,14] 9 (by decide +kernel)), True.intro⟩⟩, (inherited_width [12,16,4,9,16] 9 (by decide +kernel)), ⟨⟨⟨True.intro, (inherited_width [12,16,4,9,18] 0 (by decide +kernel)), True.intro⟩, (by decide +kernel), True.intro⟩, (by decide +kernel), ⟨⟨True.intro, (by decide +kernel), True.intro⟩, (by decide +kernel), True.intro⟩⟩⟩⟩⟩⟩⟩

theorem checked_initials :
    finiteHRoots.all (checkInitial rankTree 7) = true := by
  decide +kernel

theorem lookup_five_roots :
    lookup rankTree [3,4,1,2,4] = some 7 ∧
      lookup rankTree [15,11,0,4,5] = some 3 ∧
      lookup rankTree [15,11,0,4,14] = some 3 ∧
      lookup rankTree [15,11,0,13,5] = some 3 ∧
      lookup rankTree [15,11,0,13,14] = some 3 := by
  decide +kernel

private theorem rank_age_conflict (t r : Nat)
    (ht : 8 ≤ t) (hr : r ≤ 7) (htr : t ≤ r) : False := by
  omega

/-- At age at least eight, the supplied canonical row of every positive-seed
orbit avoids these five saved H prefixes. No prefix occurrence is asserted. -/
theorem numeric_after_eight_no_five_h_roots
    (n t : Nat) (hn : 0 < n) (ht : 8 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hL : 5 ≤ L) :
    ¬ (wordPrefix (columnSum d L) 5 ∈ finiteHRoots) := by
  intro hbad
  have hc := (List.all_eq_true.mp checked_initials)
    (wordPrefix (columnSum d L) 5) hbad
  obtain ⟨r,hr,hr7⟩ := checkInitial_sound hc
  have htime :=
    P196.Direct196Nongrowth.EarlierFiveAncestryCuts.numeric_time_le_rank
      rankTree checked_rows checked_widths n hn t d L r hd hL hr
  exact rank_age_conflict t r ht hr7 htime

end P196.Direct196Nongrowth.HFiveFiniteRankCertificate
