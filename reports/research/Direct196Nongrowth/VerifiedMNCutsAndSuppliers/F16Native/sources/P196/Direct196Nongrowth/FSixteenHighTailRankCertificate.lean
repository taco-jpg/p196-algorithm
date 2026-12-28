import P196.Agent104P620Witness.FastInverse
import P196.Direct196Nongrowth.EarlierFiveAncestryCuts

/-!
Saved F-prefix certificate. The 134 nodes and their ranks are copied from
projection d152f073e7270cb399564829bfe82895c694a756 of the existing saved
4096-row computation. No new predecessor enumeration or rank propagation
was performed to construct this source.

The private checks use the exact fast inverse. The existing membership
equivalence and complete-enumeration transport connect them to the original
prefix relation. The actual age theorem reuses the existing five-column
width and canonical-history transport. This new module is source-only and
has not been compiled or admitted.
-/
namespace P196.Direct196Nongrowth.FSixteenHighTailRankCertificate
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open SevenColumnProjection SevenColumn.Certificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def rankTree : RankTree :=
  (RankTree.node 3289471 [6,4,11,2,1] 2
  (RankTree.node 2882636 [3,2,5,2,13] 1
  (RankTree.node 2683524 [1,11,4,11,2] 0
  (RankTree.node 2682616 [1,11,2,1,6] 0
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
  (RankTree.node 2682595 [1,11,2,0,4] 0
  (RankTree.node 2682594 [1,11,2,0,3] 0
  RankTree.empty
  RankTree.empty)
  (RankTree.node 2682615 [1,11,2,1,5] 0
  RankTree.empty
  RankTree.empty)))
  (RankTree.node 2682717 [1,11,2,6,12] 0
  (RankTree.node 2682696 [1,11,2,5,10] 0
  (RankTree.node 2682617 [1,11,2,1,7] 0
  RankTree.empty
  RankTree.empty)
  (RankTree.node 2682697 [1,11,2,5,11] 0
  RankTree.empty
  RankTree.empty))
  (RankTree.node 2683503 [1,11,4,10,0] 0
  (RankTree.node 2682718 [1,11,2,6,13] 0
  RankTree.empty
  RankTree.empty)
  (RankTree.node 2683504 [1,11,4,10,1] 0
  RankTree.empty
  RankTree.empty))))
  (RankTree.node 2868876 [3,0,5,0,9] 1
  (RankTree.node 2683934 [1,11,5,13,13] 0
  (RankTree.node 2683531 [1,11,4,11,9] 0
  (RankTree.node 2683526 [1,11,4,11,4] 0
  (RankTree.node 2683525 [1,11,4,11,3] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 2683933 [1,11,5,13,12] 0
  RankTree.empty
  RankTree.empty))
  (RankTree.node 2868873 [3,0,5,0,6] 1
  (RankTree.node 2688751 [1,12,0,1,4] 0
  RankTree.empty
  RankTree.empty)
  (RankTree.node 2868875 [3,0,5,0,8] 1
  RankTree.empty
  RankTree.empty)))
  (RankTree.node 2882591 [3,2,5,0,6] 1
  (RankTree.node 2868918 [3,0,5,2,13] 1
  (RankTree.node 2868916 [3,0,5,2,11] 1
  RankTree.empty
  RankTree.empty)
  (RankTree.node 2868919 [3,0,5,2,14] 1
  RankTree.empty
  RankTree.empty))
  (RankTree.node 2882594 [3,2,5,0,9] 1
  (RankTree.node 2882593 [3,2,5,0,8] 1
  RankTree.empty
  RankTree.empty)
  (RankTree.node 2882634 [3,2,5,2,11] 1
  RankTree.empty
  RankTree.empty)))))
  (RankTree.node 3261648 [6,0,10,0,13] 2
  (RankTree.node 2884394 [3,2,10,0,4] 1
  (RankTree.node 2882837 [3,2,5,13,5] 1
  (RankTree.node 2882796 [3,2,5,11,2] 1
  (RankTree.node 2882794 [3,2,5,11,0] 1
  (RankTree.node 2882637 [3,2,5,2,14] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 2882836 [3,2,5,13,4] 1
  RankTree.empty
  RankTree.empty))
  (RankTree.node 2884391 [3,2,10,0,1] 1
  (RankTree.node 2882839 [3,2,5,13,7] 1
  RankTree.empty
  RankTree.empty)
  (RankTree.node 2884393 [3,2,10,0,3] 1
  RankTree.empty
  RankTree.empty)))
  (RankTree.node 2885251 [3,2,12,7,6] 4
  (RankTree.node 2884436 [3,2,10,2,8] 4
  (RankTree.node 2884434 [3,2,10,2,6] 4
  RankTree.empty
  RankTree.empty)
  (RankTree.node 2884437 [3,2,10,2,9] 4
  RankTree.empty
  RankTree.empty))
  (RankTree.node 2894905 [3,4,1,2,8] 7
  (RankTree.node 2885253 [3,2,12,7,8] 4
  RankTree.empty
  RankTree.empty)
  (RankTree.node 2894906 [3,4,1,2,9] 7
  RankTree.empty
  RankTree.empty))))
  (RankTree.node 3289088 [6,4,10,0,17] 2
  (RankTree.node 3261738 [6,0,10,5,8] 2
  (RankTree.node 3261733 [6,0,10,5,3] 2
  (RankTree.node 3261653 [6,0,10,0,18] 2
  (RankTree.node 3261652 [6,0,10,0,17] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 3261737 [6,0,10,5,7] 2
  RankTree.empty
  RankTree.empty))
  (RankTree.node 3289084 [6,4,10,0,13] 2
  (RankTree.node 3289083 [6,4,10,0,12] 2
  RankTree.empty
  RankTree.empty)
  (RankTree.node 3289087 [6,4,10,0,16] 2
  RankTree.empty
  RankTree.empty)))
  (RankTree.node 3289172 [6,4,10,5,6] 2
  (RankTree.node 3289168 [6,4,10,5,2] 2
  (RankTree.node 3289089 [6,4,10,0,18] 2
  RankTree.empty
  RankTree.empty)
  (RankTree.node 3289169 [6,4,10,5,3] 2
  RankTree.empty
  RankTree.empty))
  (RankTree.node 3289174 [6,4,10,5,8] 2
  (RankTree.node 3289173 [6,4,10,5,7] 2
  RankTree.empty
  RankTree.empty)
  (RankTree.node 3289470 [6,4,11,2,0] 0
  RankTree.empty
  RankTree.empty))))))
  (RankTree.node 4101727 [12,9,0,2,7] 3
  (RankTree.node 3313713 [6,8,2,4,18] 8
  (RankTree.node 3292347 [6,5,0,1,8] 2
  (RankTree.node 3289561 [6,4,11,6,15] 2
  (RankTree.node 3289556 [6,4,11,6,10] 2
  (RankTree.node 3289476 [6,4,11,2,6] 2
  (RankTree.node 3289475 [6,4,11,2,5] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 3289557 [6,4,11,6,11] 2
  RankTree.empty
  RankTree.empty))
  (RankTree.node 3292342 [6,5,0,1,3] 2
  (RankTree.node 3289562 [6,4,11,6,16] 2
  RankTree.empty
  RankTree.empty)
  (RankTree.node 3292346 [6,5,0,1,7] 2
  RankTree.empty
  RankTree.empty)))
  (RankTree.node 3294061 [6,5,4,15,12] 5
  (RankTree.node 3292432 [6,5,0,5,17] 5
  (RankTree.node 3292428 [6,5,0,5,13] 5
  RankTree.empty
  RankTree.empty)
  (RankTree.node 3292433 [6,5,0,5,18] 5
  RankTree.empty
  RankTree.empty))
  (RankTree.node 3294066 [6,5,4,15,17] 5
  (RankTree.node 3294062 [6,5,4,15,13] 5
  RankTree.empty
  RankTree.empty)
  (RankTree.node 3313712 [6,8,2,4,17] 8
  RankTree.empty
  RankTree.empty))))
  (RankTree.node 4101683 [12,9,0,0,1] 0
  (RankTree.node 4047025 [12,1,0,11,6] 3
  (RankTree.node 4046863 [12,1,0,2,15] 3
  (RankTree.node 4046855 [12,1,0,2,7] 3
  (RankTree.node 4046854 [12,1,0,2,6] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 4046864 [12,1,0,2,16] 3
  RankTree.empty
  RankTree.empty))
  (RankTree.node 4047034 [12,1,0,11,15] 3
  (RankTree.node 4047026 [12,1,0,11,7] 3
  RankTree.empty
  RankTree.empty)
  (RankTree.node 4047035 [12,1,0,11,16] 3
  RankTree.empty
  RankTree.empty)))
  (RankTree.node 4101694 [12,9,0,0,12] 0
  (RankTree.node 4101686 [12,9,0,0,4] 0
  (RankTree.node 4101685 [12,9,0,0,3] 0
  RankTree.empty
  RankTree.empty)
  (RankTree.node 4101692 [12,9,0,0,10] 0
  RankTree.empty
  RankTree.empty))
  (RankTree.node 4101724 [12,9,0,2,4] 3
  (RankTree.node 4101695 [12,9,0,0,13] 0
  RankTree.empty
  RankTree.empty)
  (RankTree.node 4101726 [12,9,0,2,6] 3
  RankTree.empty
  RankTree.empty)))))
  (RankTree.node 4102682 [12,9,2,14,12] 3
  (RankTree.node 4101907 [12,9,0,11,16] 3
  (RankTree.node 4101897 [12,9,0,11,6] 3
  (RankTree.node 4101736 [12,9,0,2,16] 3
  (RankTree.node 4101735 [12,9,0,2,15] 3
  (RankTree.node 4101733 [12,9,0,2,13] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 4101895 [12,9,0,11,4] 3
  RankTree.empty
  RankTree.empty))
  (RankTree.node 4101904 [12,9,0,11,13] 3
  (RankTree.node 4101898 [12,9,0,11,7] 3
  RankTree.empty
  RankTree.empty)
  (RankTree.node 4101906 [12,9,0,11,15] 3
  RankTree.empty
  RankTree.empty)))
  (RankTree.node 4102511 [12,9,2,5,12] 3
  (RankTree.node 4102502 [12,9,2,5,3] 3
  (RankTree.node 4102500 [12,9,2,5,1] 1
  RankTree.empty
  RankTree.empty)
  (RankTree.node 4102509 [12,9,2,5,10] 3
  RankTree.empty
  RankTree.empty))
  (RankTree.node 4102673 [12,9,2,14,3] 3
  (RankTree.node 4102671 [12,9,2,14,1] 3
  RankTree.empty
  RankTree.empty)
  (RankTree.node 4102680 [12,9,2,14,10] 3
  RankTree.empty
  RankTree.empty))))
  (RankTree.node 4108766 [12,10,0,11,16] 6
  (RankTree.node 4108595 [12,10,0,2,16] 3
  (RankTree.node 4108586 [12,10,0,2,7] 3
  (RankTree.node 4108585 [12,10,0,2,6] 3
  RankTree.empty
  RankTree.empty)
  (RankTree.node 4108594 [12,10,0,2,15] 3
  RankTree.empty
  RankTree.empty))
  (RankTree.node 4108757 [12,10,0,11,7] 6
  (RankTree.node 4108756 [12,10,0,11,6] 6
  RankTree.empty
  RankTree.empty)
  (RankTree.node 4108765 [12,10,0,11,15] 6
  RankTree.empty
  RankTree.empty)))
  (RankTree.node 4112015 [12,10,9,11,16] 6
  (RankTree.node 4112006 [12,10,9,11,7] 6
  (RankTree.node 4112005 [12,10,9,11,6] 6
  RankTree.empty
  RankTree.empty)
  (RankTree.node 4112014 [12,10,9,11,15] 6
  RankTree.empty
  RankTree.empty))
  (RankTree.node 4151326 [12,16,4,9,16] 9
  (RankTree.node 4151324 [12,16,4,9,14] 9
  RankTree.empty
  RankTree.empty)
  (RankTree.node 4151328 [12,16,4,9,18] 0
  RankTree.empty
  RankTree.empty)))))))

def highTailRoots : List Word :=
  [[12,16,4,9,18], [12,16,4,9,14], [12,16,4,9,16]]

private theorem fast_row_000 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,10,2,0,3] 0 = true := by
  decide +kernel

private theorem fast_row_001 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,10,2,0,4] 0 = true := by
  decide +kernel

private theorem fast_row_002 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,10,2,1,5] 0 = true := by
  decide +kernel

private theorem fast_row_003 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,10,2,1,6] 0 = true := by
  decide +kernel

private theorem fast_row_004 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,10,2,1,7] 0 = true := by
  decide +kernel

private theorem fast_row_005 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,11,2,0,3] 0 = true := by
  decide +kernel

private theorem fast_row_006 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,11,2,0,4] 0 = true := by
  decide +kernel

private theorem fast_row_007 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,11,2,1,5] 0 = true := by
  decide +kernel

private theorem fast_row_008 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,11,2,1,6] 0 = true := by
  decide +kernel

private theorem fast_row_009 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,11,2,1,7] 0 = true := by
  decide +kernel

private theorem fast_row_010 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,11,2,5,10] 0 = true := by
  decide +kernel

private theorem fast_row_011 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,11,2,5,11] 0 = true := by
  decide +kernel

private theorem fast_row_012 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,11,2,6,12] 0 = true := by
  decide +kernel

private theorem fast_row_013 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,11,2,6,13] 0 = true := by
  decide +kernel

private theorem fast_row_014 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,11,4,10,0] 0 = true := by
  decide +kernel

private theorem fast_row_015 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,11,4,10,1] 0 = true := by
  decide +kernel

private theorem fast_row_016 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,11,4,11,2] 0 = true := by
  decide +kernel

private theorem fast_row_017 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,11,4,11,3] 0 = true := by
  decide +kernel

private theorem fast_row_018 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,11,4,11,4] 0 = true := by
  decide +kernel

private theorem fast_row_019 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,11,4,11,9] 0 = true := by
  decide +kernel

private theorem fast_row_020 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,11,5,13,12] 0 = true := by
  decide +kernel

private theorem fast_row_021 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,11,5,13,13] 0 = true := by
  decide +kernel

private theorem fast_row_022 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [1,12,0,1,4] 0 = true := by
  decide +kernel

private theorem fast_row_023 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,0,5,0,6] 1 = true := by
  decide +kernel

private theorem fast_row_024 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,0,5,0,8] 1 = true := by
  decide +kernel

private theorem fast_row_025 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,0,5,0,9] 1 = true := by
  decide +kernel

private theorem fast_row_026 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,0,5,2,11] 1 = true := by
  decide +kernel

private theorem fast_row_027 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,0,5,2,13] 1 = true := by
  decide +kernel

private theorem fast_row_028 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,0,5,2,14] 1 = true := by
  decide +kernel

private theorem fast_row_029 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,2,5,0,6] 1 = true := by
  decide +kernel

private theorem fast_row_030 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,2,5,0,8] 1 = true := by
  decide +kernel

private theorem fast_row_031 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,2,5,0,9] 1 = true := by
  decide +kernel

private theorem fast_row_032 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,2,5,2,11] 1 = true := by
  decide +kernel

private theorem fast_row_033 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,2,5,2,13] 1 = true := by
  decide +kernel

private theorem fast_row_034 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,2,5,2,14] 1 = true := by
  decide +kernel

private theorem fast_row_035 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,2,5,11,0] 1 = true := by
  decide +kernel

private theorem fast_row_036 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,2,5,11,2] 1 = true := by
  decide +kernel

private theorem fast_row_037 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,2,5,13,4] 1 = true := by
  decide +kernel

private theorem fast_row_038 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,2,5,13,5] 1 = true := by
  decide +kernel

private theorem fast_row_039 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,2,5,13,7] 1 = true := by
  decide +kernel

private theorem fast_row_040 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,2,10,0,1] 1 = true := by
  decide +kernel

private theorem fast_row_041 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,2,10,0,3] 1 = true := by
  decide +kernel

private theorem fast_row_042 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,2,10,0,4] 1 = true := by
  decide +kernel

private theorem fast_row_043 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,2,10,2,6] 4 = true := by
  decide +kernel

private theorem fast_row_044 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,2,10,2,8] 4 = true := by
  decide +kernel

private theorem fast_row_045 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,2,10,2,9] 4 = true := by
  decide +kernel

private theorem fast_row_046 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,2,12,7,6] 4 = true := by
  decide +kernel

private theorem fast_row_047 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,2,12,7,8] 4 = true := by
  decide +kernel

private theorem fast_row_048 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,4,1,2,8] 7 = true := by
  decide +kernel

private theorem fast_row_049 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [3,4,1,2,9] 7 = true := by
  decide +kernel

private theorem fast_row_050 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,0,10,0,13] 2 = true := by
  decide +kernel

private theorem fast_row_051 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,0,10,0,17] 2 = true := by
  decide +kernel

private theorem fast_row_052 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,0,10,0,18] 2 = true := by
  decide +kernel

private theorem fast_row_053 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,0,10,5,3] 2 = true := by
  decide +kernel

private theorem fast_row_054 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,0,10,5,7] 2 = true := by
  decide +kernel

private theorem fast_row_055 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,0,10,5,8] 2 = true := by
  decide +kernel

private theorem fast_row_056 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,4,10,0,12] 2 = true := by
  decide +kernel

private theorem fast_row_057 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,4,10,0,13] 2 = true := by
  decide +kernel

private theorem fast_row_058 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,4,10,0,16] 2 = true := by
  decide +kernel

private theorem fast_row_059 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,4,10,0,17] 2 = true := by
  decide +kernel

private theorem fast_row_060 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,4,10,0,18] 2 = true := by
  decide +kernel

private theorem fast_row_061 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,4,10,5,2] 2 = true := by
  decide +kernel

private theorem fast_row_062 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,4,10,5,3] 2 = true := by
  decide +kernel

private theorem fast_row_063 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,4,10,5,6] 2 = true := by
  decide +kernel

private theorem fast_row_064 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,4,10,5,7] 2 = true := by
  decide +kernel

private theorem fast_row_065 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,4,10,5,8] 2 = true := by
  decide +kernel

private theorem fast_row_066 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,4,11,2,0] 0 = true := by
  decide +kernel

private theorem fast_row_067 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,4,11,2,1] 2 = true := by
  decide +kernel

private theorem fast_row_068 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,4,11,2,5] 2 = true := by
  decide +kernel

private theorem fast_row_069 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,4,11,2,6] 2 = true := by
  decide +kernel

private theorem fast_row_070 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,4,11,6,10] 2 = true := by
  decide +kernel

private theorem fast_row_071 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,4,11,6,11] 2 = true := by
  decide +kernel

private theorem fast_row_072 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,4,11,6,15] 2 = true := by
  decide +kernel

private theorem fast_row_073 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,4,11,6,16] 2 = true := by
  decide +kernel

private theorem fast_row_074 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,5,0,1,3] 2 = true := by
  decide +kernel

private theorem fast_row_075 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,5,0,1,7] 2 = true := by
  decide +kernel

private theorem fast_row_076 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,5,0,1,8] 2 = true := by
  decide +kernel

private theorem fast_row_077 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,5,0,5,13] 5 = true := by
  decide +kernel

private theorem fast_row_078 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,5,0,5,17] 5 = true := by
  decide +kernel

private theorem fast_row_079 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,5,0,5,18] 5 = true := by
  decide +kernel

private theorem fast_row_080 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,5,4,15,12] 5 = true := by
  decide +kernel

private theorem fast_row_081 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,5,4,15,13] 5 = true := by
  decide +kernel

private theorem fast_row_082 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,5,4,15,17] 5 = true := by
  decide +kernel

private theorem fast_row_083 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,8,2,4,17] 8 = true := by
  decide +kernel

private theorem fast_row_084 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [6,8,2,4,18] 8 = true := by
  decide +kernel

private theorem fast_row_085 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,1,0,2,6] 3 = true := by
  decide +kernel

private theorem fast_row_086 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,1,0,2,7] 3 = true := by
  decide +kernel

private theorem fast_row_087 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,1,0,2,15] 3 = true := by
  decide +kernel

private theorem fast_row_088 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,1,0,2,16] 3 = true := by
  decide +kernel

private theorem fast_row_089 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,1,0,11,6] 3 = true := by
  decide +kernel

private theorem fast_row_090 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,1,0,11,7] 3 = true := by
  decide +kernel

private theorem fast_row_091 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,1,0,11,15] 3 = true := by
  decide +kernel

private theorem fast_row_092 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,1,0,11,16] 3 = true := by
  decide +kernel

private theorem fast_row_093 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,9,0,0,1] 0 = true := by
  decide +kernel

private theorem fast_row_094 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,9,0,0,3] 0 = true := by
  decide +kernel

private theorem fast_row_095 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,9,0,0,4] 0 = true := by
  decide +kernel

private theorem fast_row_096 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,9,0,0,10] 0 = true := by
  decide +kernel

private theorem fast_row_097 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,9,0,0,12] 0 = true := by
  decide +kernel

private theorem fast_row_098 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,9,0,0,13] 0 = true := by
  decide +kernel

private theorem fast_row_099 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,9,0,2,4] 3 = true := by
  decide +kernel

private theorem fast_row_100 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,9,0,2,6] 3 = true := by
  decide +kernel

private theorem fast_row_101 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,9,0,2,7] 3 = true := by
  decide +kernel

private theorem fast_row_102 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,9,0,2,13] 3 = true := by
  decide +kernel

private theorem fast_row_103 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,9,0,2,15] 3 = true := by
  decide +kernel

private theorem fast_row_104 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,9,0,2,16] 3 = true := by
  decide +kernel

private theorem fast_row_105 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,9,0,11,4] 3 = true := by
  decide +kernel

private theorem fast_row_106 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,9,0,11,6] 3 = true := by
  decide +kernel

private theorem fast_row_107 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,9,0,11,7] 3 = true := by
  decide +kernel

private theorem fast_row_108 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,9,0,11,13] 3 = true := by
  decide +kernel

private theorem fast_row_109 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,9,0,11,15] 3 = true := by
  decide +kernel

private theorem fast_row_110 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,9,0,11,16] 3 = true := by
  decide +kernel

private theorem fast_row_111 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,9,2,5,1] 1 = true := by
  decide +kernel

private theorem fast_row_112 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,9,2,5,3] 3 = true := by
  decide +kernel

private theorem fast_row_113 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,9,2,5,10] 3 = true := by
  decide +kernel

private theorem fast_row_114 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,9,2,5,12] 3 = true := by
  decide +kernel

private theorem fast_row_115 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,9,2,14,1] 3 = true := by
  decide +kernel

private theorem fast_row_116 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,9,2,14,3] 3 = true := by
  decide +kernel

private theorem fast_row_117 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,9,2,14,10] 3 = true := by
  decide +kernel

private theorem fast_row_118 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,9,2,14,12] 3 = true := by
  decide +kernel

private theorem fast_row_119 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,10,0,2,6] 3 = true := by
  decide +kernel

private theorem fast_row_120 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,10,0,2,7] 3 = true := by
  decide +kernel

private theorem fast_row_121 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,10,0,2,15] 3 = true := by
  decide +kernel

private theorem fast_row_122 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,10,0,2,16] 3 = true := by
  decide +kernel

private theorem fast_row_123 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,10,0,11,6] 6 = true := by
  decide +kernel

private theorem fast_row_124 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,10,0,11,7] 6 = true := by
  decide +kernel

private theorem fast_row_125 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,10,0,11,15] 6 = true := by
  decide +kernel

private theorem fast_row_126 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,10,0,11,16] 6 = true := by
  decide +kernel

private theorem fast_row_127 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,10,9,11,6] 6 = true := by
  decide +kernel

private theorem fast_row_128 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,10,9,11,7] 6 = true := by
  decide +kernel

private theorem fast_row_129 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,10,9,11,15] 6 = true := by
  decide +kernel

private theorem fast_row_130 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,10,9,11,16] 6 = true := by
  decide +kernel

private theorem fast_row_131 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,16,4,9,14] 9 = true := by
  decide +kernel

private theorem fast_row_132 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,16,4,9,16] 9 = true := by
  decide +kernel

private theorem fast_row_133 :
    checkRow rankTree SevenColumn.fastPrefixPredecessors [12,16,4,9,18] 0 = true := by
  decide +kernel

theorem checked_fast_rows :
    CheckedRows rankTree SevenColumn.fastPrefixPredecessors := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨True.intro, fast_row_000, True.intro⟩, fast_row_001, True.intro⟩, fast_row_002, ⟨True.intro, fast_row_003, True.intro⟩⟩, fast_row_004, ⟨⟨True.intro, fast_row_005, True.intro⟩, fast_row_006, ⟨True.intro, fast_row_007, True.intro⟩⟩⟩, fast_row_008, ⟨⟨⟨True.intro, fast_row_009, True.intro⟩, fast_row_010, ⟨True.intro, fast_row_011, True.intro⟩⟩, fast_row_012, ⟨⟨True.intro, fast_row_013, True.intro⟩, fast_row_014, ⟨True.intro, fast_row_015, True.intro⟩⟩⟩⟩, fast_row_016, ⟨⟨⟨⟨⟨True.intro, fast_row_017, True.intro⟩, fast_row_018, True.intro⟩, fast_row_019, ⟨True.intro, fast_row_020, True.intro⟩⟩, fast_row_021, ⟨⟨True.intro, fast_row_022, True.intro⟩, fast_row_023, ⟨True.intro, fast_row_024, True.intro⟩⟩⟩, fast_row_025, ⟨⟨⟨True.intro, fast_row_026, True.intro⟩, fast_row_027, ⟨True.intro, fast_row_028, True.intro⟩⟩, fast_row_029, ⟨⟨True.intro, fast_row_030, True.intro⟩, fast_row_031, ⟨True.intro, fast_row_032, True.intro⟩⟩⟩⟩⟩, fast_row_033, ⟨⟨⟨⟨⟨⟨True.intro, fast_row_034, True.intro⟩, fast_row_035, True.intro⟩, fast_row_036, ⟨True.intro, fast_row_037, True.intro⟩⟩, fast_row_038, ⟨⟨True.intro, fast_row_039, True.intro⟩, fast_row_040, ⟨True.intro, fast_row_041, True.intro⟩⟩⟩, fast_row_042, ⟨⟨⟨True.intro, fast_row_043, True.intro⟩, fast_row_044, ⟨True.intro, fast_row_045, True.intro⟩⟩, fast_row_046, ⟨⟨True.intro, fast_row_047, True.intro⟩, fast_row_048, ⟨True.intro, fast_row_049, True.intro⟩⟩⟩⟩, fast_row_050, ⟨⟨⟨⟨⟨True.intro, fast_row_051, True.intro⟩, fast_row_052, True.intro⟩, fast_row_053, ⟨True.intro, fast_row_054, True.intro⟩⟩, fast_row_055, ⟨⟨True.intro, fast_row_056, True.intro⟩, fast_row_057, ⟨True.intro, fast_row_058, True.intro⟩⟩⟩, fast_row_059, ⟨⟨⟨True.intro, fast_row_060, True.intro⟩, fast_row_061, ⟨True.intro, fast_row_062, True.intro⟩⟩, fast_row_063, ⟨⟨True.intro, fast_row_064, True.intro⟩, fast_row_065, ⟨True.intro, fast_row_066, True.intro⟩⟩⟩⟩⟩⟩, fast_row_067, ⟨⟨⟨⟨⟨⟨⟨True.intro, fast_row_068, True.intro⟩, fast_row_069, True.intro⟩, fast_row_070, ⟨True.intro, fast_row_071, True.intro⟩⟩, fast_row_072, ⟨⟨True.intro, fast_row_073, True.intro⟩, fast_row_074, ⟨True.intro, fast_row_075, True.intro⟩⟩⟩, fast_row_076, ⟨⟨⟨True.intro, fast_row_077, True.intro⟩, fast_row_078, ⟨True.intro, fast_row_079, True.intro⟩⟩, fast_row_080, ⟨⟨True.intro, fast_row_081, True.intro⟩, fast_row_082, ⟨True.intro, fast_row_083, True.intro⟩⟩⟩⟩, fast_row_084, ⟨⟨⟨⟨⟨True.intro, fast_row_085, True.intro⟩, fast_row_086, True.intro⟩, fast_row_087, ⟨True.intro, fast_row_088, True.intro⟩⟩, fast_row_089, ⟨⟨True.intro, fast_row_090, True.intro⟩, fast_row_091, ⟨True.intro, fast_row_092, True.intro⟩⟩⟩, fast_row_093, ⟨⟨⟨True.intro, fast_row_094, True.intro⟩, fast_row_095, ⟨True.intro, fast_row_096, True.intro⟩⟩, fast_row_097, ⟨⟨True.intro, fast_row_098, True.intro⟩, fast_row_099, ⟨True.intro, fast_row_100, True.intro⟩⟩⟩⟩⟩, fast_row_101, ⟨⟨⟨⟨⟨⟨True.intro, fast_row_102, True.intro⟩, fast_row_103, True.intro⟩, fast_row_104, ⟨True.intro, fast_row_105, True.intro⟩⟩, fast_row_106, ⟨⟨True.intro, fast_row_107, True.intro⟩, fast_row_108, ⟨True.intro, fast_row_109, True.intro⟩⟩⟩, fast_row_110, ⟨⟨⟨True.intro, fast_row_111, True.intro⟩, fast_row_112, ⟨True.intro, fast_row_113, True.intro⟩⟩, fast_row_114, ⟨⟨True.intro, fast_row_115, True.intro⟩, fast_row_116, ⟨True.intro, fast_row_117, True.intro⟩⟩⟩⟩, fast_row_118, ⟨⟨⟨⟨True.intro, fast_row_119, True.intro⟩, fast_row_120, ⟨True.intro, fast_row_121, True.intro⟩⟩, fast_row_122, ⟨⟨True.intro, fast_row_123, True.intro⟩, fast_row_124, ⟨True.intro, fast_row_125, True.intro⟩⟩⟩, fast_row_126, ⟨⟨⟨True.intro, fast_row_127, True.intro⟩, fast_row_128, ⟨True.intro, fast_row_129, True.intro⟩⟩, fast_row_130, ⟨⟨True.intro, fast_row_131, True.intro⟩, fast_row_132, ⟨True.intro, fast_row_133, True.intro⟩⟩⟩⟩⟩⟩⟩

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

theorem checked_initials :
    highTailRoots.all (checkInitial rankTree 9) = true := by
  decide

theorem lookup_tail_eighteen :
    lookup rankTree [12,16,4,9,18] = some 0 := by
  decide

theorem lookup_tail_fourteen :
    lookup rankTree [12,16,4,9,14] = some 9 := by
  decide

theorem lookup_tail_sixteen :
    lookup rankTree [12,16,4,9,16] = some 9 := by
  decide

private theorem rank_age_conflict (t r : Nat)
    (ht : 10 ≤ t) (hr : r ≤ 9) (htr : t ≤ r) : False := by
  omega

/-- Every positive-seed actual row at age at least ten avoids all three
saved F1=16 high-tail prefixes. No assertion is made about the tail-nine
prefix or about occurrence of the surrounding actual196 branch. -/
theorem numeric_after_ten_no_high_tail (n t : Nat) (hn : 0 < n) (ht : 10 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hL : 5 ≤ L) :
    ¬ (wordPrefix (columnSum d L) 5 ∈ highTailRoots) := by
  intro hbad
  have hc := (List.all_eq_true.mp checked_initials)
    (wordPrefix (columnSum d L) 5) hbad
  obtain ⟨r, hr, hr9⟩ := checkInitial_sound hc
  have htime :=
    P196.Direct196Nongrowth.EarlierFiveAncestryCuts.numeric_time_le_rank
      rankTree checked_rows checked_widths n hn t d L r hd hL hr
  exact rank_age_conflict t r ht hr9 htime

end P196.Direct196Nongrowth.FSixteenHighTailRankCertificate
