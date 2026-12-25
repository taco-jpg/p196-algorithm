import P196.Direct196Nongrowth.EarlierFiveAncestryCuts

/-!
Ten exclusions from217 new disjoint saved e3b/eea predecessor rows.
Maximum rank11 gives positive-seed age>=12 exclusion via the accepted generic
rank transport. No unconditional actual196-time endpoint is asserted here.
-/
namespace P196.Direct196Nongrowth.ElevenLowThirdRankCuts
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private abbrev shortWidthConflict := EarlierFiveAncestryCuts.shortWidthConflict

def rankTree : RankTree :=
  (RankTree.node 3358694 [6,14,12,16,7] 2
  (RankTree.node 2742870 [2,0,16,18,11] 1
  (RankTree.node 2729456 [1,17,17,15,11] 0
  (RankTree.node 2609474 [1,0,8,8,14] 0
  (RankTree.node 2609277 [1,0,7,17,7] 0
  (RankTree.node 2608454 [1,0,5,12,1] 0
  (RankTree.node 2608452 [1,0,5,11,18] 0
  (RankTree.node 2608407 [1,0,5,9,11] 0
  RankTree.empty
  RankTree.empty)
  (RankTree.node 2608453 [1,0,5,12,0] 0
  RankTree.empty
  RankTree.empty))
  (RankTree.node 2608502 [1,0,5,14,11] 0
  (RankTree.node 2608501 [1,0,5,14,10] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 2609293 [1,0,7,18,4] 0
  (RankTree.node 2609289 [1,0,7,18,0] 0
  (RankTree.node 2609278 [1,0,7,17,8] 0
  RankTree.empty
  RankTree.empty)
  (RankTree.node 2609290 [1,0,7,18,1] 0
  RankTree.empty
  RankTree.empty))
  (RankTree.node 2609473 [1,0,8,8,13] 0
  (RankTree.node 2609298 [1,0,7,18,9] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))
  (RankTree.node 2691564 [1,12,7,16,5] 0
  (RankTree.node 2691543 [1,12,7,15,3] 0
  (RankTree.node 2691541 [1,12,7,15,1] 0
  (RankTree.node 2609484 [1,0,8,9,5] 0
  RankTree.empty
  RankTree.empty)
  (RankTree.node 2691542 [1,12,7,15,2] 0
  RankTree.empty
  RankTree.empty))
  (RankTree.node 2691549 [1,12,7,15,9] 0
  (RankTree.node 2691544 [1,12,7,15,4] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 2700176 [1,13,12,13,10] 0
  (RankTree.node 2700154 [1,13,12,12,7] 0
  (RankTree.node 2691565 [1,12,7,16,6] 0
  RankTree.empty
  RankTree.empty)
  (RankTree.node 2700155 [1,13,12,12,8] 0
  RankTree.empty
  RankTree.empty))
  (RankTree.node 2729455 [1,17,17,15,10] 0
  (RankTree.node 2700177 [1,13,12,13,11] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty))))
  (RankTree.node 2740787 [2,0,11,3,18] 1
  (RankTree.node 2733398 [1,18,9,14,1] 0
  (RankTree.node 2733376 [1,18,9,12,17] 0
  (RankTree.node 2729467 [1,17,17,16,3] 0
  (RankTree.node 2729465 [1,17,17,16,1] 0
  RankTree.empty
  RankTree.empty)
  (RankTree.node 2732555 [1,18,7,7,13] 0
  RankTree.empty
  RankTree.empty))
  (RankTree.node 2733397 [1,18,9,14,0] 0
  (RankTree.node 2733377 [1,18,9,12,18] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 2733806 [1,18,10,16,10] 0
  (RankTree.node 2733784 [1,18,10,15,7] 0
  (RankTree.node 2733783 [1,18,10,15,6] 0
  RankTree.empty
  RankTree.empty)
  (RankTree.node 2733785 [1,18,10,15,8] 0
  RankTree.empty
  RankTree.empty))
  (RankTree.node 2740786 [2,0,11,3,17] 1
  (RankTree.node 2733807 [1,18,10,16,11] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))
  (RankTree.node 2742439 [2,0,15,14,17] 1
  (RankTree.node 2740885 [2,0,11,9,2] 1
  (RankTree.node 2740791 [2,0,11,4,3] 1
  (RankTree.node 2740790 [2,0,11,4,2] 1
  RankTree.empty
  RankTree.empty)
  (RankTree.node 2740792 [2,0,11,4,4] 1
  RankTree.empty
  RankTree.empty))
  (RankTree.node 2742438 [2,0,15,14,16] 1
  (RankTree.node 2740886 [2,0,11,9,3] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 2742469 [2,0,15,16,9] 1
  (RankTree.node 2742464 [2,0,15,16,4] 1
  (RankTree.node 2742461 [2,0,15,16,1] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 2742848 [2,0,16,17,8] 1
  (RankTree.node 2742847 [2,0,16,17,7] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))))
  (RankTree.node 2984654 [3,17,2,14,1] 1
  (RankTree.node 2975952 [3,15,16,12,1] 1
  (RankTree.node 2900513 [3,4,16,12,11] 1
  (RankTree.node 2900470 [3,4,16,10,6] 1
  (RankTree.node 2750191 [2,1,18,4,17] 0
  (RankTree.node 2750189 [2,1,18,4,15] 0
  RankTree.empty
  RankTree.empty)
  (RankTree.node 2900468 [3,4,16,10,4] 1
  RankTree.empty
  RankTree.empty))
  (RankTree.node 2900473 [3,4,16,10,9] 1
  (RankTree.node 2900472 [3,4,16,10,8] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 2917354 [3,7,6,5,18] 1
  (RankTree.node 2917352 [3,7,6,5,16] 1
  (RankTree.node 2900515 [3,4,16,12,13] 1
  RankTree.empty
  RankTree.empty)
  (RankTree.node 2917353 [3,7,6,5,17] 1
  RankTree.empty
  RankTree.empty))
  (RankTree.node 2917396 [3,7,6,8,3] 1
  (RankTree.node 2917394 [3,7,6,8,1] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))
  (RankTree.node 2983797 [3,17,0,6,18] 1
  (RankTree.node 2982512 [3,16,15,15,6] 1
  (RankTree.node 2975974 [3,15,16,13,4] 1
  (RankTree.node 2975954 [3,15,16,12,3] 1
  RankTree.empty
  RankTree.empty)
  (RankTree.node 2975977 [3,15,16,13,7] 1
  RankTree.empty
  RankTree.empty))
  (RankTree.node 2983796 [3,17,0,6,17] 1
  (RankTree.node 2983795 [3,17,0,6,16] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 2984610 [3,17,2,11,14] 1
  (RankTree.node 2983839 [3,17,0,9,3] 1
  (RankTree.node 2983837 [3,17,0,9,1] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 2984614 [3,17,2,11,18] 1
  (RankTree.node 2984612 [3,17,2,11,16] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty))))
  (RankTree.node 3009280 [4,1,13,18,3] 2
  (RankTree.node 3005143 [4,1,2,9,8] 2
  (RankTree.node 3005140 [4,1,2,9,5] 2
  (RankTree.node 3005131 [4,1,2,8,15] 2
  (RankTree.node 2984656 [3,17,2,14,3] 1
  RankTree.empty
  RankTree.empty)
  (RankTree.node 3005133 [4,1,2,8,17] 2
  RankTree.empty
  RankTree.empty))
  (RankTree.node 3005142 [4,1,2,9,7] 2
  (RankTree.node 3005141 [4,1,2,9,6] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 3008469 [4,1,11,13,9] 2
  (RankTree.node 3008419 [4,1,11,10,16] 2
  (RankTree.node 3008417 [4,1,11,10,14] 2
  RankTree.empty
  RankTree.empty)
  (RankTree.node 3008464 [4,1,11,13,4] 2
  RankTree.empty
  RankTree.empty))
  (RankTree.node 3009238 [4,1,13,15,18] 2
  (RankTree.node 3009236 [4,1,13,15,16] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))
  (RankTree.node 3324566 [6,9,13,6,3] 2
  (RankTree.node 3324481 [6,9,13,1,13] 2
  (RankTree.node 3023940 [4,3,16,10,14] 9
  (RankTree.node 3023937 [4,3,16,10,11] 9
  RankTree.empty
  RankTree.empty)
  (RankTree.node 3324477 [6,9,13,1,9] 7
  RankTree.empty
  RankTree.empty))
  (RankTree.node 3324486 [6,9,13,1,18] 2
  (RankTree.node 3324482 [6,9,13,1,14] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 3358606 [6,14,12,11,14] 4
  (RankTree.node 3358605 [6,14,12,11,13] 4
  (RankTree.node 3324571 [6,9,13,6,8] 7
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 3358690 [6,14,12,16,3] 2
  (RankTree.node 3358609 [6,14,12,11,17] 4
  RankTree.empty
  RankTree.empty)
  RankTree.empty))))))
  (RankTree.node 4454965 [15,3,9,11,16] 6
  (RankTree.node 3517644 [7,18,16,3,3] 0
  (RankTree.node 3486609 [7,14,6,3,14] 2
  (RankTree.node 3484994 [7,14,1,13,14] 2
  (RankTree.node 3468997 [7,11,14,7,15] 5
  (RankTree.node 3468952 [7,11,14,5,8] 5
  (RankTree.node 3468947 [7,11,14,5,3] 2
  RankTree.empty
  RankTree.empty)
  (RankTree.node 3468992 [7,11,14,7,10] 5
  RankTree.empty
  RankTree.empty))
  (RankTree.node 3484993 [7,14,1,13,13] 2
  (RankTree.node 3484992 [7,14,1,13,12] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 3485082 [7,14,1,18,7] 2
  (RankTree.node 3485077 [7,14,1,18,2] 2
  (RankTree.node 3484997 [7,14,1,13,17] 2
  RankTree.empty
  RankTree.empty)
  (RankTree.node 3485078 [7,14,1,18,3] 2
  RankTree.empty
  RankTree.empty))
  (RankTree.node 3486608 [7,14,6,3,13] 2
  (RankTree.node 3486604 [7,14,6,3,9] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))
  (RankTree.node 3516029 [7,18,11,13,3] 0
  (RankTree.node 3486697 [7,14,6,8,7] 2
  (RankTree.node 3486613 [7,14,6,3,18] 2
  (RankTree.node 3486612 [7,14,6,3,17] 2
  RankTree.empty
  RankTree.empty)
  (RankTree.node 3486693 [7,14,6,8,3] 2
  RankTree.empty
  RankTree.empty))
  (RankTree.node 3516028 [7,18,11,13,2] 0
  (RankTree.node 3486698 [7,14,6,8,8] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 3516114 [7,18,11,17,12] 0
  (RankTree.node 3516033 [7,18,11,13,7] 0
  (RankTree.node 3516030 [7,18,11,13,4] 0
  RankTree.empty
  RankTree.empty)
  (RankTree.node 3516035 [7,18,11,13,9] 0
  RankTree.empty
  RankTree.empty))
  (RankTree.node 3516119 [7,18,11,17,17] 0
  (RankTree.node 3516115 [7,18,11,17,13] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty))))
  (RankTree.node 3540379 [8,3,3,2,14] 3
  (RankTree.node 3534162 [8,2,4,17,10] 3
  (RankTree.node 3517730 [7,18,16,7,13] 0
  (RankTree.node 3517648 [7,18,16,3,7] 0
  (RankTree.node 3517645 [7,18,16,3,4] 0
  RankTree.empty
  RankTree.empty)
  (RankTree.node 3517649 [7,18,16,3,8] 0
  RankTree.empty
  RankTree.empty))
  (RankTree.node 3517735 [7,18,16,7,18] 0
  (RankTree.node 3517734 [7,18,16,7,17] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 3534186 [8,2,4,18,15] 3
  (RankTree.node 3534181 [8,2,4,18,10] 3
  (RankTree.node 3534167 [8,2,4,17,15] 3
  RankTree.empty
  RankTree.empty)
  (RankTree.node 3534184 [8,2,4,18,13] 3
  RankTree.empty
  RankTree.empty))
  (RankTree.node 3540374 [8,3,3,2,9] 3
  (RankTree.node 3534188 [8,2,4,18,17] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))
  (RankTree.node 4234252 [13,9,6,4,7] 5
  (RankTree.node 3542102 [8,3,7,17,8] 3
  (RankTree.node 3542013 [8,3,7,12,14] 3
  (RankTree.node 3540469 [8,3,3,7,9] 3
  RankTree.empty
  RankTree.empty)
  (RankTree.node 3542017 [8,3,7,12,18] 3
  RankTree.empty
  RankTree.empty))
  (RankTree.node 3571420 [8,7,13,2,9] 10
  (RankTree.node 3571415 [8,7,13,2,4] 10
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 4234423 [13,9,6,13,7] 3
  (RankTree.node 4234261 [13,9,6,4,16] 5
  (RankTree.node 4234254 [13,9,6,4,9] 8
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 4454956 [15,3,9,11,7] 3
  (RankTree.node 4234432 [13,9,6,13,16] 8
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))))
  (RankTree.node 4549272 [15,17,4,16,7] 1
  (RankTree.node 4490621 [15,8,13,7,9] 3
  (RankTree.node 4487379 [15,8,4,7,16] 3
  (RankTree.node 4487370 [15,8,4,7,7] 3
  (RankTree.node 4455054 [15,3,9,16,10] 6
  (RankTree.node 4455045 [15,3,9,16,1] 6
  RankTree.empty
  RankTree.empty)
  (RankTree.node 4487369 [15,8,4,7,6] 3
  RankTree.empty
  RankTree.empty))
  (RankTree.node 4487378 [15,8,4,7,15] 3
  (RankTree.node 4487372 [15,8,4,7,9] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 4487550 [15,8,4,16,16] 3
  (RankTree.node 4487541 [15,8,4,16,7] 3
  (RankTree.node 4487540 [15,8,4,16,6] 3
  RankTree.empty
  RankTree.empty)
  (RankTree.node 4487549 [15,8,4,16,15] 3
  RankTree.empty
  RankTree.empty))
  (RankTree.node 4490619 [15,8,13,7,7] 3
  (RankTree.node 4490618 [15,8,13,7,6] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))
  (RankTree.node 4549100 [15,17,4,7,6] 1
  (RankTree.node 4490790 [15,8,13,16,7] 3
  (RankTree.node 4490628 [15,8,13,7,16] 3
  (RankTree.node 4490627 [15,8,13,7,15] 3
  RankTree.empty
  RankTree.empty)
  (RankTree.node 4490789 [15,8,13,16,6] 3
  RankTree.empty
  RankTree.empty))
  (RankTree.node 4490799 [15,8,13,16,16] 3
  (RankTree.node 4490798 [15,8,13,16,15] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 4549109 [15,17,4,7,15] 1
  (RankTree.node 4549103 [15,17,4,7,9] 1
  (RankTree.node 4549101 [15,17,4,7,7] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 4549271 [15,17,4,16,6] 1
  (RankTree.node 4549110 [15,17,4,7,16] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty))))
  (RankTree.node 4592245 [16,4,9,17,2] 4
  (RankTree.node 4552359 [15,17,13,7,16] 1
  (RankTree.node 4552350 [15,17,13,7,7] 1
  (RankTree.node 4549281 [15,17,4,16,16] 1
  (RankTree.node 4549280 [15,17,4,16,15] 1
  RankTree.empty
  RankTree.empty)
  (RankTree.node 4552349 [15,17,13,7,6] 1
  RankTree.empty
  RankTree.empty))
  (RankTree.node 4552358 [15,17,13,7,15] 1
  (RankTree.node 4552352 [15,17,13,7,9] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 4552530 [15,17,13,16,16] 1
  (RankTree.node 4552521 [15,17,13,16,7] 1
  (RankTree.node 4552520 [15,17,13,16,6] 1
  RankTree.empty
  RankTree.empty)
  (RankTree.node 4552529 [15,17,13,16,15] 1
  RankTree.empty
  RankTree.empty))
  (RankTree.node 4592216 [16,4,9,15,11] 4
  (RankTree.node 4592207 [16,4,9,15,2] 4
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))
  (RankTree.node 4607908 [16,6,15,5,9] 4
  (RankTree.node 4604659 [16,6,6,5,9] 4
  (RankTree.node 4592254 [16,4,9,17,11] 4
  (RankTree.node 4592250 [16,4,9,17,7] 4
  RankTree.empty
  RankTree.empty)
  (RankTree.node 4592259 [16,4,9,17,16] 4
  RankTree.empty
  RankTree.empty))
  (RankTree.node 4604839 [16,6,6,14,18] 4
  (RankTree.node 4604668 [16,6,6,5,18] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 4666390 [16,15,6,5,9] 11
  (RankTree.node 4608088 [16,6,15,14,18] 4
  (RankTree.node 4607917 [16,6,15,5,18] 4
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 4666570 [16,15,6,14,18] 0
  (RankTree.node 4666399 [16,15,6,5,18] 11
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))))))

def cutRoots : List Word := [[3,16,15,15,6],[16,6,6,5,9],[16,6,6,5,18],[16,6,6,14,18],[16,6,15,5,9],[16,6,15,5,18],[16,6,15,14,18],[16,15,6,5,9],[16,15,6,5,18],[16,15,6,14,18]]

private theorem row_000 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,0,5,9,11] 0 = true := by
  decide

private theorem row_001 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,0,5,11,18] 0 = true := by
  decide

private theorem row_002 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,0,5,12,0] 0 = true := by
  decide

private theorem row_003 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,0,5,12,1] 0 = true := by
  decide

private theorem row_004 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,0,5,14,10] 0 = true := by
  decide

private theorem row_005 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,0,5,14,11] 0 = true := by
  decide

private theorem row_006 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,0,7,17,7] 0 = true := by
  decide

private theorem row_007 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,0,7,17,8] 0 = true := by
  decide

private theorem row_008 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,0,7,18,0] 0 = true := by
  decide

private theorem row_009 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,0,7,18,1] 0 = true := by
  decide

private theorem row_010 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,0,7,18,4] 0 = true := by
  decide

private theorem row_011 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,0,7,18,9] 0 = true := by
  decide

private theorem row_012 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,0,8,8,13] 0 = true := by
  decide

private theorem row_013 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,0,8,8,14] 0 = true := by
  decide

private theorem row_014 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,0,8,9,5] 0 = true := by
  decide

private theorem row_015 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,12,7,15,1] 0 = true := by
  decide

private theorem row_016 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,12,7,15,2] 0 = true := by
  decide

private theorem row_017 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,12,7,15,3] 0 = true := by
  decide

private theorem row_018 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,12,7,15,4] 0 = true := by
  decide

private theorem row_019 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,12,7,15,9] 0 = true := by
  decide

private theorem row_020 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,12,7,16,5] 0 = true := by
  decide

private theorem row_021 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,12,7,16,6] 0 = true := by
  decide

private theorem row_022 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,13,12,12,7] 0 = true := by
  decide

private theorem row_023 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,13,12,12,8] 0 = true := by
  decide

private theorem row_024 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,13,12,13,10] 0 = true := by
  decide

private theorem row_025 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,13,12,13,11] 0 = true := by
  decide

private theorem row_026 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,17,17,15,10] 0 = true := by
  decide

private theorem row_027 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,17,17,15,11] 0 = true := by
  decide

private theorem row_028 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,17,17,16,1] 0 = true := by
  decide

private theorem row_029 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,17,17,16,3] 0 = true := by
  decide

private theorem row_030 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,18,7,7,13] 0 = true := by
  decide

private theorem row_031 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,18,9,12,17] 0 = true := by
  decide

private theorem row_032 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,18,9,12,18] 0 = true := by
  decide

private theorem row_033 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,18,9,14,0] 0 = true := by
  decide

private theorem row_034 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,18,9,14,1] 0 = true := by
  decide

private theorem row_035 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,18,10,15,6] 0 = true := by
  decide

private theorem row_036 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,18,10,15,7] 0 = true := by
  decide

private theorem row_037 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,18,10,15,8] 0 = true := by
  decide

private theorem row_038 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,18,10,16,10] 0 = true := by
  decide

private theorem row_039 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,18,10,16,11] 0 = true := by
  decide

private theorem row_040 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,0,11,3,17] 1 = true := by
  decide

private theorem row_041 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,0,11,3,18] 1 = true := by
  decide

private theorem row_042 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,0,11,4,2] 1 = true := by
  decide

private theorem row_043 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,0,11,4,3] 1 = true := by
  decide

private theorem row_044 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,0,11,4,4] 1 = true := by
  decide

private theorem row_045 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,0,11,9,2] 1 = true := by
  decide

private theorem row_046 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,0,11,9,3] 1 = true := by
  decide

private theorem row_047 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,0,15,14,16] 1 = true := by
  decide

private theorem row_048 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,0,15,14,17] 1 = true := by
  decide

private theorem row_049 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,0,15,16,1] 1 = true := by
  decide

private theorem row_050 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,0,15,16,4] 1 = true := by
  decide

private theorem row_051 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,0,15,16,9] 1 = true := by
  decide

private theorem row_052 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,0,16,17,7] 1 = true := by
  decide

private theorem row_053 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,0,16,17,8] 1 = true := by
  decide

private theorem row_054 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,0,16,18,11] 1 = true := by
  decide

private theorem row_055 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,1,18,4,15] 0 = true := by
  decide

private theorem row_056 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,1,18,4,17] 0 = true := by
  decide

private theorem row_057 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,4,16,10,4] 1 = true := by
  decide

private theorem row_058 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,4,16,10,6] 1 = true := by
  decide

private theorem row_059 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,4,16,10,8] 1 = true := by
  decide

private theorem row_060 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,4,16,10,9] 1 = true := by
  decide

private theorem row_061 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,4,16,12,11] 1 = true := by
  decide

private theorem row_062 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,4,16,12,13] 1 = true := by
  decide

private theorem row_063 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,7,6,5,16] 1 = true := by
  decide

private theorem row_064 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,7,6,5,17] 1 = true := by
  decide

private theorem row_065 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,7,6,5,18] 1 = true := by
  decide

private theorem row_066 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,7,6,8,1] 1 = true := by
  decide

private theorem row_067 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,7,6,8,3] 1 = true := by
  decide

private theorem row_068 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,15,16,12,1] 1 = true := by
  decide

private theorem row_069 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,15,16,12,3] 1 = true := by
  decide

private theorem row_070 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,15,16,13,4] 1 = true := by
  decide

private theorem row_071 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,15,16,13,7] 1 = true := by
  decide

private theorem row_072 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,16,15,15,6] 1 = true := by
  decide

private theorem row_073 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,17,0,6,16] 1 = true := by
  decide

private theorem row_074 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,17,0,6,17] 1 = true := by
  decide

private theorem row_075 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,17,0,6,18] 1 = true := by
  decide

private theorem row_076 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,17,0,9,1] 1 = true := by
  decide

private theorem row_077 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,17,0,9,3] 1 = true := by
  decide

private theorem row_078 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,17,2,11,14] 1 = true := by
  decide

private theorem row_079 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,17,2,11,16] 1 = true := by
  decide

private theorem row_080 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,17,2,11,18] 1 = true := by
  decide

private theorem row_081 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,17,2,14,1] 1 = true := by
  decide

private theorem row_082 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,17,2,14,3] 1 = true := by
  decide

private theorem row_083 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,1,2,8,15] 2 = true := by
  decide

private theorem row_084 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,1,2,8,17] 2 = true := by
  decide

private theorem row_085 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,1,2,9,5] 2 = true := by
  decide

private theorem row_086 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,1,2,9,6] 2 = true := by
  decide

private theorem row_087 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,1,2,9,7] 2 = true := by
  decide

private theorem row_088 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,1,2,9,8] 2 = true := by
  decide

private theorem row_089 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,1,11,10,14] 2 = true := by
  decide

private theorem row_090 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,1,11,10,16] 2 = true := by
  decide

private theorem row_091 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,1,11,13,4] 2 = true := by
  decide

private theorem row_092 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,1,11,13,9] 2 = true := by
  decide

private theorem row_093 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,1,13,15,16] 2 = true := by
  decide

private theorem row_094 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,1,13,15,18] 2 = true := by
  decide

private theorem row_095 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,1,13,18,3] 2 = true := by
  decide

private theorem row_096 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,3,16,10,11] 9 = true := by
  decide

private theorem row_097 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,3,16,10,14] 9 = true := by
  decide

private theorem row_098 :
    checkRow rankTree SevenColumn.prefixPredecessors [6,9,13,1,9] 7 = true := by
  decide

private theorem row_099 :
    checkRow rankTree SevenColumn.prefixPredecessors [6,9,13,1,13] 2 = true := by
  decide

private theorem row_100 :
    checkRow rankTree SevenColumn.prefixPredecessors [6,9,13,1,14] 2 = true := by
  decide

private theorem row_101 :
    checkRow rankTree SevenColumn.prefixPredecessors [6,9,13,1,18] 2 = true := by
  decide

private theorem row_102 :
    checkRow rankTree SevenColumn.prefixPredecessors [6,9,13,6,3] 2 = true := by
  decide

private theorem row_103 :
    checkRow rankTree SevenColumn.prefixPredecessors [6,9,13,6,8] 7 = true := by
  decide

private theorem row_104 :
    checkRow rankTree SevenColumn.prefixPredecessors [6,14,12,11,13] 4 = true := by
  decide

private theorem row_105 :
    checkRow rankTree SevenColumn.prefixPredecessors [6,14,12,11,14] 4 = true := by
  decide

private theorem row_106 :
    checkRow rankTree SevenColumn.prefixPredecessors [6,14,12,11,17] 4 = true := by
  decide

private theorem row_107 :
    checkRow rankTree SevenColumn.prefixPredecessors [6,14,12,16,3] 2 = true := by
  decide

private theorem row_108 :
    checkRow rankTree SevenColumn.prefixPredecessors [6,14,12,16,7] 2 = true := by
  decide

private theorem row_109 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,11,14,5,3] 2 = true := by
  decide

private theorem row_110 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,11,14,5,8] 5 = true := by
  decide

private theorem row_111 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,11,14,7,10] 5 = true := by
  decide

private theorem row_112 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,11,14,7,15] 5 = true := by
  decide

private theorem row_113 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,14,1,13,12] 2 = true := by
  decide

private theorem row_114 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,14,1,13,13] 2 = true := by
  decide

private theorem row_115 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,14,1,13,14] 2 = true := by
  decide

private theorem row_116 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,14,1,13,17] 2 = true := by
  decide

private theorem row_117 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,14,1,18,2] 2 = true := by
  decide

private theorem row_118 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,14,1,18,3] 2 = true := by
  decide

private theorem row_119 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,14,1,18,7] 2 = true := by
  decide

private theorem row_120 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,14,6,3,9] 2 = true := by
  decide

private theorem row_121 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,14,6,3,13] 2 = true := by
  decide

private theorem row_122 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,14,6,3,14] 2 = true := by
  decide

private theorem row_123 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,14,6,3,17] 2 = true := by
  decide

private theorem row_124 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,14,6,3,18] 2 = true := by
  decide

private theorem row_125 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,14,6,8,3] 2 = true := by
  decide

private theorem row_126 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,14,6,8,7] 2 = true := by
  decide

private theorem row_127 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,14,6,8,8] 2 = true := by
  decide

private theorem row_128 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,18,11,13,2] 0 = true := by
  decide

private theorem row_129 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,18,11,13,3] 0 = true := by
  decide

private theorem row_130 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,18,11,13,4] 0 = true := by
  decide

private theorem row_131 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,18,11,13,7] 0 = true := by
  decide

private theorem row_132 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,18,11,13,9] 0 = true := by
  decide

private theorem row_133 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,18,11,17,12] 0 = true := by
  decide

private theorem row_134 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,18,11,17,13] 0 = true := by
  decide

private theorem row_135 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,18,11,17,17] 0 = true := by
  decide

private theorem row_136 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,18,16,3,3] 0 = true := by
  decide

private theorem row_137 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,18,16,3,4] 0 = true := by
  decide

private theorem row_138 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,18,16,3,7] 0 = true := by
  decide

private theorem row_139 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,18,16,3,8] 0 = true := by
  decide

private theorem row_140 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,18,16,7,13] 0 = true := by
  decide

private theorem row_141 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,18,16,7,17] 0 = true := by
  decide

private theorem row_142 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,18,16,7,18] 0 = true := by
  decide

private theorem row_143 :
    checkRow rankTree SevenColumn.prefixPredecessors [8,2,4,17,10] 3 = true := by
  decide

private theorem row_144 :
    checkRow rankTree SevenColumn.prefixPredecessors [8,2,4,17,15] 3 = true := by
  decide

private theorem row_145 :
    checkRow rankTree SevenColumn.prefixPredecessors [8,2,4,18,10] 3 = true := by
  decide

private theorem row_146 :
    checkRow rankTree SevenColumn.prefixPredecessors [8,2,4,18,13] 3 = true := by
  decide

private theorem row_147 :
    checkRow rankTree SevenColumn.prefixPredecessors [8,2,4,18,15] 3 = true := by
  decide

private theorem row_148 :
    checkRow rankTree SevenColumn.prefixPredecessors [8,2,4,18,17] 3 = true := by
  decide

private theorem row_149 :
    checkRow rankTree SevenColumn.prefixPredecessors [8,3,3,2,9] 3 = true := by
  decide

private theorem row_150 :
    checkRow rankTree SevenColumn.prefixPredecessors [8,3,3,2,14] 3 = true := by
  decide

private theorem row_151 :
    checkRow rankTree SevenColumn.prefixPredecessors [8,3,3,7,9] 3 = true := by
  decide

private theorem row_152 :
    checkRow rankTree SevenColumn.prefixPredecessors [8,3,7,12,14] 3 = true := by
  decide

private theorem row_153 :
    checkRow rankTree SevenColumn.prefixPredecessors [8,3,7,12,18] 3 = true := by
  decide

private theorem row_154 :
    checkRow rankTree SevenColumn.prefixPredecessors [8,3,7,17,8] 3 = true := by
  decide

private theorem row_155 :
    checkRow rankTree SevenColumn.prefixPredecessors [8,7,13,2,4] 10 = true := by
  decide

private theorem row_156 :
    checkRow rankTree SevenColumn.prefixPredecessors [8,7,13,2,9] 10 = true := by
  decide

private theorem row_157 :
    checkRow rankTree SevenColumn.prefixPredecessors [13,9,6,4,7] 5 = true := by
  decide

private theorem row_158 :
    checkRow rankTree SevenColumn.prefixPredecessors [13,9,6,4,9] 8 = true := by
  decide

private theorem row_159 :
    checkRow rankTree SevenColumn.prefixPredecessors [13,9,6,4,16] 5 = true := by
  decide

private theorem row_160 :
    checkRow rankTree SevenColumn.prefixPredecessors [13,9,6,13,7] 3 = true := by
  decide

private theorem row_161 :
    checkRow rankTree SevenColumn.prefixPredecessors [13,9,6,13,16] 8 = true := by
  decide

private theorem row_162 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,3,9,11,7] 3 = true := by
  decide

private theorem row_163 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,3,9,11,16] 6 = true := by
  decide

private theorem row_164 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,3,9,16,1] 6 = true := by
  decide

private theorem row_165 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,3,9,16,10] 6 = true := by
  decide

private theorem row_166 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,8,4,7,6] 3 = true := by
  decide

private theorem row_167 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,8,4,7,7] 3 = true := by
  decide

private theorem row_168 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,8,4,7,9] 3 = true := by
  decide

private theorem row_169 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,8,4,7,15] 3 = true := by
  decide

private theorem row_170 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,8,4,7,16] 3 = true := by
  decide

private theorem row_171 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,8,4,16,6] 3 = true := by
  decide

private theorem row_172 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,8,4,16,7] 3 = true := by
  decide

private theorem row_173 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,8,4,16,15] 3 = true := by
  decide

private theorem row_174 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,8,4,16,16] 3 = true := by
  decide

private theorem row_175 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,8,13,7,6] 3 = true := by
  decide

private theorem row_176 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,8,13,7,7] 3 = true := by
  decide

private theorem row_177 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,8,13,7,9] 3 = true := by
  decide

private theorem row_178 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,8,13,7,15] 3 = true := by
  decide

private theorem row_179 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,8,13,7,16] 3 = true := by
  decide

private theorem row_180 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,8,13,16,6] 3 = true := by
  decide

private theorem row_181 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,8,13,16,7] 3 = true := by
  decide

private theorem row_182 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,8,13,16,15] 3 = true := by
  decide

private theorem row_183 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,8,13,16,16] 3 = true := by
  decide

private theorem row_184 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,17,4,7,6] 1 = true := by
  decide

private theorem row_185 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,17,4,7,7] 1 = true := by
  decide

private theorem row_186 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,17,4,7,9] 1 = true := by
  decide

private theorem row_187 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,17,4,7,15] 1 = true := by
  decide

private theorem row_188 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,17,4,7,16] 1 = true := by
  decide

private theorem row_189 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,17,4,16,6] 1 = true := by
  decide

private theorem row_190 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,17,4,16,7] 1 = true := by
  decide

private theorem row_191 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,17,4,16,15] 1 = true := by
  decide

private theorem row_192 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,17,4,16,16] 1 = true := by
  decide

private theorem row_193 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,17,13,7,6] 1 = true := by
  decide

private theorem row_194 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,17,13,7,7] 1 = true := by
  decide

private theorem row_195 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,17,13,7,9] 1 = true := by
  decide

private theorem row_196 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,17,13,7,15] 1 = true := by
  decide

private theorem row_197 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,17,13,7,16] 1 = true := by
  decide

private theorem row_198 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,17,13,16,6] 1 = true := by
  decide

private theorem row_199 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,17,13,16,7] 1 = true := by
  decide

private theorem row_200 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,17,13,16,15] 1 = true := by
  decide

private theorem row_201 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,17,13,16,16] 1 = true := by
  decide

private theorem row_202 :
    checkRow rankTree SevenColumn.prefixPredecessors [16,4,9,15,2] 4 = true := by
  decide

private theorem row_203 :
    checkRow rankTree SevenColumn.prefixPredecessors [16,4,9,15,11] 4 = true := by
  decide

private theorem row_204 :
    checkRow rankTree SevenColumn.prefixPredecessors [16,4,9,17,2] 4 = true := by
  decide

private theorem row_205 :
    checkRow rankTree SevenColumn.prefixPredecessors [16,4,9,17,7] 4 = true := by
  decide

private theorem row_206 :
    checkRow rankTree SevenColumn.prefixPredecessors [16,4,9,17,11] 4 = true := by
  decide

private theorem row_207 :
    checkRow rankTree SevenColumn.prefixPredecessors [16,4,9,17,16] 4 = true := by
  decide

private theorem row_208 :
    checkRow rankTree SevenColumn.prefixPredecessors [16,6,6,5,9] 4 = true := by
  decide

private theorem row_209 :
    checkRow rankTree SevenColumn.prefixPredecessors [16,6,6,5,18] 0 = true := by
  decide

private theorem row_210 :
    checkRow rankTree SevenColumn.prefixPredecessors [16,6,6,14,18] 4 = true := by
  decide

private theorem row_211 :
    checkRow rankTree SevenColumn.prefixPredecessors [16,6,15,5,9] 4 = true := by
  decide

private theorem row_212 :
    checkRow rankTree SevenColumn.prefixPredecessors [16,6,15,5,18] 4 = true := by
  decide

private theorem row_213 :
    checkRow rankTree SevenColumn.prefixPredecessors [16,6,15,14,18] 4 = true := by
  decide

private theorem row_214 :
    checkRow rankTree SevenColumn.prefixPredecessors [16,15,6,5,9] 11 = true := by
  decide

private theorem row_215 :
    checkRow rankTree SevenColumn.prefixPredecessors [16,15,6,5,18] 11 = true := by
  decide

private theorem row_216 :
    checkRow rankTree SevenColumn.prefixPredecessors [16,15,6,14,18] 0 = true := by
  decide

theorem checked_rows : CheckedRows rankTree SevenColumn.prefixPredecessors := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨True.intro, row_000, True.intro⟩, row_001, ⟨True.intro, row_002, True.intro⟩⟩, row_003, ⟨⟨True.intro, row_004, True.intro⟩, row_005, True.intro⟩⟩, row_006, ⟨⟨⟨True.intro, row_007, True.intro⟩, row_008, ⟨True.intro, row_009, True.intro⟩⟩, row_010, ⟨⟨True.intro, row_011, True.intro⟩, row_012, True.intro⟩⟩⟩, row_013, ⟨⟨⟨⟨True.intro, row_014, True.intro⟩, row_015, ⟨True.intro, row_016, True.intro⟩⟩, row_017, ⟨⟨True.intro, row_018, True.intro⟩, row_019, True.intro⟩⟩, row_020, ⟨⟨⟨True.intro, row_021, True.intro⟩, row_022, ⟨True.intro, row_023, True.intro⟩⟩, row_024, ⟨⟨True.intro, row_025, True.intro⟩, row_026, True.intro⟩⟩⟩⟩, row_027, ⟨⟨⟨⟨⟨True.intro, row_028, True.intro⟩, row_029, ⟨True.intro, row_030, True.intro⟩⟩, row_031, ⟨⟨True.intro, row_032, True.intro⟩, row_033, True.intro⟩⟩, row_034, ⟨⟨⟨True.intro, row_035, True.intro⟩, row_036, ⟨True.intro, row_037, True.intro⟩⟩, row_038, ⟨⟨True.intro, row_039, True.intro⟩, row_040, True.intro⟩⟩⟩, row_041, ⟨⟨⟨⟨True.intro, row_042, True.intro⟩, row_043, ⟨True.intro, row_044, True.intro⟩⟩, row_045, ⟨⟨True.intro, row_046, True.intro⟩, row_047, True.intro⟩⟩, row_048, ⟨⟨⟨True.intro, row_049, True.intro⟩, row_050, True.intro⟩, row_051, ⟨⟨True.intro, row_052, True.intro⟩, row_053, True.intro⟩⟩⟩⟩⟩, row_054, ⟨⟨⟨⟨⟨⟨True.intro, row_055, True.intro⟩, row_056, ⟨True.intro, row_057, True.intro⟩⟩, row_058, ⟨⟨True.intro, row_059, True.intro⟩, row_060, True.intro⟩⟩, row_061, ⟨⟨⟨True.intro, row_062, True.intro⟩, row_063, ⟨True.intro, row_064, True.intro⟩⟩, row_065, ⟨⟨True.intro, row_066, True.intro⟩, row_067, True.intro⟩⟩⟩, row_068, ⟨⟨⟨⟨True.intro, row_069, True.intro⟩, row_070, ⟨True.intro, row_071, True.intro⟩⟩, row_072, ⟨⟨True.intro, row_073, True.intro⟩, row_074, True.intro⟩⟩, row_075, ⟨⟨⟨True.intro, row_076, True.intro⟩, row_077, True.intro⟩, row_078, ⟨⟨True.intro, row_079, True.intro⟩, row_080, True.intro⟩⟩⟩⟩, row_081, ⟨⟨⟨⟨⟨True.intro, row_082, True.intro⟩, row_083, ⟨True.intro, row_084, True.intro⟩⟩, row_085, ⟨⟨True.intro, row_086, True.intro⟩, row_087, True.intro⟩⟩, row_088, ⟨⟨⟨True.intro, row_089, True.intro⟩, row_090, ⟨True.intro, row_091, True.intro⟩⟩, row_092, ⟨⟨True.intro, row_093, True.intro⟩, row_094, True.intro⟩⟩⟩, row_095, ⟨⟨⟨⟨True.intro, row_096, True.intro⟩, row_097, ⟨True.intro, row_098, True.intro⟩⟩, row_099, ⟨⟨True.intro, row_100, True.intro⟩, row_101, True.intro⟩⟩, row_102, ⟨⟨⟨True.intro, row_103, True.intro⟩, row_104, True.intro⟩, row_105, ⟨⟨True.intro, row_106, True.intro⟩, row_107, True.intro⟩⟩⟩⟩⟩⟩, row_108, ⟨⟨⟨⟨⟨⟨⟨True.intro, row_109, True.intro⟩, row_110, ⟨True.intro, row_111, True.intro⟩⟩, row_112, ⟨⟨True.intro, row_113, True.intro⟩, row_114, True.intro⟩⟩, row_115, ⟨⟨⟨True.intro, row_116, True.intro⟩, row_117, ⟨True.intro, row_118, True.intro⟩⟩, row_119, ⟨⟨True.intro, row_120, True.intro⟩, row_121, True.intro⟩⟩⟩, row_122, ⟨⟨⟨⟨True.intro, row_123, True.intro⟩, row_124, ⟨True.intro, row_125, True.intro⟩⟩, row_126, ⟨⟨True.intro, row_127, True.intro⟩, row_128, True.intro⟩⟩, row_129, ⟨⟨⟨True.intro, row_130, True.intro⟩, row_131, ⟨True.intro, row_132, True.intro⟩⟩, row_133, ⟨⟨True.intro, row_134, True.intro⟩, row_135, True.intro⟩⟩⟩⟩, row_136, ⟨⟨⟨⟨⟨True.intro, row_137, True.intro⟩, row_138, ⟨True.intro, row_139, True.intro⟩⟩, row_140, ⟨⟨True.intro, row_141, True.intro⟩, row_142, True.intro⟩⟩, row_143, ⟨⟨⟨True.intro, row_144, True.intro⟩, row_145, ⟨True.intro, row_146, True.intro⟩⟩, row_147, ⟨⟨True.intro, row_148, True.intro⟩, row_149, True.intro⟩⟩⟩, row_150, ⟨⟨⟨⟨True.intro, row_151, True.intro⟩, row_152, ⟨True.intro, row_153, True.intro⟩⟩, row_154, ⟨⟨True.intro, row_155, True.intro⟩, row_156, True.intro⟩⟩, row_157, ⟨⟨⟨True.intro, row_158, True.intro⟩, row_159, True.intro⟩, row_160, ⟨⟨True.intro, row_161, True.intro⟩, row_162, True.intro⟩⟩⟩⟩⟩, row_163, ⟨⟨⟨⟨⟨⟨True.intro, row_164, True.intro⟩, row_165, ⟨True.intro, row_166, True.intro⟩⟩, row_167, ⟨⟨True.intro, row_168, True.intro⟩, row_169, True.intro⟩⟩, row_170, ⟨⟨⟨True.intro, row_171, True.intro⟩, row_172, ⟨True.intro, row_173, True.intro⟩⟩, row_174, ⟨⟨True.intro, row_175, True.intro⟩, row_176, True.intro⟩⟩⟩, row_177, ⟨⟨⟨⟨True.intro, row_178, True.intro⟩, row_179, ⟨True.intro, row_180, True.intro⟩⟩, row_181, ⟨⟨True.intro, row_182, True.intro⟩, row_183, True.intro⟩⟩, row_184, ⟨⟨⟨True.intro, row_185, True.intro⟩, row_186, True.intro⟩, row_187, ⟨⟨True.intro, row_188, True.intro⟩, row_189, True.intro⟩⟩⟩⟩, row_190, ⟨⟨⟨⟨⟨True.intro, row_191, True.intro⟩, row_192, ⟨True.intro, row_193, True.intro⟩⟩, row_194, ⟨⟨True.intro, row_195, True.intro⟩, row_196, True.intro⟩⟩, row_197, ⟨⟨⟨True.intro, row_198, True.intro⟩, row_199, ⟨True.intro, row_200, True.intro⟩⟩, row_201, ⟨⟨True.intro, row_202, True.intro⟩, row_203, True.intro⟩⟩⟩, row_204, ⟨⟨⟨⟨True.intro, row_205, True.intro⟩, row_206, ⟨True.intro, row_207, True.intro⟩⟩, row_208, ⟨⟨True.intro, row_209, True.intro⟩, row_210, True.intro⟩⟩, row_211, ⟨⟨⟨True.intro, row_212, True.intro⟩, row_213, True.intro⟩, row_214, ⟨⟨True.intro, row_215, True.intro⟩, row_216, True.intro⟩⟩⟩⟩⟩⟩⟩

private theorem checked_widths :
    rankTree.All (fun w _r => w.length = 5 ∧ shortWidthConflict w = true) := by
  decide

private theorem checked_initials : cutRoots.all (checkInitial rankTree 11) = true := by
  decide

theorem numeric_after_twelve_no_cut_prefix
    (n t : Nat) (hn : 0 < n) (ht : 12 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hL : 5 ≤ L) : ¬ wordPrefix (columnSum d L) 5 ∈ cutRoots := by
  intro hbad
  have hc := (List.all_eq_true.mp checked_initials) (wordPrefix (columnSum d L) 5) hbad
  obtain ⟨r,hr,hr11⟩ := checkInitial_sound hc
  have htime := EarlierFiveAncestryCuts.numeric_time_le_rank
    rankTree checked_rows checked_widths n hn t d L r hd hL hr
  omega

#print axioms checked_rows
#print axioms numeric_after_twelve_no_cut_prefix

end P196.Direct196Nongrowth.ElevenLowThirdRankCuts
