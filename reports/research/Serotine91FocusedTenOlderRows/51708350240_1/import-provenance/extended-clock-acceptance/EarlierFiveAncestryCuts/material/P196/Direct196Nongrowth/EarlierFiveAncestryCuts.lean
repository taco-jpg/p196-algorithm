import P196.Direct196Nongrowth.GrandparentNongrowthFiveCuts

/-! Twenty-five disjoint saved five-prefix obstructions.
All101 complete inverse rows come from the existing e3b/eea graph.
The public transport theorem abstracts the accepted five-prefix width/age proof.
No new inverse scan, future-clock hypothesis, or ordinary196 verdict. -/
namespace P196.Direct196Nongrowth.EarlierFiveAncestryCuts
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def rankTree : RankTree :=
  (RankTree.node 3094486 [4,14,2,18,13] 2
  (RankTree.node 2785292 [2,7,1,9,6] 1
  (RankTree.node 2777862 [2,5,18,17,5] 0
  (RankTree.node 2630874 [1,3,10,14,1] 0
  (RankTree.node 2630652 [1,3,10,2,7] 0
  (RankTree.node 2626967 [1,2,18,17,8] 0
  (RankTree.node 2626957 [1,2,18,16,17] 0
  RankTree.empty
  RankTree.empty)
  (RankTree.node 2630651 [1,3,10,2,6] 0
  RankTree.empty
  RankTree.empty))
  (RankTree.node 2630663 [1,3,10,2,18] 0
  (RankTree.node 2630662 [1,3,10,2,17] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 2777475 [2,5,17,15,17] 1
  (RankTree.node 2777455 [2,5,17,14,16] 1
  (RankTree.node 2630875 [1,3,10,14,2] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 2777861 [2,5,18,17,4] 0
  (RankTree.node 2777476 [2,5,17,15,18] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))
  (RankTree.node 2784862 [2,7,0,5,13] 1
  (RankTree.node 2777883 [2,5,18,18,7] 0
  (RankTree.node 2777866 [2,5,18,17,9] 0
  (RankTree.node 2777863 [2,5,18,17,6] 0
  RankTree.empty
  RankTree.empty)
  (RankTree.node 2777882 [2,5,18,18,6] 0
  RankTree.empty
  RankTree.empty))
  (RankTree.node 2784861 [2,7,0,5,12] 1
  (RankTree.node 2777884 [2,5,18,18,8] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 2784884 [2,7,0,6,16] 1
  (RankTree.node 2784883 [2,7,0,6,15] 1
  (RankTree.node 2784863 [2,7,0,5,14] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 2785291 [2,7,1,9,5] 1
  (RankTree.node 2785290 [2,7,1,9,4] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty))))
  (RankTree.node 3079310 [4,11,17,17,18] 1
  (RankTree.node 3079264 [4,11,17,15,10] 1
  (RankTree.node 3078492 [4,11,15,12,17] 2
  (RankTree.node 3078490 [4,11,15,12,15] 2
  (RankTree.node 3078450 [4,11,15,10,13] 2
  RankTree.empty
  RankTree.empty)
  (RankTree.node 3078491 [4,11,15,12,16] 2
  RankTree.empty
  RankTree.empty))
  (RankTree.node 3079263 [4,11,17,15,9] 1
  (RankTree.node 3078493 [4,11,15,12,18] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 3079306 [4,11,17,17,14] 1
  (RankTree.node 3079267 [4,11,17,15,13] 1
  (RankTree.node 3079266 [4,11,17,15,12] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 3079309 [4,11,17,17,17] 1
  (RankTree.node 3079307 [4,11,17,17,15] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))
  (RankTree.node 3093667 [4,14,0,13,11] 2
  (RankTree.node 3093625 [4,14,0,11,7] 2
  (RankTree.node 3093624 [4,14,0,11,6] 2
  (RankTree.node 3093623 [4,14,0,11,5] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 3093666 [4,14,0,13,10] 2
  (RankTree.node 3093626 [4,14,0,11,8] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 3094482 [4,14,2,18,9] 2
  (RankTree.node 3093669 [4,14,0,13,13] 2
  (RankTree.node 3093668 [4,14,0,13,12] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 3094485 [4,14,2,18,12] 2
  (RankTree.node 3094483 [4,14,2,18,10] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))))
  (RankTree.node 4871444 [18,7,4,5,15] 4
  (RankTree.node 3675662 [9,3,16,16,17] 2
  (RankTree.node 3675571 [9,3,16,12,2] 2
  (RankTree.node 3674026 [9,3,12,6,15] 3
  (RankTree.node 3674022 [9,3,12,6,11] 3
  (RankTree.node 3673942 [9,3,12,2,7] 3
  RankTree.empty
  RankTree.empty)
  (RankTree.node 3674024 [9,3,12,6,13] 3
  RankTree.empty
  RankTree.empty))
  (RankTree.node 3675569 [9,3,16,12,0] 2
  (RankTree.node 3674028 [9,3,12,6,17] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 3675655 [9,3,16,16,10] 2
  (RankTree.node 3675576 [9,3,16,12,7] 2
  (RankTree.node 3675574 [9,3,16,12,5] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 3675660 [9,3,16,16,15] 2
  (RankTree.node 3675657 [9,3,16,16,12] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))
  (RankTree.node 3704720 [9,8,2,7,5] 3
  (RankTree.node 3704637 [9,8,2,2,17] 3
  (RankTree.node 3704633 [9,8,2,2,13] 3
  (RankTree.node 3704631 [9,8,2,2,11] 3
  RankTree.empty
  RankTree.empty)
  (RankTree.node 3704635 [9,8,2,2,15] 3
  RankTree.empty
  RankTree.empty))
  (RankTree.node 3704718 [9,8,2,7,3] 3
  (RankTree.node 3704716 [9,8,2,7,1] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 3706351 [9,8,6,17,2] 3
  (RankTree.node 3706349 [9,8,6,17,0] 3
  (RankTree.node 3704722 [9,8,2,7,7] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 3706356 [9,8,6,17,7] 3
  (RankTree.node 3706354 [9,8,6,17,5] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty))))
  (RankTree.node 4933162 [18,16,4,5,2] 4
  (RankTree.node 4874689 [18,7,13,5,11] 3
  (RankTree.node 4871615 [18,7,4,14,15] 4
  (RankTree.node 4871606 [18,7,4,14,6] 4
  (RankTree.node 4871602 [18,7,4,14,2] 4
  RankTree.empty
  RankTree.empty)
  (RankTree.node 4871611 [18,7,4,14,11] 4
  RankTree.empty
  RankTree.empty))
  (RankTree.node 4874684 [18,7,13,5,6] 3
  (RankTree.node 4874680 [18,7,13,5,2] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 4874855 [18,7,13,14,6] 3
  (RankTree.node 4874851 [18,7,13,14,2] 3
  (RankTree.node 4874693 [18,7,13,5,15] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 4874864 [18,7,13,14,15] 3
  (RankTree.node 4874860 [18,7,13,14,11] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))
  (RankTree.node 4933342 [18,16,4,14,11] 4
  (RankTree.node 4933175 [18,16,4,5,15] 4
  (RankTree.node 4933171 [18,16,4,5,11] 4
  (RankTree.node 4933166 [18,16,4,5,6] 4
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 4933337 [18,16,4,14,6] 4
  (RankTree.node 4933333 [18,16,4,14,2] 4
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 4936586 [18,16,13,14,6] 4
  (RankTree.node 4936582 [18,16,13,14,2] 4
  (RankTree.node 4933346 [18,16,4,14,15] 4
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 4936595 [18,16,13,14,15] 4
  (RankTree.node 4936591 [18,16,13,14,11] 4
  RankTree.empty
  RankTree.empty)
  RankTree.empty))))))

def cutRoots : List Word := [[18,7,4,14,2],[18,7,4,14,11],[18,7,13,5,2],[18,7,13,5,11],[18,7,13,14,2],[18,7,13,14,11],[18,16,4,5,2],[18,16,4,5,11],[18,16,4,14,2],[18,16,4,14,11],[18,16,13,14,2],[18,16,13,14,11],[18,7,4,5,15],[18,7,4,14,6],[18,7,4,14,15],[18,7,13,5,6],[18,7,13,5,15],[18,7,13,14,6],[18,7,13,14,15],[18,16,4,5,6],[18,16,4,5,15],[18,16,4,14,6],[18,16,4,14,15],[18,16,13,14,6],[18,16,13,14,15]]

def remainingCases : List (Word × List Word) := [([9,16,11,9,7],[[18,7,4,5,2],[18,7,4,5,11],[18,16,13,5,2],[18,16,13,5,11]]),([9,16,11,9,11],[[18,7,4,5,6],[18,16,13,5,6],[18,16,13,5,15]])]

def shortWidthConflict (w : Word) : Bool := decide
  ((w[0]! ≠ w[4]! ∨ w[1]! ≠ w[3]! ∨ w[2]! % 2 ≠ 0) ∧
    (w[1]! ≠ w[4]! ∨ w[2]! ≠ w[3]!))

private theorem row_000 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,2,18,16,17] 0 = true := by
  decide

private theorem row_001 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,2,18,17,8] 0 = true := by
  decide

private theorem row_002 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,3,10,2,6] 0 = true := by
  decide

private theorem row_003 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,3,10,2,7] 0 = true := by
  decide

private theorem row_004 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,3,10,2,17] 0 = true := by
  decide

private theorem row_005 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,3,10,2,18] 0 = true := by
  decide

private theorem row_006 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,3,10,14,1] 0 = true := by
  decide

private theorem row_007 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,3,10,14,2] 0 = true := by
  decide

private theorem row_008 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,5,17,14,16] 1 = true := by
  decide

private theorem row_009 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,5,17,15,17] 1 = true := by
  decide

private theorem row_010 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,5,17,15,18] 1 = true := by
  decide

private theorem row_011 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,5,18,17,4] 0 = true := by
  decide

private theorem row_012 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,5,18,17,5] 0 = true := by
  decide

private theorem row_013 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,5,18,17,6] 0 = true := by
  decide

private theorem row_014 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,5,18,17,9] 0 = true := by
  decide

private theorem row_015 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,5,18,18,6] 0 = true := by
  decide

private theorem row_016 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,5,18,18,7] 0 = true := by
  decide

private theorem row_017 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,5,18,18,8] 0 = true := by
  decide

private theorem row_018 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,7,0,5,12] 1 = true := by
  decide

private theorem row_019 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,7,0,5,13] 1 = true := by
  decide

private theorem row_020 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,7,0,5,14] 1 = true := by
  decide

private theorem row_021 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,7,0,6,15] 1 = true := by
  decide

private theorem row_022 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,7,0,6,16] 1 = true := by
  decide

private theorem row_023 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,7,1,9,4] 1 = true := by
  decide

private theorem row_024 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,7,1,9,5] 1 = true := by
  decide

private theorem row_025 :
    checkRow rankTree SevenColumn.prefixPredecessors [2,7,1,9,6] 1 = true := by
  decide

private theorem row_026 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,11,15,10,13] 2 = true := by
  decide

private theorem row_027 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,11,15,12,15] 2 = true := by
  decide

private theorem row_028 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,11,15,12,16] 2 = true := by
  decide

private theorem row_029 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,11,15,12,17] 2 = true := by
  decide

private theorem row_030 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,11,15,12,18] 2 = true := by
  decide

private theorem row_031 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,11,17,15,9] 1 = true := by
  decide

private theorem row_032 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,11,17,15,10] 1 = true := by
  decide

private theorem row_033 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,11,17,15,12] 1 = true := by
  decide

private theorem row_034 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,11,17,15,13] 1 = true := by
  decide

private theorem row_035 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,11,17,17,14] 1 = true := by
  decide

private theorem row_036 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,11,17,17,15] 1 = true := by
  decide

private theorem row_037 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,11,17,17,17] 1 = true := by
  decide

private theorem row_038 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,11,17,17,18] 1 = true := by
  decide

private theorem row_039 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,14,0,11,5] 2 = true := by
  decide

private theorem row_040 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,14,0,11,6] 2 = true := by
  decide

private theorem row_041 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,14,0,11,7] 2 = true := by
  decide

private theorem row_042 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,14,0,11,8] 2 = true := by
  decide

private theorem row_043 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,14,0,13,10] 2 = true := by
  decide

private theorem row_044 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,14,0,13,11] 2 = true := by
  decide

private theorem row_045 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,14,0,13,12] 2 = true := by
  decide

private theorem row_046 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,14,0,13,13] 2 = true := by
  decide

private theorem row_047 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,14,2,18,9] 2 = true := by
  decide

private theorem row_048 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,14,2,18,10] 2 = true := by
  decide

private theorem row_049 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,14,2,18,12] 2 = true := by
  decide

private theorem row_050 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,14,2,18,13] 2 = true := by
  decide

private theorem row_051 :
    checkRow rankTree SevenColumn.prefixPredecessors [9,3,12,2,7] 3 = true := by
  decide

private theorem row_052 :
    checkRow rankTree SevenColumn.prefixPredecessors [9,3,12,6,11] 3 = true := by
  decide

private theorem row_053 :
    checkRow rankTree SevenColumn.prefixPredecessors [9,3,12,6,13] 3 = true := by
  decide

private theorem row_054 :
    checkRow rankTree SevenColumn.prefixPredecessors [9,3,12,6,15] 3 = true := by
  decide

private theorem row_055 :
    checkRow rankTree SevenColumn.prefixPredecessors [9,3,12,6,17] 3 = true := by
  decide

private theorem row_056 :
    checkRow rankTree SevenColumn.prefixPredecessors [9,3,16,12,0] 2 = true := by
  decide

private theorem row_057 :
    checkRow rankTree SevenColumn.prefixPredecessors [9,3,16,12,2] 2 = true := by
  decide

private theorem row_058 :
    checkRow rankTree SevenColumn.prefixPredecessors [9,3,16,12,5] 2 = true := by
  decide

private theorem row_059 :
    checkRow rankTree SevenColumn.prefixPredecessors [9,3,16,12,7] 2 = true := by
  decide

private theorem row_060 :
    checkRow rankTree SevenColumn.prefixPredecessors [9,3,16,16,10] 2 = true := by
  decide

private theorem row_061 :
    checkRow rankTree SevenColumn.prefixPredecessors [9,3,16,16,12] 2 = true := by
  decide

private theorem row_062 :
    checkRow rankTree SevenColumn.prefixPredecessors [9,3,16,16,15] 2 = true := by
  decide

private theorem row_063 :
    checkRow rankTree SevenColumn.prefixPredecessors [9,3,16,16,17] 2 = true := by
  decide

private theorem row_064 :
    checkRow rankTree SevenColumn.prefixPredecessors [9,8,2,2,11] 3 = true := by
  decide

private theorem row_065 :
    checkRow rankTree SevenColumn.prefixPredecessors [9,8,2,2,13] 3 = true := by
  decide

private theorem row_066 :
    checkRow rankTree SevenColumn.prefixPredecessors [9,8,2,2,15] 3 = true := by
  decide

private theorem row_067 :
    checkRow rankTree SevenColumn.prefixPredecessors [9,8,2,2,17] 3 = true := by
  decide

private theorem row_068 :
    checkRow rankTree SevenColumn.prefixPredecessors [9,8,2,7,1] 3 = true := by
  decide

private theorem row_069 :
    checkRow rankTree SevenColumn.prefixPredecessors [9,8,2,7,3] 3 = true := by
  decide

private theorem row_070 :
    checkRow rankTree SevenColumn.prefixPredecessors [9,8,2,7,5] 3 = true := by
  decide

private theorem row_071 :
    checkRow rankTree SevenColumn.prefixPredecessors [9,8,2,7,7] 3 = true := by
  decide

private theorem row_072 :
    checkRow rankTree SevenColumn.prefixPredecessors [9,8,6,17,0] 3 = true := by
  decide

private theorem row_073 :
    checkRow rankTree SevenColumn.prefixPredecessors [9,8,6,17,2] 3 = true := by
  decide

private theorem row_074 :
    checkRow rankTree SevenColumn.prefixPredecessors [9,8,6,17,5] 3 = true := by
  decide

private theorem row_075 :
    checkRow rankTree SevenColumn.prefixPredecessors [9,8,6,17,7] 3 = true := by
  decide

private theorem row_076 :
    checkRow rankTree SevenColumn.prefixPredecessors [18,7,4,5,15] 4 = true := by
  decide

private theorem row_077 :
    checkRow rankTree SevenColumn.prefixPredecessors [18,7,4,14,2] 4 = true := by
  decide

private theorem row_078 :
    checkRow rankTree SevenColumn.prefixPredecessors [18,7,4,14,6] 4 = true := by
  decide

private theorem row_079 :
    checkRow rankTree SevenColumn.prefixPredecessors [18,7,4,14,11] 4 = true := by
  decide

private theorem row_080 :
    checkRow rankTree SevenColumn.prefixPredecessors [18,7,4,14,15] 4 = true := by
  decide

private theorem row_081 :
    checkRow rankTree SevenColumn.prefixPredecessors [18,7,13,5,2] 3 = true := by
  decide

private theorem row_082 :
    checkRow rankTree SevenColumn.prefixPredecessors [18,7,13,5,6] 3 = true := by
  decide

private theorem row_083 :
    checkRow rankTree SevenColumn.prefixPredecessors [18,7,13,5,11] 3 = true := by
  decide

private theorem row_084 :
    checkRow rankTree SevenColumn.prefixPredecessors [18,7,13,5,15] 3 = true := by
  decide

private theorem row_085 :
    checkRow rankTree SevenColumn.prefixPredecessors [18,7,13,14,2] 3 = true := by
  decide

private theorem row_086 :
    checkRow rankTree SevenColumn.prefixPredecessors [18,7,13,14,6] 3 = true := by
  decide

private theorem row_087 :
    checkRow rankTree SevenColumn.prefixPredecessors [18,7,13,14,11] 3 = true := by
  decide

private theorem row_088 :
    checkRow rankTree SevenColumn.prefixPredecessors [18,7,13,14,15] 3 = true := by
  decide

private theorem row_089 :
    checkRow rankTree SevenColumn.prefixPredecessors [18,16,4,5,2] 4 = true := by
  decide

private theorem row_090 :
    checkRow rankTree SevenColumn.prefixPredecessors [18,16,4,5,6] 4 = true := by
  decide

private theorem row_091 :
    checkRow rankTree SevenColumn.prefixPredecessors [18,16,4,5,11] 4 = true := by
  decide

private theorem row_092 :
    checkRow rankTree SevenColumn.prefixPredecessors [18,16,4,5,15] 4 = true := by
  decide

private theorem row_093 :
    checkRow rankTree SevenColumn.prefixPredecessors [18,16,4,14,2] 4 = true := by
  decide

private theorem row_094 :
    checkRow rankTree SevenColumn.prefixPredecessors [18,16,4,14,6] 4 = true := by
  decide

private theorem row_095 :
    checkRow rankTree SevenColumn.prefixPredecessors [18,16,4,14,11] 4 = true := by
  decide

private theorem row_096 :
    checkRow rankTree SevenColumn.prefixPredecessors [18,16,4,14,15] 4 = true := by
  decide

private theorem row_097 :
    checkRow rankTree SevenColumn.prefixPredecessors [18,16,13,14,2] 4 = true := by
  decide

private theorem row_098 :
    checkRow rankTree SevenColumn.prefixPredecessors [18,16,13,14,6] 4 = true := by
  decide

private theorem row_099 :
    checkRow rankTree SevenColumn.prefixPredecessors [18,16,13,14,11] 4 = true := by
  decide

private theorem row_100 :
    checkRow rankTree SevenColumn.prefixPredecessors [18,16,13,14,15] 4 = true := by
  decide

theorem checked_rows : CheckedRows rankTree SevenColumn.prefixPredecessors := by
  exact ⟨⟨⟨⟨⟨⟨⟨True.intro, row_000, True.intro⟩, row_001, ⟨True.intro, row_002, True.intro⟩⟩, row_003, ⟨⟨True.intro, row_004, True.intro⟩, row_005, True.intro⟩⟩, row_006, ⟨⟨⟨True.intro, row_007, True.intro⟩, row_008, True.intro⟩, row_009, ⟨⟨True.intro, row_010, True.intro⟩, row_011, True.intro⟩⟩⟩, row_012, ⟨⟨⟨⟨True.intro, row_013, True.intro⟩, row_014, ⟨True.intro, row_015, True.intro⟩⟩, row_016, ⟨⟨True.intro, row_017, True.intro⟩, row_018, True.intro⟩⟩, row_019, ⟨⟨⟨True.intro, row_020, True.intro⟩, row_021, True.intro⟩, row_022, ⟨⟨True.intro, row_023, True.intro⟩, row_024, True.intro⟩⟩⟩⟩, row_025, ⟨⟨⟨⟨⟨True.intro, row_026, True.intro⟩, row_027, ⟨True.intro, row_028, True.intro⟩⟩, row_029, ⟨⟨True.intro, row_030, True.intro⟩, row_031, True.intro⟩⟩, row_032, ⟨⟨⟨True.intro, row_033, True.intro⟩, row_034, True.intro⟩, row_035, ⟨⟨True.intro, row_036, True.intro⟩, row_037, True.intro⟩⟩⟩, row_038, ⟨⟨⟨⟨True.intro, row_039, True.intro⟩, row_040, True.intro⟩, row_041, ⟨⟨True.intro, row_042, True.intro⟩, row_043, True.intro⟩⟩, row_044, ⟨⟨⟨True.intro, row_045, True.intro⟩, row_046, True.intro⟩, row_047, ⟨⟨True.intro, row_048, True.intro⟩, row_049, True.intro⟩⟩⟩⟩⟩, row_050, ⟨⟨⟨⟨⟨⟨True.intro, row_051, True.intro⟩, row_052, ⟨True.intro, row_053, True.intro⟩⟩, row_054, ⟨⟨True.intro, row_055, True.intro⟩, row_056, True.intro⟩⟩, row_057, ⟨⟨⟨True.intro, row_058, True.intro⟩, row_059, True.intro⟩, row_060, ⟨⟨True.intro, row_061, True.intro⟩, row_062, True.intro⟩⟩⟩, row_063, ⟨⟨⟨⟨True.intro, row_064, True.intro⟩, row_065, ⟨True.intro, row_066, True.intro⟩⟩, row_067, ⟨⟨True.intro, row_068, True.intro⟩, row_069, True.intro⟩⟩, row_070, ⟨⟨⟨True.intro, row_071, True.intro⟩, row_072, True.intro⟩, row_073, ⟨⟨True.intro, row_074, True.intro⟩, row_075, True.intro⟩⟩⟩⟩, row_076, ⟨⟨⟨⟨⟨True.intro, row_077, True.intro⟩, row_078, ⟨True.intro, row_079, True.intro⟩⟩, row_080, ⟨⟨True.intro, row_081, True.intro⟩, row_082, True.intro⟩⟩, row_083, ⟨⟨⟨True.intro, row_084, True.intro⟩, row_085, True.intro⟩, row_086, ⟨⟨True.intro, row_087, True.intro⟩, row_088, True.intro⟩⟩⟩, row_089, ⟨⟨⟨⟨True.intro, row_090, True.intro⟩, row_091, True.intro⟩, row_092, ⟨⟨True.intro, row_093, True.intro⟩, row_094, True.intro⟩⟩, row_095, ⟨⟨⟨True.intro, row_096, True.intro⟩, row_097, True.intro⟩, row_098, ⟨⟨True.intro, row_099, True.intro⟩, row_100, True.intro⟩⟩⟩⟩⟩⟩

theorem checked_widths :
    rankTree.All (fun w _r => w.length = 5 ∧ shortWidthConflict w = true) := by decide

theorem checked_initials : cutRoots.all (checkInitial rankTree 4) = true := by decide

private theorem conflict_width_seven (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 5 ≤ L)
    (hconf : shortWidthConflict (wordPrefix q 5) = true) : 7 ≤ L := by
  change decide
    ((q 0 ≠ q 4 ∨ q 1 ≠ q 3 ∨ q 2 % 2 ≠ 0) ∧
      (q 1 ≠ q 4 ∨ q 2 ≠ q 3)) = true at hconf
  have hc := of_decide_eq_true hconf
  by_cases hwide : 7 ≤ L
  · exact hwide
  · have hcases : L = 5 ∨ L = 6 := by omega
    rcases hcases with hfive | hsix
    · have hs0 := ha.2.2.2.1 0 (by omega)
      have hs1 := ha.2.2.2.1 1 (by omega)
      have he0 : q 0 = q 4 := by simpa only [hfive] using hs0
      have he1 : q 1 = q 3 := by simpa only [hfive] using hs1
      have he2 : q 2 % 2 = 0 :=
        ha.2.2.2.2 2 (by omega) (by omega)
      rcases hc.1 with h | h | h
      · exact False.elim (h he0)
      · exact False.elim (h he1)
      · exact False.elim (h he2)
    · have hs1 := ha.2.2.2.1 1 (by omega)
      have hs2 := ha.2.2.2.1 2 (by omega)
      have he1 : q 1 = q 4 := by simpa only [hsix] using hs1
      have he2 : q 2 = q 3 := by simpa only [hsix] using hs2
      rcases hc.2 with h | h
      · exact False.elim (h he1)
      · exact False.elim (h he2)

theorem numeric_time_le_rank (tree : RankTree)
    (hrows : CheckedRows tree SevenColumn.prefixPredecessors)
    (hwidths : tree.All (fun w _r => w.length = 5 ∧ shortWidthConflict w = true))
    (n : Nat) (hn : 0 < n) (t : Nat) :
    ∀ (d : Nat → Nat) (L r : Nat),
      Canonical (orbit n t) d L → 5 ≤ L →
      lookup tree (wordPrefix (columnSum d L) 5) = some r →
      t ≤ r := by
  induction t with
  | zero =>
      intro _d _L r _hd _hL _hr
      exact Nat.zero_le r
  | succ t ih =>
      intro d L r hd hL hr
      have haTarget : Admissible L (columnSum d L) :=
        NormalizationBridge.canonical_admissible (orbit n (t+1)) d L hd
      have hL7 := conflict_width_seven (columnSum d L) L haTarget hL (lookup_all hwidths hr).2
      obtain ⟨e,W,he⟩ := canonical_exists (orbit n t) (orbit_positive n hn t)
      let q : Nat → Nat := columnSum e W
      have ha : Admissible W q :=
        NormalizationBridge.canonical_admissible (orbit n t) e W he
      obtain ⟨f,hf,hrep⟩ := representation_next (orbit n t) e q W he
        (fun _ _ => rfl)
      have hdStep : Canonical (step (orbit n t)) d L := hd
      obtain ⟨hw,hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
        (step (orbit n t)) f d (nextWidth q W) L hf hdStep
      have hW6 : 6 ≤ W := by
        unfold nextWidth at hw
        split at hw <;> omega
      have hagree (i : Nat) (hi : i < L) :
          nextColumns q W i = columnSum d L i :=
        (hrep i (by omega)).symm.trans (hcols i (by omega))
      have hprefix :
          wordPrefix (nextColumns q W) 5 = wordPrefix (columnSum d L) 5 := by
        change [nextColumns q W 0, nextColumns q W 1, nextColumns q W 2,
            nextColumns q W 3, nextColumns q W 4] =
          [columnSum d L 0, columnSum d L 1, columnSum d L 2,
            columnSum d L 3, columnSum d L 4]
        rw [hagree 0 (by omega), hagree 1 (by omega), hagree 2 (by omega),
          hagree 3 (by omega), hagree 4 (by omega)]
      have hmem : wordPrefix q 5 ∈
          SevenColumn.prefixPredecessors (wordPrefix (columnSum d L) 5) := by
        rw [← hprefix]
        exact actual_mem_prefixPredecessors q W 5 ha (by decide) (by omega)
      obtain ⟨s,hs,hsr⟩ := checkedRows_closed hrows hr hmem
      have htime : t ≤ s := ih e W s he (by omega) hs
      omega

theorem numeric_after_five_no_cut_prefix
    (n t : Nat) (hn : 0 < n) (ht : 5 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hL : 5 ≤ L) : ¬ (wordPrefix (columnSum d L) 5 ∈ cutRoots) := by
  intro hbad
  have hc := (List.all_eq_true.mp checked_initials) (wordPrefix (columnSum d L) 5) hbad
  obtain ⟨r,hr,hr4⟩ := checkInitial_sound hc
  have htime := numeric_time_le_rank rankTree checked_rows checked_widths n hn t d L r hd hL hr
  omega

theorem checked_remaining_rows :
    remainingCases.all (fun item => (SevenColumn.prefixPredecessors item.1).all
      (fun q => decide (q ∈ cutRoots ∨
        q ∈ GrandparentNongrowthFiveCuts.cutRoots ∨ q ∈ item.2))) = true := by decide

private theorem row_sound (p q : Word) (options : List Word)
    (hp : (p,options) ∈ remainingCases)
    (hq : q ∈ SevenColumn.prefixPredecessors p) :
    q ∈ cutRoots ∨ q ∈ GrandparentNongrowthFiveCuts.cutRoots ∨ q ∈ options := by
  exact of_decide_eq_true
    ((List.all_eq_true.mp ((List.all_eq_true.mp checked_remaining_rows)
      (p,options) hp)) q hq)

private theorem target_mem (p : Word) (options : List Word)
    (hp : (p,options) ∈ remainingCases) :
    p ∈ GrandparentNongrowthFiveCuts.growthTargets := by
  have checked : remainingCases.all (fun item => decide
      (item.1 ∈ GrandparentNongrowthFiveCuts.growthTargets)) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp checked) (p,options) hp)

/-- The seven alternatives describe the supplied SAME canonical predecessor. -/
theorem numeric_after_six_remaining
    (n t : Nat) (hn : 0 < n) (ht : 6 ≤ t)
    (e d : Nat → Nat) (W L : Nat)
    (he : Canonical (orbit n (t-1)) e W) (hd : Canonical (orbit n t) d L)
    (hL : 5 ≤ L) (p : Word) (options : List Word)
    (hp : (p,options) ∈ remainingCases)
    (hcurrent : wordPrefix (columnSum d L) 5 = p) :
    6 ≤ W ∧ wordPrefix (columnSum e W) 5 ∈ options ∧
      carry (columnSum e W) W = 1 ∧ L = W+1 := by
  have htarget : wordPrefix (columnSum d L) 5 ∈
      GrandparentNongrowthFiveCuts.growthTargets := by
    rw [hcurrent]
    exact target_mem p options hp
  obtain ⟨hW6,_hhead,hg,hwidth⟩ :=
    GrandparentNongrowthFiveCuts.numeric_after_four_growth
      n t hn (by omega) e d W L he hd hL htarget
  have hshift : t-1+1 = t := by omega
  have hstep : step (orbit n (t-1)) = orbit n t := by
    change orbit n (t-1+1) = orbit n t
    rw [hshift]
  have hdStep : Canonical (step (orbit n (t-1))) d L := by
    rw [hstep]
    exact hd
  let q : Nat → Nat := columnSum e W
  have ha : Admissible W q :=
    NormalizationBridge.canonical_admissible (orbit n (t-1)) e W he
  obtain ⟨f,hf,hrep⟩ := representation_next
    (orbit n (t-1)) e q W he (fun _ _ => rfl)
  obtain ⟨hw,hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step (orbit n (t-1))) f d (nextWidth q W) L hf hdStep
  have hagree (i : Nat) (hi : i < L) :
      nextColumns q W i = columnSum d L i :=
    (hrep i (by omega)).symm.trans (hcols i (by omega))
  have hprefix : wordPrefix (nextColumns q W) 5 = wordPrefix (columnSum d L) 5 := by
    change [nextColumns q W 0,nextColumns q W 1,nextColumns q W 2,
      nextColumns q W 3,nextColumns q W 4] =
      [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4]
    rw [hagree 0 (by omega),hagree 1 (by omega),hagree 2 (by omega),
      hagree 3 (by omega),hagree 4 (by omega)]
  have hmem : wordPrefix q 5 ∈ SevenColumn.prefixPredecessors p := by
    rw [← hcurrent,← hprefix]
    exact actual_mem_prefixPredecessors q W 5 ha (by decide) (by omega)
  have hcut := numeric_after_five_no_cut_prefix n (t-1) hn (by omega) e W he (by omega)
  have hold := GrandparentNongrowthFiveCuts.numeric_after_three_no_cut_prefix
    n (t-1) hn (by omega) e W he (by omega)
  have hremain : wordPrefix q 5 ∈ options := by
    rcases row_sound p (wordPrefix q 5) options hp hmem with hbad | hbad | hgood
    · exact False.elim (hcut hbad)
    · exact False.elim (hold hbad)
    · exact hgood
  exact ⟨hW6,hremain,hg,hwidth⟩

#print axioms checked_rows
#print axioms checked_widths
#print axioms checked_initials
#print axioms numeric_time_le_rank
#print axioms numeric_after_five_no_cut_prefix
#print axioms checked_remaining_rows
#print axioms numeric_after_six_remaining
end P196.Direct196Nongrowth.EarlierFiveAncestryCuts
