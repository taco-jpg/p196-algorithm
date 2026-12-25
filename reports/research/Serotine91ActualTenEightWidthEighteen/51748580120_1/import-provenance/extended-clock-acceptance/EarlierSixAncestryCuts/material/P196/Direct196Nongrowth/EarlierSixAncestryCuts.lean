import P196.Direct196Nongrowth.EarlierFiveAncestryCuts

/-! Saved six-column ancestry refinements.
Exactly 91 new complete inverse rows are checked. The two borrowed six words
[1,2,18,16,17,0] and [1,2,18,16,17,5] reuse the same five-prefix rank-zero
node from EarlierFiveAncestryCuts; its inverse proof is not evaluated again.
All case refinements concern a supplied SAME canonical predecessor.
No actual196 all-time exclusion or future-history hypothesis is asserted. -/
namespace P196.Direct196Nongrowth.EarlierSixAncestryCuts
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def newRankTree : RankTree :=
  (RankTree.node 66742580 [7,18,2,12,9,7] 0
  (RankTree.node 56667741 [3,16,15,15,6,13] 1
  (RankTree.node 52771617 [2,5,17,14,14,10] 1
  (RankTree.node 51270452 [1,13,7,17,7,16] 0
  (RankTree.node 49986439 [1,3,10,13,11,4] 0
  (RankTree.node 49986434 [1,3,10,13,10,18] 0
  (RankTree.node 49912178 [1,2,18,16,16,14] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 50769721 [1,9,10,17,6,11] 0
  (RankTree.node 50769697 [1,9,10,17,5,6] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 51425470 [1,14,11,9,15,13] 0
  (RankTree.node 51417725 [1,14,10,7,7,1] 0
  (RankTree.node 51417702 [1,14,10,7,5,16] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 51926301 [1,18,8,10,3,4] 0
  (RankTree.node 51918551 [1,18,7,7,13,6] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))
  (RankTree.node 52920140 [2,7,1,8,3,10] 1
  (RankTree.node 52771637 [2,5,17,14,15,11] 1
  (RankTree.node 52771627 [2,5,17,14,15,1] 1
  (RankTree.node 52771626 [2,5,17,14,15,0] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 52920129 [2,7,1,8,2,18] 1
  (RankTree.node 52920128 [2,7,1,8,2,17] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 55659609 [3,9,1,15,14,2] 1
  (RankTree.node 55659563 [3,9,1,15,11,13] 1
  (RankTree.node 55371218 [3,6,16,14,16,12] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 55674739 [3,9,4,0,12,8] 1
  RankTree.empty
  RankTree.empty))))
  (RankTree.node 58794398 [4,14,2,16,7,0] 2
  (RankTree.node 58490514 [4,11,15,10,11,2] 1
  (RankTree.node 58490495 [4,11,15,10,10,2] 2
  (RankTree.node 58490494 [4,11,15,10,10,1] 2
  (RankTree.node 56682917 [3,16,18,0,7,8] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 58490513 [4,11,15,10,11,1] 1
  (RankTree.node 58490512 [4,11,15,10,11,0] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 58794375 [4,14,2,16,5,15] 2
  (RankTree.node 58490535 [4,11,15,10,12,4] 6
  (RankTree.node 58490515 [4,11,15,10,11,3] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 58794378 [4,14,2,16,5,18] 0
  (RankTree.node 58794376 [4,14,2,16,5,16] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))
  (RankTree.node 64303579 [6,18,8,1,4,17] 2
  (RankTree.node 63720392 [6,13,18,0,14,16] 0
  (RankTree.node 63720298 [6,13,18,0,9,17] 0
  (RankTree.node 63689697 [6,13,13,10,14,6] 4
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 64272978 [6,18,3,11,9,6] 2
  (RankTree.node 64272884 [6,18,3,11,4,7] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 66189994 [7,13,17,1,14,17] 2
  (RankTree.node 66189900 [7,13,17,1,9,18] 0
  (RankTree.node 66159299 [7,13,12,11,14,7] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 66742486 [7,18,2,12,4,8] 0
  RankTree.empty
  RankTree.empty)))))
  (RankTree.node 86377018 [15,16,15,4,9,16] 1
  (RankTree.node 70419066 [9,8,6,12,12,12] 3
  (RankTree.node 69804825 [9,3,12,2,3,3] 2
  (RankTree.node 69804788 [9,3,12,2,1,4] 3
  (RankTree.node 69804784 [9,3,12,2,1,0] 0
  (RankTree.node 66773181 [7,18,7,2,4,18] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 69804824 [9,3,12,2,3,2] 1
  (RankTree.node 69804789 [9,3,12,2,1,5] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 69804870 [9,3,12,2,5,10] 7
  (RankTree.node 69804829 [9,3,12,2,3,7] 3
  (RankTree.node 69804828 [9,3,12,2,3,6] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 70419065 [9,8,6,12,12,11] 3
  (RankTree.node 70419034 [9,8,6,12,10,18] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))
  (RankTree.node 81376083 [13,16,8,2,9,14] 3
  (RankTree.node 70419111 [9,8,6,12,15,0] 3
  (RankTree.node 70419071 [9,8,6,12,12,17] 1
  (RankTree.node 70419070 [9,8,6,12,12,16] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 80264925 [13,7,17,2,9,14] 1
  (RankTree.node 80203194 [13,7,8,2,9,14] 5
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 85204129 [15,7,15,4,9,16] 3
  (RankTree.node 85142398 [15,7,6,4,9,16] 3
  (RankTree.node 81437814 [13,16,17,2,9,14] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 86315287 [15,16,6,4,9,16] 1
  RankTree.empty
  RankTree.empty))))
  (RankTree.node 92557361 [18,7,4,5,11,1] 8
  (RankTree.node 92557270 [18,7,4,5,6,5] 2
  (RankTree.node 92557198 [18,7,4,5,2,9] 4
  (RankTree.node 92557190 [18,7,4,5,2,1] 1
  (RankTree.node 92557189 [18,7,4,5,2,0] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 92557269 [18,7,4,5,6,4] 2
  (RankTree.node 92557199 [18,7,4,5,2,10] 4
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 92557279 [18,7,4,5,6,14] 4
  (RankTree.node 92557278 [18,7,4,5,6,13] 3
  (RankTree.node 92557271 [18,7,4,5,6,6] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 92557360 [18,7,4,5,11,0] 8
  (RankTree.node 92557280 [18,7,4,5,6,15] 4
  RankTree.empty
  RankTree.empty)
  RankTree.empty)))
  (RankTree.node 93791898 [18,16,13,5,6,13] 2
  (RankTree.node 93791889 [18,16,13,5,6,4] 4
  (RankTree.node 93791827 [18,16,13,5,2,18] 1
  (RankTree.node 92557378 [18,7,4,5,11,18] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 93791891 [18,16,13,5,6,6] 4
  (RankTree.node 93791890 [18,16,13,5,6,5] 4
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 93791980 [18,16,13,5,11,0] 0
  (RankTree.node 93791900 [18,16,13,5,6,15] 2
  (RankTree.node 93791899 [18,16,13,5,6,14] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 93791981 [18,16,13,5,11,1] 4
  RankTree.empty
  RankTree.empty))))))

def shallowCases : List (Word × List Word) := [([9,16,11,9,7,2],[[18,7,4,5,11,0],[18,7,4,5,11,9],[18,16,13,5,2,0],[18,16,13,5,11,9]]),([9,16,11,9,7,11],[[18,7,4,5,2,18],[18,16,13,5,2,9],[18,16,13,5,11,18]]),([9,16,11,9,7,3],[[18,7,4,5,11,1],[18,7,4,5,11,10],[18,16,13,5,2,1],[18,16,13,5,2,10],[18,16,13,5,11,10]]),([9,16,11,9,7,12],[[18,16,13,5,2,9]]),([9,16,11,9,11,10],[[18,16,13,5,15,4],[18,16,13,5,15,13]]),([9,16,11,9,11,11],[[18,16,13,5,15,5],[18,16,13,5,15,14]]),([9,16,11,9,11,12],[[18,16,13,5,15,6],[18,16,13,5,15,15]])]

def deepCases : List (Word × List Word) := [([9,16,11,9,7,2],[[18,7,4,5,11,9],[18,16,13,5,2,0],[18,16,13,5,11,9]]),([9,16,11,9,7,11],[[18,7,4,5,2,18],[18,16,13,5,2,9],[18,16,13,5,11,18]]),([9,16,11,9,7,3],[[18,7,4,5,11,10],[18,16,13,5,2,1],[18,16,13,5,2,10],[18,16,13,5,11,10]]),([9,16,11,9,7,12],[[18,16,13,5,2,9]]),([9,16,11,9,11,10],[[18,16,13,5,15,4],[18,16,13,5,15,13]]),([9,16,11,9,11,11],[[18,16,13,5,15,5],[18,16,13,5,15,14]]),([9,16,11,9,11,12],[[18,16,13,5,15,6],[18,16,13,5,15,15]])]

def mixedLookup (w : Word) : Option Nat :=
  match lookup EarlierFiveAncestryCuts.rankTree (w.take 5) with
  | some r => some r
  | none => lookup newRankTree w

def mixedBelow (r : Nat) (w : Word) : Bool :=
  match mixedLookup w with
  | none => false
  | some s => decide (s < r)

def checkNewRow (p : Word) (r : Nat) : Bool :=
  (SevenColumn.prefixPredecessors p).all (mixedBelow r)

private theorem row_000 :
    checkNewRow [1,2,18,16,16,14] 0 = true := by
  decide

private theorem row_001 :
    checkNewRow [1,3,10,13,10,18] 0 = true := by
  decide

private theorem row_002 :
    checkNewRow [1,3,10,13,11,4] 0 = true := by
  decide

private theorem row_003 :
    checkNewRow [1,9,10,17,5,6] 0 = true := by
  decide

private theorem row_004 :
    checkNewRow [1,9,10,17,6,11] 0 = true := by
  decide

private theorem row_005 :
    checkNewRow [1,13,7,17,7,16] 0 = true := by
  decide

private theorem row_006 :
    checkNewRow [1,14,10,7,5,16] 0 = true := by
  decide

private theorem row_007 :
    checkNewRow [1,14,10,7,7,1] 0 = true := by
  decide

private theorem row_008 :
    checkNewRow [1,14,11,9,15,13] 0 = true := by
  decide

private theorem row_009 :
    checkNewRow [1,18,7,7,13,6] 0 = true := by
  decide

private theorem row_010 :
    checkNewRow [1,18,8,10,3,4] 0 = true := by
  decide

private theorem row_011 :
    checkNewRow [2,5,17,14,14,10] 1 = true := by
  decide

private theorem row_012 :
    checkNewRow [2,5,17,14,15,0] 0 = true := by
  decide

private theorem row_013 :
    checkNewRow [2,5,17,14,15,1] 1 = true := by
  decide

private theorem row_014 :
    checkNewRow [2,5,17,14,15,11] 1 = true := by
  decide

private theorem row_015 :
    checkNewRow [2,7,1,8,2,17] 1 = true := by
  decide

private theorem row_016 :
    checkNewRow [2,7,1,8,2,18] 1 = true := by
  decide

private theorem row_017 :
    checkNewRow [2,7,1,8,3,10] 1 = true := by
  decide

private theorem row_018 :
    checkNewRow [3,6,16,14,16,12] 1 = true := by
  decide

private theorem row_019 :
    checkNewRow [3,9,1,15,11,13] 1 = true := by
  decide

private theorem row_020 :
    checkNewRow [3,9,1,15,14,2] 1 = true := by
  decide

private theorem row_021 :
    checkNewRow [3,9,4,0,12,8] 1 = true := by
  decide

private theorem row_022 :
    checkNewRow [3,16,15,15,6,13] 1 = true := by
  decide

private theorem row_023 :
    checkNewRow [3,16,18,0,7,8] 1 = true := by
  decide

private theorem row_024 :
    checkNewRow [4,11,15,10,10,1] 2 = true := by
  decide

private theorem row_025 :
    checkNewRow [4,11,15,10,10,2] 2 = true := by
  decide

private theorem row_026 :
    checkNewRow [4,11,15,10,11,0] 0 = true := by
  decide

private theorem row_027 :
    checkNewRow [4,11,15,10,11,1] 1 = true := by
  decide

private theorem row_028 :
    checkNewRow [4,11,15,10,11,2] 1 = true := by
  decide

private theorem row_029 :
    checkNewRow [4,11,15,10,11,3] 2 = true := by
  decide

private theorem row_030 :
    checkNewRow [4,11,15,10,12,4] 6 = true := by
  decide

private theorem row_031 :
    checkNewRow [4,14,2,16,5,15] 2 = true := by
  decide

private theorem row_032 :
    checkNewRow [4,14,2,16,5,16] 2 = true := by
  decide

private theorem row_033 :
    checkNewRow [4,14,2,16,5,18] 0 = true := by
  decide

private theorem row_034 :
    checkNewRow [4,14,2,16,7,0] 2 = true := by
  decide

private theorem row_035 :
    checkNewRow [6,13,13,10,14,6] 4 = true := by
  decide

private theorem row_036 :
    checkNewRow [6,13,18,0,9,17] 0 = true := by
  decide

private theorem row_037 :
    checkNewRow [6,13,18,0,14,16] 0 = true := by
  decide

private theorem row_038 :
    checkNewRow [6,18,3,11,4,7] 2 = true := by
  decide

private theorem row_039 :
    checkNewRow [6,18,3,11,9,6] 2 = true := by
  decide

private theorem row_040 :
    checkNewRow [6,18,8,1,4,17] 2 = true := by
  decide

private theorem row_041 :
    checkNewRow [7,13,12,11,14,7] 2 = true := by
  decide

private theorem row_042 :
    checkNewRow [7,13,17,1,9,18] 0 = true := by
  decide

private theorem row_043 :
    checkNewRow [7,13,17,1,14,17] 2 = true := by
  decide

private theorem row_044 :
    checkNewRow [7,18,2,12,4,8] 0 = true := by
  decide

private theorem row_045 :
    checkNewRow [7,18,2,12,9,7] 0 = true := by
  decide

private theorem row_046 :
    checkNewRow [7,18,7,2,4,18] 0 = true := by
  decide

private theorem row_047 :
    checkNewRow [9,3,12,2,1,0] 0 = true := by
  decide

private theorem row_048 :
    checkNewRow [9,3,12,2,1,4] 3 = true := by
  decide

private theorem row_049 :
    checkNewRow [9,3,12,2,1,5] 3 = true := by
  decide

private theorem row_050 :
    checkNewRow [9,3,12,2,3,2] 1 = true := by
  decide

private theorem row_051 :
    checkNewRow [9,3,12,2,3,3] 2 = true := by
  decide

private theorem row_052 :
    checkNewRow [9,3,12,2,3,6] 2 = true := by
  decide

private theorem row_053 :
    checkNewRow [9,3,12,2,3,7] 3 = true := by
  decide

private theorem row_054 :
    checkNewRow [9,3,12,2,5,10] 7 = true := by
  decide

private theorem row_055 :
    checkNewRow [9,8,6,12,10,18] 0 = true := by
  decide

private theorem row_056 :
    checkNewRow [9,8,6,12,12,11] 3 = true := by
  decide

private theorem row_057 :
    checkNewRow [9,8,6,12,12,12] 3 = true := by
  decide

private theorem row_058 :
    checkNewRow [9,8,6,12,12,16] 1 = true := by
  decide

private theorem row_059 :
    checkNewRow [9,8,6,12,12,17] 1 = true := by
  decide

private theorem row_060 :
    checkNewRow [9,8,6,12,15,0] 3 = true := by
  decide

private theorem row_061 :
    checkNewRow [13,7,8,2,9,14] 5 = true := by
  decide

private theorem row_062 :
    checkNewRow [13,7,17,2,9,14] 1 = true := by
  decide

private theorem row_063 :
    checkNewRow [13,16,8,2,9,14] 3 = true := by
  decide

private theorem row_064 :
    checkNewRow [13,16,17,2,9,14] 3 = true := by
  decide

private theorem row_065 :
    checkNewRow [15,7,6,4,9,16] 3 = true := by
  decide

private theorem row_066 :
    checkNewRow [15,7,15,4,9,16] 3 = true := by
  decide

private theorem row_067 :
    checkNewRow [15,16,6,4,9,16] 1 = true := by
  decide

private theorem row_068 :
    checkNewRow [15,16,15,4,9,16] 1 = true := by
  decide

private theorem row_069 :
    checkNewRow [18,7,4,5,2,0] 1 = true := by
  decide

private theorem row_070 :
    checkNewRow [18,7,4,5,2,1] 1 = true := by
  decide

private theorem row_071 :
    checkNewRow [18,7,4,5,2,9] 4 = true := by
  decide

private theorem row_072 :
    checkNewRow [18,7,4,5,2,10] 4 = true := by
  decide

private theorem row_073 :
    checkNewRow [18,7,4,5,6,4] 2 = true := by
  decide

private theorem row_074 :
    checkNewRow [18,7,4,5,6,5] 2 = true := by
  decide

private theorem row_075 :
    checkNewRow [18,7,4,5,6,6] 3 = true := by
  decide

private theorem row_076 :
    checkNewRow [18,7,4,5,6,13] 3 = true := by
  decide

private theorem row_077 :
    checkNewRow [18,7,4,5,6,14] 4 = true := by
  decide

private theorem row_078 :
    checkNewRow [18,7,4,5,6,15] 4 = true := by
  decide

private theorem row_079 :
    checkNewRow [18,7,4,5,11,0] 8 = true := by
  decide

private theorem row_080 :
    checkNewRow [18,7,4,5,11,1] 8 = true := by
  decide

private theorem row_081 :
    checkNewRow [18,7,4,5,11,18] 0 = true := by
  decide

private theorem row_082 :
    checkNewRow [18,16,13,5,2,18] 1 = true := by
  decide

private theorem row_083 :
    checkNewRow [18,16,13,5,6,4] 4 = true := by
  decide

private theorem row_084 :
    checkNewRow [18,16,13,5,6,5] 4 = true := by
  decide

private theorem row_085 :
    checkNewRow [18,16,13,5,6,6] 4 = true := by
  decide

private theorem row_086 :
    checkNewRow [18,16,13,5,6,13] 2 = true := by
  decide

private theorem row_087 :
    checkNewRow [18,16,13,5,6,14] 2 = true := by
  decide

private theorem row_088 :
    checkNewRow [18,16,13,5,6,15] 2 = true := by
  decide

private theorem row_089 :
    checkNewRow [18,16,13,5,11,0] 0 = true := by
  decide

private theorem row_090 :
    checkNewRow [18,16,13,5,11,1] 4 = true := by
  decide

theorem checked_new_rows :
    newRankTree.All (fun p r => checkNewRow p r = true) := by
  exact ⟨⟨⟨⟨⟨⟨⟨True.intro, row_000, True.intro⟩, row_001, True.intro⟩, row_002, ⟨⟨True.intro, row_003, True.intro⟩, row_004, True.intro⟩⟩, row_005, ⟨⟨⟨True.intro, row_006, True.intro⟩, row_007, True.intro⟩, row_008, ⟨⟨True.intro, row_009, True.intro⟩, row_010, True.intro⟩⟩⟩, row_011, ⟨⟨⟨⟨True.intro, row_012, True.intro⟩, row_013, True.intro⟩, row_014, ⟨⟨True.intro, row_015, True.intro⟩, row_016, True.intro⟩⟩, row_017, ⟨⟨⟨True.intro, row_018, True.intro⟩, row_019, True.intro⟩, row_020, ⟨True.intro, row_021, True.intro⟩⟩⟩⟩, row_022, ⟨⟨⟨⟨⟨True.intro, row_023, True.intro⟩, row_024, True.intro⟩, row_025, ⟨⟨True.intro, row_026, True.intro⟩, row_027, True.intro⟩⟩, row_028, ⟨⟨⟨True.intro, row_029, True.intro⟩, row_030, True.intro⟩, row_031, ⟨⟨True.intro, row_032, True.intro⟩, row_033, True.intro⟩⟩⟩, row_034, ⟨⟨⟨⟨True.intro, row_035, True.intro⟩, row_036, True.intro⟩, row_037, ⟨⟨True.intro, row_038, True.intro⟩, row_039, True.intro⟩⟩, row_040, ⟨⟨⟨True.intro, row_041, True.intro⟩, row_042, True.intro⟩, row_043, ⟨True.intro, row_044, True.intro⟩⟩⟩⟩⟩, row_045, ⟨⟨⟨⟨⟨⟨True.intro, row_046, True.intro⟩, row_047, True.intro⟩, row_048, ⟨⟨True.intro, row_049, True.intro⟩, row_050, True.intro⟩⟩, row_051, ⟨⟨⟨True.intro, row_052, True.intro⟩, row_053, True.intro⟩, row_054, ⟨⟨True.intro, row_055, True.intro⟩, row_056, True.intro⟩⟩⟩, row_057, ⟨⟨⟨⟨True.intro, row_058, True.intro⟩, row_059, True.intro⟩, row_060, ⟨⟨True.intro, row_061, True.intro⟩, row_062, True.intro⟩⟩, row_063, ⟨⟨⟨True.intro, row_064, True.intro⟩, row_065, True.intro⟩, row_066, ⟨True.intro, row_067, True.intro⟩⟩⟩⟩, row_068, ⟨⟨⟨⟨⟨True.intro, row_069, True.intro⟩, row_070, True.intro⟩, row_071, ⟨⟨True.intro, row_072, True.intro⟩, row_073, True.intro⟩⟩, row_074, ⟨⟨⟨True.intro, row_075, True.intro⟩, row_076, True.intro⟩, row_077, ⟨⟨True.intro, row_078, True.intro⟩, row_079, True.intro⟩⟩⟩, row_080, ⟨⟨⟨⟨True.intro, row_081, True.intro⟩, row_082, True.intro⟩, row_083, ⟨⟨True.intro, row_084, True.intro⟩, row_085, True.intro⟩⟩, row_086, ⟨⟨⟨True.intro, row_087, True.intro⟩, row_088, True.intro⟩, row_089, ⟨True.intro, row_090, True.intro⟩⟩⟩⟩⟩⟩

theorem checked_new_widths :
    newRankTree.All (fun w _r => w.length = 6 ∧ w ≠ w.reverse) := by
  decide

private theorem mixedBelow_sound {w : Word} {r : Nat}
    (h : mixedBelow r w = true) :
    ∃ s, mixedLookup w = some s ∧ s < r := by
  unfold mixedBelow at h
  split at h
  · contradiction
  · rename_i s hs
    exact ⟨s,hs,of_decide_eq_true h⟩

private theorem new_rows_closed {p q : Word} {r : Nat}
    (hp : lookup newRankTree p = some r)
    (hq : q ∈ SevenColumn.prefixPredecessors p) :
    ∃ s, mixedLookup q = some s ∧ s < r := by
  have hrow := lookup_all checked_new_rows hp
  exact mixedBelow_sound ((List.all_eq_true.mp hrow) q hq)

private theorem nonpal_width_seven (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 6 ≤ L)
    (hne : wordPrefix q 6 ≠ (wordPrefix q 6).reverse) : 7 ≤ L := by
  by_cases hwide : 7 ≤ L
  · exact hwide
  · have hsix : L = 6 := by omega
    have hs0 := ha.2.2.2.1 0 (by omega)
    have hs1 := ha.2.2.2.1 1 (by omega)
    have hs2 := ha.2.2.2.1 2 (by omega)
    have he0 : q 0 = q 5 := by simpa only [hsix] using hs0
    have he1 : q 1 = q 4 := by simpa only [hsix] using hs1
    have he2 : q 2 = q 3 := by simpa only [hsix] using hs2
    apply False.elim
    apply hne
    change [q 0,q 1,q 2,q 3,q 4,q 5] = [q 5,q 4,q 3,q 2,q 1,q 0]
    rw [he0,he1,he2]

/-- The inverse membership comes from this same ordinary canonical predecessor. -/
private theorem canonical_predecessor_six
    (n : Nat) (e d : Nat → Nat) (W L : Nat)
    (hs : Canonical n e W) (ht : Canonical (step n) d L) (hL : 7 ≤ L) :
    6 ≤ W ∧ wordPrefix (columnSum e W) 6 ∈
      SevenColumn.prefixPredecessors (wordPrefix (columnSum d L) 6) := by
  let q : Nat → Nat := columnSum e W
  have ha : Admissible W q := NormalizationBridge.canonical_admissible n e W hs
  obtain ⟨f,hf,hrep⟩ := representation_next n e q W hs (fun _ _ => rfl)
  obtain ⟨hw,hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step n) f d (nextWidth q W) L hf ht
  have hW6 : 6 ≤ W := by
    unfold nextWidth at hw
    split at hw <;> omega
  have hagree (i : Nat) (hi : i < L) :
      nextColumns q W i = columnSum d L i :=
    (hrep i (by omega)).symm.trans (hcols i (by omega))
  have hprefix :
      wordPrefix (nextColumns q W) 6 = wordPrefix (columnSum d L) 6 := by
    change [nextColumns q W 0,nextColumns q W 1,nextColumns q W 2,
        nextColumns q W 3,nextColumns q W 4,nextColumns q W 5] =
      [columnSum d L 0,columnSum d L 1,columnSum d L 2,
        columnSum d L 3,columnSum d L 4,columnSum d L 5]
    rw [hagree 0 (by omega),hagree 1 (by omega),hagree 2 (by omega),
      hagree 3 (by omega),hagree 4 (by omega),hagree 5 (by omega)]
  have hmem : wordPrefix q 6 ∈
      SevenColumn.prefixPredecessors (wordPrefix (columnSum d L) 6) := by
    rw [← hprefix]
    exact actual_mem_prefixPredecessors q W 6 ha (by decide) hW6
  exact ⟨hW6,hmem⟩

/-- Reuse the complete five-prefix bound; descend only through new six rows. -/
theorem numeric_time_le_mixed_rank (n : Nat) (hn : 0 < n) (t : Nat) :
    ∀ (d : Nat → Nat) (L r : Nat),
      Canonical (orbit n t) d L → 6 ≤ L →
      mixedLookup (wordPrefix (columnSum d L) 6) = some r →
      t ≤ r := by
  induction t with
  | zero =>
      intro _d _L r _hd _hL _hr
      exact Nat.zero_le r
  | succ t ih =>
      intro d L r hd hL hr
      cases hold : lookup EarlierFiveAncestryCuts.rankTree
          ((wordPrefix (columnSum d L) 6).take 5) with
      | some s =>
          have heq : s = r := Option.some.inj (by
            simpa only [mixedLookup,hold] using hr)
          have holdFive : lookup EarlierFiveAncestryCuts.rankTree
              (wordPrefix (columnSum d L) 5) = some s := hold
          have htime := EarlierFiveAncestryCuts.numeric_time_le_rank
            EarlierFiveAncestryCuts.rankTree EarlierFiveAncestryCuts.checked_rows
            EarlierFiveAncestryCuts.checked_widths
            n hn (t+1) d L s hd (by omega) holdFive
          omega
      | none =>
          have hnew : lookup newRankTree (wordPrefix (columnSum d L) 6) = some r := by
            simpa only [mixedLookup,hold] using hr
          have haTarget : Admissible L (columnSum d L) :=
            NormalizationBridge.canonical_admissible (orbit n (t+1)) d L hd
          have hstored := lookup_all checked_new_widths hnew
          have hL7 := nonpal_width_seven (columnSum d L) L haTarget hL hstored.2
          obtain ⟨e,W,he⟩ := canonical_exists (orbit n t) (orbit_positive n hn t)
          obtain ⟨hW6,hmem⟩ := canonical_predecessor_six (orbit n t) e d W L he hd hL7
          obtain ⟨s,hs,hsr⟩ := new_rows_closed hnew hmem
          have htime : t ≤ s := ih e W s he hW6 hs
          omega

def mixedAtMost (bound : Nat) (w : Word) : Bool :=
  match mixedLookup w with
  | none => false
  | some r => decide (r ≤ bound)

private theorem mixedAtMost_sound (bound : Nat) (w : Word)
    (h : mixedAtMost bound w = true) :
    ∃ r, mixedLookup w = some r ∧ r ≤ bound := by
  unfold mixedAtMost at h
  split at h
  · contradiction
  · rename_i r hr
    exact ⟨r,hr,of_decide_eq_true h⟩

private theorem mixedAtMost_mono (a b : Nat) (hab : a ≤ b) (w : Word)
    (h : mixedAtMost a w = true) : mixedAtMost b w = true := by
  obtain ⟨r,hr,hra⟩ := mixedAtMost_sound a w h
  unfold mixedAtMost
  rw [hr]
  exact decide_eq_true (Nat.le_trans hra hab)

def checkCase (bound : Nat) (item : Word × List Word) : Bool :=
  (SevenColumn.prefixPredecessors item.1).all (fun q => decide
    (q.take 5 ∈ EarlierFiveAncestryCuts.cutRoots ∨
      q.take 5 ∈ GrandparentNongrowthFiveCuts.cutRoots ∨
      mixedAtMost bound q = true ∨ q ∈ item.2))

private theorem checkCase_mono (a b : Nat) (hab : a ≤ b)
    (item : Word × List Word) (h : checkCase a item = true) :
    checkCase b item = true := by
  unfold checkCase at h ⊢
  apply List.all_eq_true.mpr
  intro q hq
  have hc := of_decide_eq_true ((List.all_eq_true.mp h) q hq)
  apply decide_eq_true
  rcases hc with hc | hc | hc | hc
  · exact Or.inl hc
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr (Or.inl (mixedAtMost_mono a b hab q hc)))
  · exact Or.inr (Or.inr (Or.inr hc))

private theorem case_shallow_0 : checkCase 4 ([9,16,11,9,7,2],[[18,7,4,5,11,0],[18,7,4,5,11,9],[18,16,13,5,2,0],[18,16,13,5,11,9]]) = true := by
  decide

private theorem case_shallow_1 : checkCase 4 ([9,16,11,9,7,11],[[18,7,4,5,2,18],[18,16,13,5,2,9],[18,16,13,5,11,18]]) = true := by
  decide

private theorem case_shallow_2 : checkCase 4 ([9,16,11,9,7,3],[[18,7,4,5,11,1],[18,7,4,5,11,10],[18,16,13,5,2,1],[18,16,13,5,2,10],[18,16,13,5,11,10]]) = true := by
  decide

private theorem case_shallow_3 : checkCase 4 ([9,16,11,9,7,12],[[18,16,13,5,2,9]]) = true := by
  decide

private theorem case_shallow_4 : checkCase 4 ([9,16,11,9,11,10],[[18,16,13,5,15,4],[18,16,13,5,15,13]]) = true := by
  decide

private theorem case_shallow_5 : checkCase 4 ([9,16,11,9,11,11],[[18,16,13,5,15,5],[18,16,13,5,15,14]]) = true := by
  decide

private theorem case_shallow_6 : checkCase 4 ([9,16,11,9,11,12],[[18,16,13,5,15,6],[18,16,13,5,15,15]]) = true := by
  decide

private theorem case_deep_0 : checkCase 8 ([9,16,11,9,7,2],[[18,7,4,5,11,9],[18,16,13,5,2,0],[18,16,13,5,11,9]]) = true := by
  decide

private theorem case_deep_1 : checkCase 8 ([9,16,11,9,7,11],[[18,7,4,5,2,18],[18,16,13,5,2,9],[18,16,13,5,11,18]]) = true := checkCase_mono 4 8 (by decide) ([9,16,11,9,7,11],[[18,7,4,5,2,18],[18,16,13,5,2,9],[18,16,13,5,11,18]]) case_shallow_1

private theorem case_deep_2 : checkCase 8 ([9,16,11,9,7,3],[[18,7,4,5,11,10],[18,16,13,5,2,1],[18,16,13,5,2,10],[18,16,13,5,11,10]]) = true := by
  decide

private theorem case_deep_3 : checkCase 8 ([9,16,11,9,7,12],[[18,16,13,5,2,9]]) = true := checkCase_mono 4 8 (by decide) ([9,16,11,9,7,12],[[18,16,13,5,2,9]]) case_shallow_3

private theorem case_deep_4 : checkCase 8 ([9,16,11,9,11,10],[[18,16,13,5,15,4],[18,16,13,5,15,13]]) = true := checkCase_mono 4 8 (by decide) ([9,16,11,9,11,10],[[18,16,13,5,15,4],[18,16,13,5,15,13]]) case_shallow_4

private theorem case_deep_5 : checkCase 8 ([9,16,11,9,11,11],[[18,16,13,5,15,5],[18,16,13,5,15,14]]) = true := checkCase_mono 4 8 (by decide) ([9,16,11,9,11,11],[[18,16,13,5,15,5],[18,16,13,5,15,14]]) case_shallow_5

private theorem case_deep_6 : checkCase 8 ([9,16,11,9,11,12],[[18,16,13,5,15,6],[18,16,13,5,15,15]]) = true := checkCase_mono 4 8 (by decide) ([9,16,11,9,11,12],[[18,16,13,5,15,6],[18,16,13,5,15,15]]) case_shallow_6

theorem checked_remaining_rows :
    shallowCases.all (checkCase 4) = true ∧ deepCases.all (checkCase 8) = true := by
  constructor
  · apply List.all_eq_true.mpr
    intro item hi
    simp only [shallowCases,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hi
    rcases hi with h | h | h | h | h | h | h
    · subst item
      exact case_shallow_0
    · subst item
      exact case_shallow_1
    · subst item
      exact case_shallow_2
    · subst item
      exact case_shallow_3
    · subst item
      exact case_shallow_4
    · subst item
      exact case_shallow_5
    · subst item
      exact case_shallow_6
  · apply List.all_eq_true.mpr
    intro item hi
    simp only [deepCases,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hi
    rcases hi with h | h | h | h | h | h | h
    · subst item
      exact case_deep_0
    · subst item
      exact case_deep_1
    · subst item
      exact case_deep_2
    · subst item
      exact case_deep_3
    · subst item
      exact case_deep_4
    · subst item
      exact case_deep_5
    · subst item
      exact case_deep_6

private theorem case_sound (bound : Nat) (table : List (Word × List Word))
    (hcases : table.all (checkCase bound) = true)
    (p q : Word) (options : List Word)
    (hp : (p,options) ∈ table) (hq : q ∈ SevenColumn.prefixPredecessors p) :
    q.take 5 ∈ EarlierFiveAncestryCuts.cutRoots ∨
      q.take 5 ∈ GrandparentNongrowthFiveCuts.cutRoots ∨
      mixedAtMost bound q = true ∨ q ∈ options := by
  exact of_decide_eq_true
    ((List.all_eq_true.mp ((List.all_eq_true.mp hcases) (p,options) hp)) q hq)

private theorem numeric_case
    (bound : Nat) (table : List (Word × List Word)) (hbound : 4 ≤ bound)
    (hchecked : table.all (checkCase bound) = true)
    (hshape : table.all (fun item => decide
      (item.1.take 5 ∈ GrandparentNongrowthFiveCuts.growthTargets)) = true)
    (n t : Nat) (hn : 0 < n) (ht : bound+2 ≤ t)
    (e d : Nat → Nat) (W L : Nat)
    (he : Canonical (orbit n (t-1)) e W) (hd : Canonical (orbit n t) d L)
    (hL : 6 ≤ L) (p : Word) (options : List Word)
    (hp : (p,options) ∈ table)
    (hcurrent : wordPrefix (columnSum d L) 6 = p) :
    6 ≤ W ∧ wordPrefix (columnSum e W) 6 ∈ options ∧
      carry (columnSum e W) W = 1 ∧ L = W+1 := by
  have htargetp := of_decide_eq_true
    ((List.all_eq_true.mp hshape) (p,options) hp)
  have hcurrent5 := congrArg (fun w : Word => w.take 5) hcurrent
  change wordPrefix (columnSum d L) 5 = p.take 5 at hcurrent5
  have htarget : wordPrefix (columnSum d L) 5 ∈
      GrandparentNongrowthFiveCuts.growthTargets := by
    rw [hcurrent5]
    exact htargetp
  obtain ⟨hW6,_hhead,hg,hwidth⟩ :=
    GrandparentNongrowthFiveCuts.numeric_after_four_growth
      n t hn (by omega) e d W L he hd (by omega) htarget
  have hshift : t-1+1 = t := by omega
  have hstep : step (orbit n (t-1)) = orbit n t := by
    change orbit n (t-1+1) = orbit n t
    rw [hshift]
  have hdStep : Canonical (step (orbit n (t-1))) d L := by
    rw [hstep]
    exact hd
  obtain ⟨_hW6,hmem⟩ := canonical_predecessor_six
    (orbit n (t-1)) e d W L he hdStep (by omega)
  rw [hcurrent] at hmem
  have hcut := EarlierFiveAncestryCuts.numeric_after_five_no_cut_prefix
    n (t-1) hn (by omega) e W he (by omega)
  have hold := GrandparentNongrowthFiveCuts.numeric_after_three_no_cut_prefix
    n (t-1) hn (by omega) e W he (by omega)
  have hremaining : wordPrefix (columnSum e W) 6 ∈ options := by
    rcases case_sound bound table hchecked p (wordPrefix (columnSum e W) 6)
      options hp hmem with hbad | hbad | hbad | hgood
    · exact False.elim (hcut hbad)
    · exact False.elim (hold hbad)
    · obtain ⟨rank,hr,hrbound⟩ := mixedAtMost_sound bound
        (wordPrefix (columnSum e W) 6) hbad
      have htime := numeric_time_le_mixed_rank
        n hn (t-1) e W rank he hW6 hr
      omega
    · exact hgood
  exact ⟨hW6,hremaining,hg,hwidth⟩

/-- The shallow refinement uses target age six and its SAME supplied predecessor.
Applied at a focused history's t-2 row, this requires the focused age at least eight. -/
theorem numeric_after_six_remaining
    (n t : Nat) (hn : 0 < n) (ht : 6 ≤ t)
    (e d : Nat → Nat) (W L : Nat)
    (he : Canonical (orbit n (t-1)) e W) (hd : Canonical (orbit n t) d L)
    (hL : 6 ≤ L) (p : Word) (options : List Word)
    (hp : (p,options) ∈ shallowCases)
    (hcurrent : wordPrefix (columnSum d L) 6 = p) :
    6 ≤ W ∧ wordPrefix (columnSum e W) 6 ∈ options ∧
      carry (columnSum e W) W = 1 ∧ L = W+1 := by
  exact numeric_case 4 shallowCases (by decide) checked_remaining_rows.1
    (by decide) n t hn ht e d W L he hd hL p options hp hcurrent

/-- Two extra rank-eight cuts strengthen only the first and third target cases.
Applied at a focused history's t-2 row, this requires focused age at least twelve. -/
theorem numeric_after_ten_remaining
    (n t : Nat) (hn : 0 < n) (ht : 10 ≤ t)
    (e d : Nat → Nat) (W L : Nat)
    (he : Canonical (orbit n (t-1)) e W) (hd : Canonical (orbit n t) d L)
    (hL : 6 ≤ L) (p : Word) (options : List Word)
    (hp : (p,options) ∈ deepCases)
    (hcurrent : wordPrefix (columnSum d L) 6 = p) :
    6 ≤ W ∧ wordPrefix (columnSum e W) 6 ∈ options ∧
      carry (columnSum e W) W = 1 ∧ L = W+1 := by
  exact numeric_case 8 deepCases (by decide) checked_remaining_rows.2
    (by decide) n t hn ht e d W L he hd hL p options hp hcurrent

#print axioms checked_new_rows
#print axioms checked_new_widths
#print axioms numeric_time_le_mixed_rank
#print axioms checked_remaining_rows
#print axioms numeric_after_six_remaining
#print axioms numeric_after_ten_remaining

end P196.Direct196Nongrowth.EarlierSixAncestryCuts
