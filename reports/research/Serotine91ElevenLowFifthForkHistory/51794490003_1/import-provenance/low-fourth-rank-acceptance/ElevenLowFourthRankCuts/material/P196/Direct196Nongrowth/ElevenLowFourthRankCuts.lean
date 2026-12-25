import P196.Direct196Nongrowth.EarlierFiveAncestryCuts

/-!
Two additional nongrowth exclusions below the surviving outer16 fork.
All87 new rows come from the existing saved e3b graph; maximum rank6.
The accepted generic rank transport is reused without any new induction.
This draft remains uncompiled until its original strict verification.
-/
namespace P196.Direct196Nongrowth.ElevenLowFourthRankCuts
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private abbrev shortWidthConflict := EarlierFiveAncestryCuts.shortWidthConflict

def rankTree : RankTree :=
  (RankTree.node 2983897 [3,17,0,12,4] 1
  (RankTree.node 2733427 [1,18,9,15,11] 0
  (RankTree.node 2691706 [1,12,8,4,14] 0
  (RankTree.node 2691655 [1,12,8,2,1] 0
  (RankTree.node 2691632 [1,12,8,0,16] 0
  (RankTree.node 2691627 [1,12,8,0,11] 0
  (RankTree.node 2691626 [1,12,8,0,10] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 2691649 [1,12,8,1,14] 0
  (RankTree.node 2691648 [1,12,8,1,13] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 2691702 [1,12,8,4,10] 0
  (RankTree.node 2691701 [1,12,8,4,9] 0
  (RankTree.node 2691656 [1,12,8,2,2] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 2691704 [1,12,8,4,12] 0
  RankTree.empty
  RankTree.empty)))
  (RankTree.node 2700270 [1,13,12,18,9] 0
  (RankTree.node 2700261 [1,13,12,18,0] 0
  (RankTree.node 2700257 [1,13,12,17,15] 0
  (RankTree.node 2700256 [1,13,12,17,14] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 2700265 [1,13,12,18,4] 0
  (RankTree.node 2700262 [1,13,12,18,1] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 2733401 [1,18,9,14,4] 0
  (RankTree.node 2700279 [1,13,12,18,18] 0
  (RankTree.node 2700278 [1,13,12,18,17] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 2733402 [1,18,9,14,5] 0
  RankTree.empty
  RankTree.empty))))
  (RankTree.node 2900810 [3,4,17,9,4] 1
  (RankTree.node 2900698 [3,4,17,3,6] 1
  (RankTree.node 2900655 [3,4,17,1,1] 1
  (RankTree.node 2733450 [1,18,9,16,15] 0
  (RankTree.node 2733449 [1,18,9,16,14] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 2900666 [3,4,17,1,12] 1
  (RankTree.node 2900657 [3,4,17,1,3] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 2900715 [3,4,17,4,4] 1
  (RankTree.node 2900713 [3,4,17,4,2] 1
  (RankTree.node 2900700 [3,4,17,3,8] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 2900807 [3,4,17,9,1] 1
  RankTree.empty
  RankTree.empty)))
  (RankTree.node 2917573 [3,7,6,17,9] 1
  (RankTree.node 2917557 [3,7,6,16,12] 1
  (RankTree.node 2917555 [3,7,6,16,10] 1
  (RankTree.node 2900815 [3,4,17,9,9] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 2917568 [3,7,6,17,4] 1
  (RankTree.node 2917565 [3,7,6,17,1] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 2983846 [3,17,0,9,10] 1
  (RankTree.node 2917600 [3,7,6,18,17] 1
  (RankTree.node 2917598 [3,7,6,18,15] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 2983848 [3,17,0,9,12] 1
  RankTree.empty
  RankTree.empty)))))
  (RankTree.node 3516216 [7,18,12,4,0] 0
  (RankTree.node 3324990 [6,9,14,9,9] 2
  (RankTree.node 3324873 [6,9,14,3,6] 2
  (RankTree.node 3024754 [4,3,18,15,11] 4
  (RankTree.node 2983942 [3,17,0,14,11] 1
  (RankTree.node 2983940 [3,17,0,14,9] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 3324869 [6,9,14,3,2] 2
  (RankTree.node 3024799 [4,3,18,17,18] 6
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 3324959 [6,9,14,7,16] 2
  (RankTree.node 3324955 [6,9,14,7,12] 2
  (RankTree.node 3324890 [6,9,14,4,4] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 3324985 [6,9,14,9,4] 2
  RankTree.empty
  RankTree.empty)))
  (RankTree.node 3359083 [6,14,13,17,16] 2
  (RankTree.node 3359014 [6,14,13,14,4] 2
  (RankTree.node 3358997 [6,14,13,13,6] 2
  (RankTree.node 3358992 [6,14,13,13,1] 2
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 3359078 [6,14,13,17,11] 2
  (RankTree.node 3359019 [6,14,13,14,9] 4
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 3485265 [7,14,2,9,0] 2
  (RankTree.node 3485180 [7,14,2,4,10] 2
  (RankTree.node 3359104 [6,14,13,18,18] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 3485269 [7,14,2,9,4] 2
  RankTree.empty
  RankTree.empty))))
  (RankTree.node 4235251 [13,9,8,18,18] 1
  (RankTree.node 4235028 [13,9,8,7,4] 3
  (RankTree.node 3516306 [7,18,12,8,14] 0
  (RankTree.node 3516302 [7,18,12,8,10] 0
  (RankTree.node 3516301 [7,18,12,8,9] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 3517940 [7,18,16,18,14] 0
  (RankTree.node 3517935 [7,18,16,18,9] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 4235199 [13,9,8,16,4] 3
  (RankTree.node 4235071 [13,9,8,9,9] 5
  (RankTree.node 4235037 [13,9,8,7,13] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 4235208 [13,9,8,16,13] 3
  RankTree.empty
  RankTree.empty)))
  (RankTree.node 4549493 [15,17,5,9,0] 1
  (RankTree.node 4487942 [15,8,5,18,9] 3
  (RankTree.node 4487933 [15,8,5,18,0] 3
  (RankTree.node 4487762 [15,8,5,9,0] 3
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 4491191 [15,8,14,18,9] 0
  (RankTree.node 4491182 [15,8,14,18,0] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty))
  (RankTree.node 4552913 [15,17,14,18,0] 1
  (RankTree.node 4549673 [15,17,5,18,9] 1
  (RankTree.node 4549664 [15,17,5,18,0] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 4552922 [15,17,14,18,9] 1
  RankTree.empty
  RankTree.empty))))))

def cutRoots : List Word := [[4,3,18,15,11],[4,3,18,17,18]]

private theorem row_000 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,12,8,0,10] 0 = true := by
  decide

private theorem row_001 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,12,8,0,11] 0 = true := by
  decide

private theorem row_002 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,12,8,0,16] 0 = true := by
  decide

private theorem row_003 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,12,8,1,13] 0 = true := by
  decide

private theorem row_004 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,12,8,1,14] 0 = true := by
  decide

private theorem row_005 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,12,8,2,1] 0 = true := by
  decide

private theorem row_006 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,12,8,2,2] 0 = true := by
  decide

private theorem row_007 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,12,8,4,9] 0 = true := by
  decide

private theorem row_008 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,12,8,4,10] 0 = true := by
  decide

private theorem row_009 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,12,8,4,12] 0 = true := by
  decide

private theorem row_010 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,12,8,4,14] 0 = true := by
  decide

private theorem row_011 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,13,12,17,14] 0 = true := by
  decide

private theorem row_012 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,13,12,17,15] 0 = true := by
  decide

private theorem row_013 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,13,12,18,0] 0 = true := by
  decide

private theorem row_014 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,13,12,18,1] 0 = true := by
  decide

private theorem row_015 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,13,12,18,4] 0 = true := by
  decide

private theorem row_016 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,13,12,18,9] 0 = true := by
  decide

private theorem row_017 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,13,12,18,17] 0 = true := by
  decide

private theorem row_018 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,13,12,18,18] 0 = true := by
  decide

private theorem row_019 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,18,9,14,4] 0 = true := by
  decide

private theorem row_020 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,18,9,14,5] 0 = true := by
  decide

private theorem row_021 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,18,9,15,11] 0 = true := by
  decide

private theorem row_022 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,18,9,16,14] 0 = true := by
  decide

private theorem row_023 :
    checkRow rankTree SevenColumn.prefixPredecessors [1,18,9,16,15] 0 = true := by
  decide

private theorem row_024 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,4,17,1,1] 1 = true := by
  decide

private theorem row_025 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,4,17,1,3] 1 = true := by
  decide

private theorem row_026 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,4,17,1,12] 1 = true := by
  decide

private theorem row_027 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,4,17,3,6] 1 = true := by
  decide

private theorem row_028 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,4,17,3,8] 1 = true := by
  decide

private theorem row_029 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,4,17,4,2] 1 = true := by
  decide

private theorem row_030 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,4,17,4,4] 1 = true := by
  decide

private theorem row_031 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,4,17,9,1] 1 = true := by
  decide

private theorem row_032 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,4,17,9,4] 1 = true := by
  decide

private theorem row_033 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,4,17,9,9] 1 = true := by
  decide

private theorem row_034 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,7,6,16,10] 1 = true := by
  decide

private theorem row_035 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,7,6,16,12] 1 = true := by
  decide

private theorem row_036 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,7,6,17,1] 1 = true := by
  decide

private theorem row_037 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,7,6,17,4] 1 = true := by
  decide

private theorem row_038 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,7,6,17,9] 1 = true := by
  decide

private theorem row_039 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,7,6,18,15] 1 = true := by
  decide

private theorem row_040 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,7,6,18,17] 1 = true := by
  decide

private theorem row_041 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,17,0,9,10] 1 = true := by
  decide

private theorem row_042 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,17,0,9,12] 1 = true := by
  decide

private theorem row_043 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,17,0,12,4] 1 = true := by
  decide

private theorem row_044 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,17,0,14,9] 1 = true := by
  decide

private theorem row_045 :
    checkRow rankTree SevenColumn.prefixPredecessors [3,17,0,14,11] 1 = true := by
  decide

private theorem row_046 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,3,18,15,11] 4 = true := by
  decide

private theorem row_047 :
    checkRow rankTree SevenColumn.prefixPredecessors [4,3,18,17,18] 6 = true := by
  decide

private theorem row_048 :
    checkRow rankTree SevenColumn.prefixPredecessors [6,9,14,3,2] 2 = true := by
  decide

private theorem row_049 :
    checkRow rankTree SevenColumn.prefixPredecessors [6,9,14,3,6] 2 = true := by
  decide

private theorem row_050 :
    checkRow rankTree SevenColumn.prefixPredecessors [6,9,14,4,4] 2 = true := by
  decide

private theorem row_051 :
    checkRow rankTree SevenColumn.prefixPredecessors [6,9,14,7,12] 2 = true := by
  decide

private theorem row_052 :
    checkRow rankTree SevenColumn.prefixPredecessors [6,9,14,7,16] 2 = true := by
  decide

private theorem row_053 :
    checkRow rankTree SevenColumn.prefixPredecessors [6,9,14,9,4] 2 = true := by
  decide

private theorem row_054 :
    checkRow rankTree SevenColumn.prefixPredecessors [6,9,14,9,9] 2 = true := by
  decide

private theorem row_055 :
    checkRow rankTree SevenColumn.prefixPredecessors [6,14,13,13,1] 2 = true := by
  decide

private theorem row_056 :
    checkRow rankTree SevenColumn.prefixPredecessors [6,14,13,13,6] 2 = true := by
  decide

private theorem row_057 :
    checkRow rankTree SevenColumn.prefixPredecessors [6,14,13,14,4] 2 = true := by
  decide

private theorem row_058 :
    checkRow rankTree SevenColumn.prefixPredecessors [6,14,13,14,9] 4 = true := by
  decide

private theorem row_059 :
    checkRow rankTree SevenColumn.prefixPredecessors [6,14,13,17,11] 2 = true := by
  decide

private theorem row_060 :
    checkRow rankTree SevenColumn.prefixPredecessors [6,14,13,17,16] 2 = true := by
  decide

private theorem row_061 :
    checkRow rankTree SevenColumn.prefixPredecessors [6,14,13,18,18] 0 = true := by
  decide

private theorem row_062 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,14,2,4,10] 2 = true := by
  decide

private theorem row_063 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,14,2,9,0] 2 = true := by
  decide

private theorem row_064 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,14,2,9,4] 2 = true := by
  decide

private theorem row_065 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,18,12,4,0] 0 = true := by
  decide

private theorem row_066 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,18,12,8,9] 0 = true := by
  decide

private theorem row_067 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,18,12,8,10] 0 = true := by
  decide

private theorem row_068 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,18,12,8,14] 0 = true := by
  decide

private theorem row_069 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,18,16,18,9] 0 = true := by
  decide

private theorem row_070 :
    checkRow rankTree SevenColumn.prefixPredecessors [7,18,16,18,14] 0 = true := by
  decide

private theorem row_071 :
    checkRow rankTree SevenColumn.prefixPredecessors [13,9,8,7,4] 3 = true := by
  decide

private theorem row_072 :
    checkRow rankTree SevenColumn.prefixPredecessors [13,9,8,7,13] 3 = true := by
  decide

private theorem row_073 :
    checkRow rankTree SevenColumn.prefixPredecessors [13,9,8,9,9] 5 = true := by
  decide

private theorem row_074 :
    checkRow rankTree SevenColumn.prefixPredecessors [13,9,8,16,4] 3 = true := by
  decide

private theorem row_075 :
    checkRow rankTree SevenColumn.prefixPredecessors [13,9,8,16,13] 3 = true := by
  decide

private theorem row_076 :
    checkRow rankTree SevenColumn.prefixPredecessors [13,9,8,18,18] 1 = true := by
  decide

private theorem row_077 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,8,5,9,0] 3 = true := by
  decide

private theorem row_078 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,8,5,18,0] 3 = true := by
  decide

private theorem row_079 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,8,5,18,9] 3 = true := by
  decide

private theorem row_080 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,8,14,18,0] 0 = true := by
  decide

private theorem row_081 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,8,14,18,9] 0 = true := by
  decide

private theorem row_082 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,17,5,9,0] 1 = true := by
  decide

private theorem row_083 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,17,5,18,0] 1 = true := by
  decide

private theorem row_084 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,17,5,18,9] 1 = true := by
  decide

private theorem row_085 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,17,14,18,0] 1 = true := by
  decide

private theorem row_086 :
    checkRow rankTree SevenColumn.prefixPredecessors [15,17,14,18,9] 1 = true := by
  decide

theorem checked_rows : CheckedRows rankTree SevenColumn.prefixPredecessors := by
  exact ⟨⟨⟨⟨⟨⟨⟨True.intro, row_000, True.intro⟩, row_001, True.intro⟩, row_002, ⟨⟨True.intro, row_003, True.intro⟩, row_004, True.intro⟩⟩, row_005, ⟨⟨⟨True.intro, row_006, True.intro⟩, row_007, True.intro⟩, row_008, ⟨True.intro, row_009, True.intro⟩⟩⟩, row_010, ⟨⟨⟨⟨True.intro, row_011, True.intro⟩, row_012, True.intro⟩, row_013, ⟨⟨True.intro, row_014, True.intro⟩, row_015, True.intro⟩⟩, row_016, ⟨⟨⟨True.intro, row_017, True.intro⟩, row_018, True.intro⟩, row_019, ⟨True.intro, row_020, True.intro⟩⟩⟩⟩, row_021, ⟨⟨⟨⟨⟨True.intro, row_022, True.intro⟩, row_023, True.intro⟩, row_024, ⟨⟨True.intro, row_025, True.intro⟩, row_026, True.intro⟩⟩, row_027, ⟨⟨⟨True.intro, row_028, True.intro⟩, row_029, True.intro⟩, row_030, ⟨True.intro, row_031, True.intro⟩⟩⟩, row_032, ⟨⟨⟨⟨True.intro, row_033, True.intro⟩, row_034, True.intro⟩, row_035, ⟨⟨True.intro, row_036, True.intro⟩, row_037, True.intro⟩⟩, row_038, ⟨⟨⟨True.intro, row_039, True.intro⟩, row_040, True.intro⟩, row_041, ⟨True.intro, row_042, True.intro⟩⟩⟩⟩⟩, row_043, ⟨⟨⟨⟨⟨⟨True.intro, row_044, True.intro⟩, row_045, True.intro⟩, row_046, ⟨⟨True.intro, row_047, True.intro⟩, row_048, True.intro⟩⟩, row_049, ⟨⟨⟨True.intro, row_050, True.intro⟩, row_051, True.intro⟩, row_052, ⟨True.intro, row_053, True.intro⟩⟩⟩, row_054, ⟨⟨⟨⟨True.intro, row_055, True.intro⟩, row_056, True.intro⟩, row_057, ⟨⟨True.intro, row_058, True.intro⟩, row_059, True.intro⟩⟩, row_060, ⟨⟨⟨True.intro, row_061, True.intro⟩, row_062, True.intro⟩, row_063, ⟨True.intro, row_064, True.intro⟩⟩⟩⟩, row_065, ⟨⟨⟨⟨⟨True.intro, row_066, True.intro⟩, row_067, True.intro⟩, row_068, ⟨⟨True.intro, row_069, True.intro⟩, row_070, True.intro⟩⟩, row_071, ⟨⟨⟨True.intro, row_072, True.intro⟩, row_073, True.intro⟩, row_074, ⟨True.intro, row_075, True.intro⟩⟩⟩, row_076, ⟨⟨⟨⟨True.intro, row_077, True.intro⟩, row_078, True.intro⟩, row_079, ⟨⟨True.intro, row_080, True.intro⟩, row_081, True.intro⟩⟩, row_082, ⟨⟨⟨True.intro, row_083, True.intro⟩, row_084, True.intro⟩, row_085, ⟨True.intro, row_086, True.intro⟩⟩⟩⟩⟩⟩

private theorem checked_widths :
    rankTree.All (fun w _r => w.length = 5 ∧ shortWidthConflict w = true) := by
  decide

private theorem checked_initials : cutRoots.all (checkInitial rankTree 6) = true := by
  decide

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

theorem numeric_after_seven_no_cut_prefix
    (n t : Nat) (hn : 0 < n) (ht : 7 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hL : 5 ≤ L) : ¬ wordPrefix (columnSum d L) 5 ∈ cutRoots := by
  intro hbad
  have hc := (List.all_eq_true.mp checked_initials) (wordPrefix (columnSum d L) 5) hbad
  obtain ⟨r,hr,hr6⟩ := checkInitial_sound hc
  have htime := EarlierFiveAncestryCuts.numeric_time_le_rank
    rankTree checked_rows checked_widths n hn t d L r hd hL hr
  omega

theorem actual196_no_cut_prefix
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 5 ≤ L) :
    ¬ wordPrefix (columnSum d L) 5 ∈ cutRoots := by
  intro hcurrent
  have hc := (List.all_eq_true.mp checked_initials)
    (wordPrefix (columnSum d L) 5) hcurrent
  obtain ⟨r,hr,_hr6⟩ := checkInitial_sound hc
  have hconf := (lookup_all checked_widths hr).2
  have hL7 := conflict_width_seven (columnSum d L) L
    (NormalizationBridge.canonical_admissible (orbit 196 t) d L hd) hL hconf
  obtain ⟨f,N,hf,_hl,hh⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  have hLN : L = N :=
    (DecimalPrefixObstruction.canonical_columns_agree (orbit 196 t) d f L N hd hf).1
  have ht : 7 ≤ t := by omega
  exact (numeric_after_seven_no_cut_prefix 196 t (by decide) ht d L hd hL) hcurrent

#print axioms checked_rows
#print axioms numeric_after_seven_no_cut_prefix
#print axioms actual196_no_cut_prefix

end P196.Direct196Nongrowth.ElevenLowFourthRankCuts
