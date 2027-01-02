import P196.VerticalStack.PrebadgeFixedObservationPart02

namespace Fusion196.VerticalStack.PrebadgeMacroCorrelation.PrefixCache
open Agent107.FoldedTransducer Agent107.FoldedDFA

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

def s18_0 : List CausalView := []

theorem s18_0_tail : runViews 2 (commonPrefix.drop 18) s18_0 = s18_0 := by
  rfl

theorem s18_0_covered :
    prefixGroups_2.any (fun ys => sameViews s18_0 ys) = true := by decide

def s18_1 : List CausalView := [(.truncated [9,4]),(.truncated [9,5]),(.truncated [9,6]),(.truncated [9,7]),(.truncated [9,8]),(.truncated [9,9]),(.truncated [9,10]),(.truncated [9,11])]

theorem s18_1_tail : runViews 2 (commonPrefix.drop 18) s18_1 = s18_1 := by
  rfl

theorem s18_1_covered :
    prefixGroups_2.any (fun ys => sameViews s18_1 ys) = true := by decide

def s18_2 : List CausalView := [(.truncated [9,8]),(.truncated [9,9]),(.truncated [9,10]),(.truncated [9,11]),(.truncated [9,12]),(.truncated [9,13]),(.truncated [9,14]),(.truncated [9,15]),(.truncated [9,16]),(.truncated [9,17]),(.truncated [9,18]),(.truncated [10,9]),(.truncated [11,2]),(.truncated [11,3]),(.truncated [11,4]),(.truncated [11,5]),(.truncated [11,6]),(.truncated [11,7]),(.truncated [11,8]),(.truncated [11,9]),(.truncated [11,10]),(.truncated [11,11]),(.truncated [11,12]),(.truncated [11,13]),(.truncated [11,14]),(.truncated [11,15]),(.truncated [11,16]),(.truncated [11,17]),(.truncated [11,18]),(.truncated [12,9]),(.truncated [9,0]),(.truncated [9,1]),(.truncated [9,2]),(.truncated [9,3]),(.truncated [9,4]),(.truncated [9,5]),(.truncated [9,6]),(.truncated [9,7])]

theorem s18_2_tail : runViews 2 (commonPrefix.drop 18) s18_2 = s18_2 := by
  rfl

theorem s18_2_covered :
    prefixGroups_2.any (fun ys => sameViews s18_2 ys) = true := by decide

def s17_0 : List CausalView := []

theorem s17_0_tail : runViews 2 (commonPrefix.drop 17) s17_0 = s18_0 := by
  have hs : runViews 2 [2] s17_0 = s18_0 := by decide
  change runViews 2 ([2] ++ (commonPrefix.drop 18)) s17_0 = s18_0
  rw [runViews_append, hs]
  exact s18_0_tail

def s17_1 : List CausalView := [(.truncated [13,8]),(.truncated [13,9]),(.truncated [13,10]),(.truncated [13,11]),(.truncated [13,12]),(.truncated [13,13]),(.truncated [13,14]),(.truncated [13,15]),(.truncated [13,16]),(.truncated [13,17]),(.truncated [13,18])]

theorem s17_1_tail : runViews 2 (commonPrefix.drop 17) s17_1 = s18_0 := by
  have hs : runViews 2 [2] s17_1 = s18_0 := by decide
  change runViews 2 ([2] ++ (commonPrefix.drop 18)) s17_1 = s18_0
  rw [runViews_append, hs]
  exact s18_0_tail

def s17_2 : List CausalView := [(.truncated [13,17]),(.truncated [13,18]),(.truncated [4,2]),(.truncated [4,3]),(.truncated [4,4]),(.truncated [4,5])]

theorem s17_2_tail : runViews 2 (commonPrefix.drop 17) s17_2 = s18_1 := by
  have hs : runViews 2 [2] s17_2 = s18_1 := by decide
  change runViews 2 ([2] ++ (commonPrefix.drop 18)) s17_2 = s18_1
  rw [runViews_append, hs]
  exact s18_1_tail

def s17_3 : List CausalView := [(.truncated [4,4]),(.truncated [4,5]),(.truncated [4,6]),(.truncated [4,7]),(.truncated [4,8]),(.truncated [4,9]),(.truncated [5,1]),(.truncated [5,2]),(.truncated [5,3]),(.truncated [5,4]),(.truncated [5,5]),(.truncated [5,6]),(.truncated [5,7]),(.truncated [5,8]),(.truncated [5,9]),(.truncated [4,0]),(.truncated [4,1]),(.truncated [4,2]),(.truncated [4,3]),(.truncated [13,8]),(.truncated [13,9]),(.truncated [13,10]),(.truncated [13,11]),(.truncated [13,12]),(.truncated [13,13]),(.truncated [13,14]),(.truncated [13,15]),(.truncated [13,16]),(.truncated [13,17]),(.truncated [13,18])]

theorem s17_3_tail : runViews 2 (commonPrefix.drop 17) s17_3 = s18_2 := by
  have hs : runViews 2 [2] s17_3 = s18_2 := by decide
  change runViews 2 ([2] ++ (commonPrefix.drop 18)) s17_3 = s18_2
  rw [runViews_append, hs]
  exact s18_2_tail

def s17_4 : List CausalView := [(.truncated [13,17]),(.truncated [13,18])]

theorem s17_4_tail : runViews 2 (commonPrefix.drop 17) s17_4 = s18_0 := by
  have hs : runViews 2 [2] s17_4 = s18_0 := by decide
  change runViews 2 ([2] ++ (commonPrefix.drop 18)) s17_4 = s18_0
  rw [runViews_append, hs]
  exact s18_0_tail

def s17_5 : List CausalView := [(.truncated [13,8]),(.truncated [13,9]),(.truncated [13,10]),(.truncated [13,11]),(.truncated [13,12]),(.truncated [13,13]),(.truncated [13,14]),(.truncated [13,15]),(.truncated [13,16]),(.truncated [13,17]),(.truncated [13,18]),(.truncated [4,2]),(.truncated [4,3]),(.truncated [4,4]),(.truncated [4,5])]

theorem s17_5_tail : runViews 2 (commonPrefix.drop 17) s17_5 = s18_1 := by
  have hs : runViews 2 [2] s17_5 = s18_1 := by decide
  change runViews 2 ([2] ++ (commonPrefix.drop 18)) s17_5 = s18_1
  rw [runViews_append, hs]
  exact s18_1_tail

def s16_0 : List CausalView := []

theorem s16_0_tail : runViews 2 (commonPrefix.drop 16) s16_0 = s18_0 := by
  have hs : runViews 2 [38] s16_0 = s17_0 := by decide
  change runViews 2 ([38] ++ (commonPrefix.drop 17)) s16_0 = s18_0
  rw [runViews_append, hs]
  exact s17_0_tail

def s16_1 : List CausalView := [(.truncated [18,1]),(.truncated [18,2]),(.truncated [18,3]),(.truncated [18,4]),(.truncated [18,5]),(.truncated [18,6]),(.truncated [18,7]),(.truncated [18,8]),(.truncated [18,9]),(.truncated [18,10]),(.truncated [18,11]),(.truncated [18,12]),(.truncated [18,13]),(.truncated [18,14]),(.truncated [18,15]),(.truncated [18,16]),(.truncated [18,17]),(.truncated [18,18])]

theorem s16_1_tail : runViews 2 (commonPrefix.drop 16) s16_1 = s18_0 := by
  have hs : runViews 2 [38] s16_1 = s17_1 := by decide
  change runViews 2 ([38] ++ (commonPrefix.drop 17)) s16_1 = s18_0
  rw [runViews_append, hs]
  exact s17_1_tail

def s16_2 : List CausalView := [(.truncated [18,17]),(.truncated [18,18]),(.truncated [1,5]),(.truncated [1,6]),(.truncated [1,7]),(.truncated [1,8]),(.truncated [1,10]),(.truncated [1,11]),(.truncated [1,12]),(.truncated [1,13]),(.truncated [1,14]),(.truncated [1,15]),(.truncated [1,16]),(.truncated [1,17]),(.truncated [1,18]),(.truncated [1,9]),(.truncated [2,0]),(.truncated [2,1]),(.truncated [2,2]),(.truncated [3,3]),(.truncated [3,4]),(.truncated [3,5]),(.truncated [3,6]),(.truncated [3,7]),(.truncated [3,8]),(.truncated [3,10]),(.truncated [3,11]),(.truncated [3,12]),(.truncated [3,13]),(.truncated [3,14]),(.truncated [3,15]),(.truncated [3,16]),(.truncated [3,17]),(.truncated [3,18]),(.truncated [3,9]),(.truncated [4,0]),(.truncated [4,1]),(.truncated [4,2]),(.truncated [6,5]),(.truncated [6,6]),(.truncated [7,7]),(.truncated [7,8]),(.truncated [7,9]),(.truncated [7,10]),(.truncated [9,11]),(.truncated [9,12]),(.truncated [9,13]),(.truncated [9,14])]

theorem s16_2_tail : runViews 2 (commonPrefix.drop 16) s16_2 = s18_1 := by
  have hs : runViews 2 [38] s16_2 = s17_2 := by decide
  change runViews 2 ([38] ++ (commonPrefix.drop 17)) s16_2 = s18_1
  rw [runViews_append, hs]
  exact s17_2_tail

def s16_3 : List CausalView := [(.truncated [1,1]),(.truncated [1,2]),(.truncated [1,3]),(.truncated [1,4]),(.truncated [1,5]),(.truncated [1,6]),(.truncated [1,7]),(.truncated [1,8]),(.truncated [1,10]),(.truncated [1,11]),(.truncated [1,12]),(.truncated [1,13]),(.truncated [1,14]),(.truncated [1,15]),(.truncated [1,16]),(.truncated [1,17]),(.truncated [1,18]),(.truncated [1,9]),(.truncated [2,0]),(.truncated [2,1]),(.truncated [2,2]),(.truncated [3,3]),(.truncated [3,4]),(.truncated [3,5]),(.truncated [3,6]),(.truncated [3,7]),(.truncated [3,8]),(.truncated [3,10]),(.truncated [3,11]),(.truncated [3,12]),(.truncated [3,13]),(.truncated [3,14]),(.truncated [3,15]),(.truncated [3,16]),(.truncated [3,17]),(.truncated [3,18]),(.truncated [3,9]),(.truncated [4,0]),(.truncated [4,1]),(.truncated [4,2]),(.truncated [5,5]),(.truncated [5,6]),(.truncated [5,7]),(.truncated [5,8]),(.truncated [5,10]),(.truncated [5,11]),(.truncated [5,12]),(.truncated [5,13]),(.truncated [5,14]),(.truncated [5,15]),(.truncated [5,16]),(.truncated [5,17]),(.truncated [5,18]),(.truncated [5,9]),(.truncated [6,0]),(.truncated [6,1]),(.truncated [6,2]),(.truncated [6,3]),(.truncated [6,4]),(.truncated [7,11]),(.truncated [7,12]),(.truncated [7,13]),(.truncated [7,14]),(.truncated [7,15]),(.truncated [7,16]),(.truncated [7,17]),(.truncated [7,18]),(.truncated [8,0]),(.truncated [8,1]),(.truncated [8,2]),(.truncated [8,3]),(.truncated [8,4]),(.truncated [8,5]),(.truncated [8,6]),(.truncated [6,5]),(.truncated [6,6]),(.truncated [7,7]),(.truncated [7,8]),(.truncated [7,9]),(.truncated [7,10]),(.truncated [9,13]),(.truncated [9,14]),(.truncated [9,15]),(.truncated [9,16]),(.truncated [9,17]),(.truncated [9,18]),(.truncated [10,0]),(.truncated [10,1]),(.truncated [10,2]),(.truncated [10,3]),(.truncated [10,4]),(.truncated [10,5]),(.truncated [10,6]),(.truncated [10,7]),(.truncated [10,8]),(.truncated [9,9]),(.truncated [9,10]),(.truncated [9,11]),(.truncated [9,12]),(.truncated [18,1]),(.truncated [18,2]),(.truncated [18,3]),(.truncated [18,4]),(.truncated [18,5]),(.truncated [18,6]),(.truncated [18,7]),(.truncated [18,8]),(.truncated [18,9]),(.truncated [18,10]),(.truncated [18,11]),(.truncated [18,12]),(.truncated [18,13]),(.truncated [18,14]),(.truncated [18,15]),(.truncated [18,16]),(.truncated [18,17]),(.truncated [18,18])]

theorem s16_3_tail : runViews 2 (commonPrefix.drop 16) s16_3 = s18_2 := by
  have hs : runViews 2 [38] s16_3 = s17_3 := by decide
  change runViews 2 ([38] ++ (commonPrefix.drop 17)) s16_3 = s18_2
  rw [runViews_append, hs]
  exact s17_3_tail

def s16_4 : List CausalView := [(.truncated [18,17]),(.truncated [18,18])]

theorem s16_4_tail : runViews 2 (commonPrefix.drop 16) s16_4 = s18_0 := by
  have hs : runViews 2 [38] s16_4 = s17_4 := by decide
  change runViews 2 ([38] ++ (commonPrefix.drop 17)) s16_4 = s18_0
  rw [runViews_append, hs]
  exact s17_4_tail

def s16_5 : List CausalView := [(.truncated [3,15]),(.truncated [3,16]),(.truncated [3,17]),(.truncated [3,18]),(.truncated [3,9]),(.truncated [4,0]),(.truncated [4,1]),(.truncated [4,2]),(.truncated [5,5]),(.truncated [5,6]),(.truncated [5,7]),(.truncated [5,8]),(.truncated [5,10]),(.truncated [5,11]),(.truncated [5,12]),(.truncated [5,13]),(.truncated [5,14]),(.truncated [5,15]),(.truncated [5,16]),(.truncated [5,17]),(.truncated [5,18]),(.truncated [5,9]),(.truncated [6,0]),(.truncated [6,1]),(.truncated [6,2]),(.truncated [6,3]),(.truncated [6,4]),(.truncated [7,11]),(.truncated [7,12]),(.truncated [7,13]),(.truncated [7,14]),(.truncated [7,15]),(.truncated [7,16]),(.truncated [7,17]),(.truncated [7,18]),(.truncated [8,0]),(.truncated [8,1]),(.truncated [8,2]),(.truncated [8,3]),(.truncated [8,4]),(.truncated [8,5]),(.truncated [8,6]),(.truncated [6,5]),(.truncated [6,6]),(.truncated [7,7]),(.truncated [7,8]),(.truncated [7,9]),(.truncated [7,10]),(.truncated [9,13]),(.truncated [9,14]),(.truncated [9,15]),(.truncated [9,16]),(.truncated [9,17]),(.truncated [9,18]),(.truncated [10,0]),(.truncated [10,1]),(.truncated [10,2]),(.truncated [10,3]),(.truncated [10,4]),(.truncated [10,5]),(.truncated [10,6]),(.truncated [10,7]),(.truncated [10,8]),(.truncated [9,9]),(.truncated [9,10]),(.truncated [9,11]),(.truncated [9,12]),(.truncated [18,1]),(.truncated [18,2]),(.truncated [18,3]),(.truncated [18,4]),(.truncated [18,5]),(.truncated [18,6]),(.truncated [18,7]),(.truncated [18,8]),(.truncated [18,9]),(.truncated [18,10]),(.truncated [18,11]),(.truncated [18,12]),(.truncated [18,13]),(.truncated [18,14]),(.truncated [18,15]),(.truncated [18,16]),(.truncated [18,17]),(.truncated [18,18])]

theorem s16_5_tail : runViews 2 (commonPrefix.drop 16) s16_5 = s18_2 := by
  have hs : runViews 2 [38] s16_5 = s17_3 := by decide
  change runViews 2 ([38] ++ (commonPrefix.drop 17)) s16_5 = s18_2
  rw [runViews_append, hs]
  exact s17_3_tail

def s16_6 : List CausalView := [(.truncated [18,1]),(.truncated [18,2]),(.truncated [18,3]),(.truncated [18,4]),(.truncated [18,5]),(.truncated [18,6]),(.truncated [18,7]),(.truncated [18,8]),(.truncated [18,9]),(.truncated [18,10]),(.truncated [18,11]),(.truncated [18,12]),(.truncated [18,13]),(.truncated [18,14]),(.truncated [18,15]),(.truncated [18,16]),(.truncated [18,17]),(.truncated [18,18]),(.truncated [1,5]),(.truncated [1,6]),(.truncated [1,7]),(.truncated [1,8]),(.truncated [1,10]),(.truncated [1,11]),(.truncated [1,12]),(.truncated [1,13]),(.truncated [1,14]),(.truncated [1,15]),(.truncated [1,16]),(.truncated [1,17]),(.truncated [1,18]),(.truncated [1,9]),(.truncated [2,0]),(.truncated [2,1]),(.truncated [2,2]),(.truncated [3,3]),(.truncated [3,4]),(.truncated [3,5]),(.truncated [3,6]),(.truncated [3,7]),(.truncated [3,8]),(.truncated [3,10]),(.truncated [3,11]),(.truncated [3,12]),(.truncated [3,13]),(.truncated [3,14]),(.truncated [3,15]),(.truncated [3,16]),(.truncated [3,17]),(.truncated [3,18]),(.truncated [3,9]),(.truncated [4,0]),(.truncated [4,1]),(.truncated [4,2]),(.truncated [6,5]),(.truncated [6,6]),(.truncated [7,7]),(.truncated [7,8]),(.truncated [7,9]),(.truncated [7,10]),(.truncated [9,11]),(.truncated [9,12]),(.truncated [9,13]),(.truncated [9,14])]

theorem s16_6_tail : runViews 2 (commonPrefix.drop 16) s16_6 = s18_1 := by
  have hs : runViews 2 [38] s16_6 = s17_5 := by decide
  change runViews 2 ([38] ++ (commonPrefix.drop 17)) s16_6 = s18_1
  rw [runViews_append, hs]
  exact s17_5_tail

def s15_0 : List CausalView := []

theorem s15_0_tail : runViews 2 (commonPrefix.drop 15) s15_0 = s18_0 := by
  have hs : runViews 2 [3] s15_0 = s16_0 := by decide
  change runViews 2 ([3] ++ (commonPrefix.drop 16)) s15_0 = s18_0
  rw [runViews_append, hs]
  exact s16_0_tail

def s15_1 : List CausalView := [(.truncated [18,10]),(.truncated [18,11]),(.truncated [18,12]),(.truncated [18,13]),(.truncated [18,14]),(.truncated [18,15]),(.truncated [18,16]),(.truncated [18,17]),(.truncated [18,18])]

theorem s15_1_tail : runViews 2 (commonPrefix.drop 15) s15_1 = s18_0 := by
  have hs : runViews 2 [3] s15_1 = s16_1 := by decide
  change runViews 2 ([3] ++ (commonPrefix.drop 16)) s15_1 = s18_0
  rw [runViews_append, hs]
  exact s16_1_tail

def s15_2 : List CausalView := [(.truncated [18,18]),(.truncated [10,2]),(.truncated [10,3]),(.truncated [10,4]),(.truncated [10,5]),(.truncated [10,6]),(.truncated [10,7]),(.truncated [10,8]),(.truncated [10,9]),(.truncated [10,10]),(.truncated [11,1]),(.truncated [11,2]),(.truncated [11,3]),(.truncated [11,4]),(.truncated [11,5]),(.truncated [11,6]),(.truncated [11,7]),(.truncated [11,8]),(.truncated [11,9]),(.truncated [11,10]),(.truncated [12,12]),(.truncated [13,3]),(.truncated [13,4]),(.truncated [14,5]),(.truncated [14,6])]

theorem s15_2_tail : runViews 2 (commonPrefix.drop 15) s15_2 = s18_1 := by
  have hs : runViews 2 [3] s15_2 = s16_2 := by decide
  change runViews 2 ([3] ++ (commonPrefix.drop 16)) s15_2 = s18_1
  rw [runViews_append, hs]
  exact s16_2_tail

def s15_3 : List CausalView := [(.truncated [10,0]),(.truncated [10,1]),(.truncated [10,2]),(.truncated [10,3]),(.truncated [10,4]),(.truncated [10,5]),(.truncated [10,6]),(.truncated [10,7]),(.truncated [10,8]),(.truncated [10,9]),(.truncated [10,10]),(.truncated [11,1]),(.truncated [11,2]),(.truncated [11,3]),(.truncated [11,4]),(.truncated [11,5]),(.truncated [11,6]),(.truncated [11,7]),(.truncated [11,8]),(.truncated [11,9]),(.truncated [11,10]),(.truncated [12,2]),(.truncated [12,3]),(.truncated [12,4]),(.truncated [12,5]),(.truncated [12,6]),(.truncated [12,7]),(.truncated [12,8]),(.truncated [12,9]),(.truncated [12,10]),(.truncated [12,11]),(.truncated [13,5]),(.truncated [13,6]),(.truncated [13,7]),(.truncated [13,8]),(.truncated [13,9]),(.truncated [13,10]),(.truncated [13,11]),(.truncated [13,12]),(.truncated [12,12]),(.truncated [13,3]),(.truncated [13,4]),(.truncated [14,6]),(.truncated [14,7]),(.truncated [14,8]),(.truncated [14,9]),(.truncated [14,10]),(.truncated [14,11]),(.truncated [14,12]),(.truncated [14,13]),(.truncated [14,4]),(.truncated [14,5]),(.truncated [18,10]),(.truncated [18,11]),(.truncated [18,12]),(.truncated [18,13]),(.truncated [18,14]),(.truncated [18,15]),(.truncated [18,16]),(.truncated [18,17]),(.truncated [18,18])]

theorem s15_3_tail : runViews 2 (commonPrefix.drop 15) s15_3 = s18_2 := by
  have hs : runViews 2 [3] s15_3 = s16_3 := by decide
  change runViews 2 ([3] ++ (commonPrefix.drop 16)) s15_3 = s18_2
  rw [runViews_append, hs]
  exact s16_3_tail

def s15_4 : List CausalView := [(.truncated [18,18])]

theorem s15_4_tail : runViews 2 (commonPrefix.drop 15) s15_4 = s18_0 := by
  have hs : runViews 2 [3] s15_4 = s16_4 := by decide
  change runViews 2 ([3] ++ (commonPrefix.drop 16)) s15_4 = s18_0
  rw [runViews_append, hs]
  exact s16_4_tail

def s15_5 : List CausalView := [(.truncated [11,7]),(.truncated [11,8]),(.truncated [11,9]),(.truncated [11,10]),(.truncated [12,2]),(.truncated [12,3]),(.truncated [12,4]),(.truncated [12,5]),(.truncated [12,6]),(.truncated [12,7]),(.truncated [12,8]),(.truncated [12,9]),(.truncated [12,10]),(.truncated [12,11]),(.truncated [13,5]),(.truncated [13,6]),(.truncated [13,7]),(.truncated [13,8]),(.truncated [13,9]),(.truncated [13,10]),(.truncated [13,11]),(.truncated [13,12]),(.truncated [12,12]),(.truncated [13,3]),(.truncated [13,4]),(.truncated [14,6]),(.truncated [14,7]),(.truncated [14,8]),(.truncated [14,9]),(.truncated [14,10]),(.truncated [14,11]),(.truncated [14,12]),(.truncated [14,13]),(.truncated [14,4]),(.truncated [14,5]),(.truncated [18,10]),(.truncated [18,11]),(.truncated [18,12]),(.truncated [18,13]),(.truncated [18,14]),(.truncated [18,15]),(.truncated [18,16]),(.truncated [18,17]),(.truncated [18,18])]

theorem s15_5_tail : runViews 2 (commonPrefix.drop 15) s15_5 = s18_2 := by
  have hs : runViews 2 [3] s15_5 = s16_5 := by decide
  change runViews 2 ([3] ++ (commonPrefix.drop 16)) s15_5 = s18_2
  rw [runViews_append, hs]
  exact s16_5_tail

def s15_6 : List CausalView := [(.truncated [18,10]),(.truncated [18,11]),(.truncated [18,12]),(.truncated [18,13]),(.truncated [18,14]),(.truncated [18,15]),(.truncated [18,16]),(.truncated [18,17]),(.truncated [18,18]),(.truncated [10,2]),(.truncated [10,3]),(.truncated [10,4]),(.truncated [10,5]),(.truncated [10,6]),(.truncated [10,7]),(.truncated [10,8]),(.truncated [10,9]),(.truncated [10,10]),(.truncated [11,1]),(.truncated [11,2]),(.truncated [11,3]),(.truncated [11,4]),(.truncated [11,5]),(.truncated [11,6]),(.truncated [11,7]),(.truncated [11,8]),(.truncated [11,9]),(.truncated [11,10]),(.truncated [12,12]),(.truncated [13,3]),(.truncated [13,4]),(.truncated [14,5]),(.truncated [14,6])]

theorem s15_6_tail : runViews 2 (commonPrefix.drop 15) s15_6 = s18_1 := by
  have hs : runViews 2 [3] s15_6 = s16_6 := by decide
  change runViews 2 ([3] ++ (commonPrefix.drop 16)) s15_6 = s18_1
  rw [runViews_append, hs]
  exact s16_6_tail

def s14_0 : List CausalView := []

theorem s14_0_tail : runViews 2 (commonPrefix.drop 14) s14_0 = s18_0 := by
  have hs : runViews 2 [43] s14_0 = s15_0 := by decide
  change runViews 2 ([43] ++ (commonPrefix.drop 15)) s14_0 = s18_0
  rw [runViews_append, hs]
  exact s15_0_tail

def s14_1 : List CausalView := [(.truncated [18,10]),(.truncated [18,11]),(.truncated [18,12]),(.truncated [18,13]),(.truncated [18,14]),(.truncated [18,15]),(.truncated [18,16]),(.truncated [18,17]),(.truncated [1,14]),(.truncated [1,15]),(.truncated [1,16]),(.truncated [1,17]),(.truncated [0,18]),(.truncated [1,9]),(.truncated [2,0]),(.truncated [2,1]),(.truncated [2,2]),(.truncated [2,3]),(.truncated [2,4]),(.truncated [2,5]),(.truncated [2,6]),(.truncated [2,7]),(.truncated [2,8]),(.truncated [2,9]),(.truncated [18,18])]

theorem s14_1_tail : runViews 2 (commonPrefix.drop 14) s14_1 = s18_0 := by
  have hs : runViews 2 [43] s14_1 = s15_1 := by decide
  change runViews 2 ([43] ++ (commonPrefix.drop 15)) s14_1 = s18_0
  rw [runViews_append, hs]
  exact s15_1_tail

def s14_2 : List CausalView := [(.truncated [2,2]),(.truncated [2,3]),(.truncated [2,4]),(.truncated [2,5]),(.truncated [2,6]),(.truncated [2,7]),(.truncated [2,8]),(.truncated [2,9]),(.truncated [2,10]),(.truncated [2,11]),(.truncated [2,12]),(.truncated [2,13]),(.truncated [2,14]),(.truncated [2,15]),(.truncated [2,16]),(.truncated [2,17]),(.truncated [2,18]),(.truncated [3,0]),(.truncated [3,1]),(.truncated [3,2]),(.truncated [3,3]),(.truncated [3,4]),(.truncated [3,5]),(.truncated [3,6]),(.truncated [3,7]),(.truncated [3,8]),(.truncated [3,9]),(.truncated [3,10]),(.truncated [3,11]),(.truncated [3,12]),(.truncated [3,13]),(.truncated [3,14]),(.truncated [3,15]),(.truncated [3,16]),(.truncated [3,17]),(.truncated [6,0]),(.truncated [6,1]),(.truncated [4,2]),(.truncated [4,3]),(.truncated [4,4]),(.truncated [4,5]),(.truncated [4,6]),(.truncated [4,7]),(.truncated [4,8]),(.truncated [4,9]),(.truncated [4,10]),(.truncated [4,11]),(.truncated [4,12]),(.truncated [4,13]),(.truncated [4,14]),(.truncated [4,15]),(.truncated [4,16]),(.truncated [4,17]),(.truncated [4,18]),(.truncated [5,9]),(.truncated [5,0]),(.truncated [5,1]),(.truncated [5,2]),(.truncated [5,3]),(.truncated [5,4]),(.truncated [5,5])]

theorem s14_2_tail : runViews 2 (commonPrefix.drop 14) s14_2 = s18_0 := by
  have hs : runViews 2 [43] s14_2 = s15_0 := by decide
  change runViews 2 ([43] ++ (commonPrefix.drop 15)) s14_2 = s18_0
  rw [runViews_append, hs]
  exact s15_0_tail

def s14_3 : List CausalView := [(.truncated [18,18]),(.truncated [5,0]),(.truncated [5,1]),(.truncated [5,2]),(.truncated [5,3]),(.truncated [5,4]),(.truncated [5,5]),(.truncated [5,6]),(.truncated [5,7]),(.truncated [5,8]),(.truncated [5,10]),(.truncated [5,11]),(.truncated [5,12]),(.truncated [5,13]),(.truncated [2,10]),(.truncated [2,11]),(.truncated [2,12]),(.truncated [2,13]),(.truncated [2,14]),(.truncated [2,15]),(.truncated [2,16]),(.truncated [2,17]),(.truncated [2,18]),(.truncated [3,0]),(.truncated [3,1]),(.truncated [3,2]),(.truncated [3,3]),(.truncated [3,4]),(.truncated [3,5]),(.truncated [3,6]),(.truncated [3,7]),(.truncated [3,8]),(.truncated [3,9]),(.truncated [3,10]),(.truncated [3,11]),(.truncated [3,12]),(.truncated [3,13]),(.truncated [3,14]),(.truncated [3,15]),(.truncated [3,16]),(.truncated [3,17]),(.truncated [4,18]),(.truncated [5,9]),(.truncated [6,0]),(.truncated [6,1]),(.truncated [4,2]),(.truncated [4,3]),(.truncated [4,4]),(.truncated [4,5]),(.truncated [4,6]),(.truncated [4,7]),(.truncated [4,8]),(.truncated [4,9]),(.truncated [4,10]),(.truncated [4,11]),(.truncated [4,12]),(.truncated [4,13]),(.truncated [4,14]),(.truncated [4,15]),(.truncated [4,16]),(.truncated [4,17]),(.truncated [1,14]),(.truncated [1,15]),(.truncated [1,16]),(.truncated [1,17]),(.truncated [0,18]),(.truncated [1,9]),(.truncated [2,0]),(.truncated [2,1]),(.truncated [2,2]),(.truncated [2,3]),(.truncated [2,4]),(.truncated [2,5]),(.truncated [2,6]),(.truncated [2,7]),(.truncated [2,8]),(.truncated [2,9]),(.truncated [10,10]),(.truncated [10,11]),(.truncated [10,12]),(.truncated [10,13]),(.truncated [10,14]),(.truncated [10,15]),(.truncated [10,16]),(.truncated [10,17]),(.truncated [10,18]),(.truncated [11,0]),(.truncated [11,1]),(.truncated [11,2]),(.truncated [11,3]),(.truncated [11,4]),(.truncated [11,5]),(.truncated [11,6]),(.truncated [11,7]),(.truncated [11,8]),(.truncated [11,9]),(.truncated [11,10]),(.truncated [11,11]),(.truncated [11,12]),(.truncated [11,13]),(.truncated [11,14]),(.truncated [11,15]),(.truncated [11,16]),(.truncated [11,17]),(.truncated [12,18]),(.truncated [13,9]),(.truncated [14,0]),(.truncated [14,1])]

theorem s14_3_tail : runViews 2 (commonPrefix.drop 14) s14_3 = s18_1 := by
  have hs : runViews 2 [43] s14_3 = s15_2 := by decide
  change runViews 2 ([43] ++ (commonPrefix.drop 15)) s14_3 = s18_1
  rw [runViews_append, hs]
  exact s15_2_tail

def s14_4 : List CausalView := [(.truncated [10,2]),(.truncated [10,3]),(.truncated [10,4]),(.truncated [10,5]),(.truncated [10,6]),(.truncated [10,7]),(.truncated [10,8]),(.truncated [10,9]),(.truncated [10,10]),(.truncated [10,11]),(.truncated [10,12]),(.truncated [10,13]),(.truncated [10,14]),(.truncated [10,15]),(.truncated [10,16]),(.truncated [10,17]),(.truncated [10,18]),(.truncated [11,0]),(.truncated [11,1]),(.truncated [11,2]),(.truncated [11,3]),(.truncated [11,4]),(.truncated [11,5]),(.truncated [11,6]),(.truncated [11,7]),(.truncated [11,8]),(.truncated [11,9]),(.truncated [11,10]),(.truncated [11,11]),(.truncated [11,12]),(.truncated [11,13]),(.truncated [11,14]),(.truncated [11,15]),(.truncated [11,16]),(.truncated [11,17]),(.truncated [12,2]),(.truncated [12,3]),(.truncated [12,4]),(.truncated [12,5]),(.truncated [12,6]),(.truncated [12,7]),(.truncated [12,8]),(.truncated [12,9]),(.truncated [12,10]),(.truncated [12,11]),(.truncated [12,12]),(.truncated [12,13]),(.truncated [12,14]),(.truncated [12,15]),(.truncated [12,16]),(.truncated [12,17]),(.truncated [13,0]),(.truncated [13,1]),(.truncated [13,2]),(.truncated [13,3]),(.truncated [13,4]),(.truncated [13,5]),(.truncated [13,6]),(.truncated [13,7]),(.truncated [13,8]),(.truncated [13,10]),(.truncated [13,11]),(.truncated [13,12]),(.truncated [13,13]),(.truncated [13,14]),(.truncated [13,15]),(.truncated [13,16]),(.truncated [13,17]),(.truncated [12,18]),(.truncated [13,9]),(.truncated [14,0]),(.truncated [14,1]),(.truncated [14,2]),(.truncated [14,3]),(.truncated [14,4]),(.truncated [14,5]),(.truncated [14,6]),(.truncated [14,7]),(.truncated [14,8]),(.truncated [14,9]),(.truncated [18,10]),(.truncated [18,11]),(.truncated [18,12]),(.truncated [18,13]),(.truncated [18,14]),(.truncated [18,15]),(.truncated [18,16]),(.truncated [18,17]),(.truncated [18,18])]

theorem s14_4_tail : runViews 2 (commonPrefix.drop 14) s14_4 = s18_2 := by
  have hs : runViews 2 [43] s14_4 = s15_3 := by decide
  change runViews 2 ([43] ++ (commonPrefix.drop 15)) s14_4 = s18_2
  rw [runViews_append, hs]
  exact s15_3_tail

def s14_5 : List CausalView := [(.truncated [18,18]),(.truncated [5,0]),(.truncated [5,1]),(.truncated [5,2]),(.truncated [5,3]),(.truncated [5,4]),(.truncated [5,5]),(.truncated [5,6]),(.truncated [5,7]),(.truncated [5,8]),(.truncated [5,10]),(.truncated [5,11]),(.truncated [5,12]),(.truncated [5,13]),(.truncated [1,14]),(.truncated [1,15]),(.truncated [1,16]),(.truncated [1,17]),(.truncated [0,18]),(.truncated [1,9]),(.truncated [2,0]),(.truncated [2,1]),(.truncated [2,2]),(.truncated [2,3]),(.truncated [2,4]),(.truncated [2,5]),(.truncated [2,6]),(.truncated [2,7]),(.truncated [2,8]),(.truncated [2,9]),(.truncated [2,10]),(.truncated [2,11]),(.truncated [2,12]),(.truncated [2,13]),(.truncated [2,14]),(.truncated [2,15]),(.truncated [2,16]),(.truncated [2,17]),(.truncated [2,18]),(.truncated [3,0]),(.truncated [3,1]),(.truncated [3,2]),(.truncated [3,3]),(.truncated [3,4]),(.truncated [3,5]),(.truncated [3,6]),(.truncated [3,7]),(.truncated [3,8]),(.truncated [3,9]),(.truncated [3,10]),(.truncated [3,11]),(.truncated [3,12]),(.truncated [3,13]),(.truncated [3,14]),(.truncated [3,15]),(.truncated [3,16]),(.truncated [3,17]),(.truncated [4,18]),(.truncated [5,9]),(.truncated [6,0]),(.truncated [6,1]),(.truncated [4,2]),(.truncated [4,3]),(.truncated [4,4]),(.truncated [4,5]),(.truncated [4,6]),(.truncated [4,7]),(.truncated [4,8]),(.truncated [4,9]),(.truncated [4,10]),(.truncated [4,11]),(.truncated [4,12]),(.truncated [4,13]),(.truncated [4,14]),(.truncated [4,15]),(.truncated [4,16]),(.truncated [4,17])]

theorem s14_5_tail : runViews 2 (commonPrefix.drop 14) s14_5 = s18_0 := by
  have hs : runViews 2 [43] s14_5 = s15_4 := by decide
  change runViews 2 ([43] ++ (commonPrefix.drop 15)) s14_5 = s18_0
  rw [runViews_append, hs]
  exact s15_4_tail

def s14_6 : List CausalView := [(.truncated [1,14]),(.truncated [1,15]),(.truncated [1,16]),(.truncated [1,17]),(.truncated [0,18]),(.truncated [1,9]),(.truncated [2,0]),(.truncated [2,1]),(.truncated [2,2]),(.truncated [2,3]),(.truncated [2,4]),(.truncated [2,5]),(.truncated [2,6]),(.truncated [2,7]),(.truncated [2,8]),(.truncated [2,9]),(.truncated [10,2]),(.truncated [10,3]),(.truncated [10,4]),(.truncated [10,5]),(.truncated [10,6]),(.truncated [10,7]),(.truncated [10,8]),(.truncated [10,9]),(.truncated [10,10]),(.truncated [10,11]),(.truncated [10,12]),(.truncated [10,13]),(.truncated [10,14]),(.truncated [10,15]),(.truncated [10,16]),(.truncated [10,17]),(.truncated [10,18]),(.truncated [11,0]),(.truncated [11,1]),(.truncated [11,2]),(.truncated [11,3]),(.truncated [11,4]),(.truncated [11,5]),(.truncated [11,6]),(.truncated [11,7]),(.truncated [11,8]),(.truncated [11,9]),(.truncated [11,10]),(.truncated [11,11]),(.truncated [11,12]),(.truncated [11,13]),(.truncated [11,14]),(.truncated [11,15]),(.truncated [11,16]),(.truncated [11,17]),(.truncated [12,2]),(.truncated [12,3]),(.truncated [12,4]),(.truncated [12,5]),(.truncated [12,6]),(.truncated [12,7]),(.truncated [12,8]),(.truncated [12,9]),(.truncated [12,10]),(.truncated [12,11]),(.truncated [12,12]),(.truncated [12,13]),(.truncated [12,14]),(.truncated [12,15]),(.truncated [12,16]),(.truncated [12,17]),(.truncated [13,0]),(.truncated [13,1]),(.truncated [13,2]),(.truncated [13,3]),(.truncated [13,4]),(.truncated [13,5]),(.truncated [13,6]),(.truncated [13,7]),(.truncated [13,8]),(.truncated [13,10]),(.truncated [13,11]),(.truncated [13,12]),(.truncated [13,13]),(.truncated [13,14]),(.truncated [13,15]),(.truncated [13,16]),(.truncated [13,17]),(.truncated [12,18]),(.truncated [13,9]),(.truncated [14,0]),(.truncated [14,1]),(.truncated [14,2]),(.truncated [14,3]),(.truncated [14,4]),(.truncated [14,5]),(.truncated [14,6]),(.truncated [14,7]),(.truncated [14,8]),(.truncated [14,9]),(.truncated [18,10]),(.truncated [18,11]),(.truncated [18,12]),(.truncated [18,13]),(.truncated [18,14]),(.truncated [18,15]),(.truncated [18,16]),(.truncated [18,17]),(.truncated [18,18])]

theorem s14_6_tail : runViews 2 (commonPrefix.drop 14) s14_6 = s18_2 := by
  have hs : runViews 2 [43] s14_6 = s15_3 := by decide
  change runViews 2 ([43] ++ (commonPrefix.drop 15)) s14_6 = s18_2
  rw [runViews_append, hs]
  exact s15_3_tail

def s14_7 : List CausalView := [(.truncated [18,10]),(.truncated [18,11]),(.truncated [18,12]),(.truncated [18,13]),(.truncated [18,14]),(.truncated [18,15]),(.truncated [18,16]),(.truncated [18,17]),(.truncated [18,18])]

theorem s14_7_tail : runViews 2 (commonPrefix.drop 14) s14_7 = s18_0 := by
  have hs : runViews 2 [43] s14_7 = s15_1 := by decide
  change runViews 2 ([43] ++ (commonPrefix.drop 15)) s14_7 = s18_0
  rw [runViews_append, hs]
  exact s15_1_tail

def s14_8 : List CausalView := [(.truncated [11,14]),(.truncated [11,15]),(.truncated [11,16]),(.truncated [11,17]),(.truncated [12,2]),(.truncated [12,3]),(.truncated [12,4]),(.truncated [12,5]),(.truncated [12,6]),(.truncated [12,7]),(.truncated [12,8]),(.truncated [12,9]),(.truncated [12,10]),(.truncated [12,11]),(.truncated [12,12]),(.truncated [12,13]),(.truncated [12,14]),(.truncated [12,15]),(.truncated [12,16]),(.truncated [12,17]),(.truncated [13,0]),(.truncated [13,1]),(.truncated [13,2]),(.truncated [13,3]),(.truncated [13,4]),(.truncated [13,5]),(.truncated [13,6]),(.truncated [13,7]),(.truncated [13,8]),(.truncated [13,10]),(.truncated [13,11]),(.truncated [13,12]),(.truncated [13,13]),(.truncated [13,14]),(.truncated [13,15]),(.truncated [13,16]),(.truncated [13,17]),(.truncated [12,18]),(.truncated [13,9]),(.truncated [14,0]),(.truncated [14,1]),(.truncated [14,2]),(.truncated [14,3]),(.truncated [14,4]),(.truncated [14,5]),(.truncated [14,6]),(.truncated [14,7]),(.truncated [14,8]),(.truncated [14,9]),(.truncated [18,10]),(.truncated [18,11]),(.truncated [18,12]),(.truncated [18,13]),(.truncated [18,14]),(.truncated [18,15]),(.truncated [18,16]),(.truncated [18,17]),(.truncated [18,18])]

theorem s14_8_tail : runViews 2 (commonPrefix.drop 14) s14_8 = s18_2 := by
  have hs : runViews 2 [43] s14_8 = s15_5 := by decide
  change runViews 2 ([43] ++ (commonPrefix.drop 15)) s14_8 = s18_2
  rw [runViews_append, hs]
  exact s15_5_tail

def s14_9 : List CausalView := [(.truncated [5,0]),(.truncated [5,1]),(.truncated [5,2]),(.truncated [5,3]),(.truncated [5,4]),(.truncated [5,5]),(.truncated [5,6]),(.truncated [5,7]),(.truncated [5,8]),(.truncated [5,10]),(.truncated [5,11]),(.truncated [5,12]),(.truncated [5,13]),(.truncated [2,10]),(.truncated [2,11]),(.truncated [2,12]),(.truncated [2,13]),(.truncated [2,14]),(.truncated [2,15]),(.truncated [2,16]),(.truncated [2,17]),(.truncated [2,18]),(.truncated [3,0]),(.truncated [3,1]),(.truncated [3,2]),(.truncated [3,3]),(.truncated [3,4]),(.truncated [3,5]),(.truncated [3,6]),(.truncated [3,7]),(.truncated [3,8]),(.truncated [3,9]),(.truncated [3,10]),(.truncated [3,11]),(.truncated [3,12]),(.truncated [3,13]),(.truncated [3,14]),(.truncated [3,15]),(.truncated [3,16]),(.truncated [3,17]),(.truncated [4,18]),(.truncated [5,9]),(.truncated [6,0]),(.truncated [6,1]),(.truncated [4,2]),(.truncated [4,3]),(.truncated [4,4]),(.truncated [4,5]),(.truncated [4,6]),(.truncated [4,7]),(.truncated [4,8]),(.truncated [4,9]),(.truncated [4,10]),(.truncated [4,11]),(.truncated [4,12]),(.truncated [4,13]),(.truncated [4,14]),(.truncated [4,15]),(.truncated [4,16]),(.truncated [4,17]),(.truncated [1,14]),(.truncated [1,15]),(.truncated [1,16]),(.truncated [1,17]),(.truncated [0,18]),(.truncated [1,9]),(.truncated [2,0]),(.truncated [2,1]),(.truncated [2,2]),(.truncated [2,3]),(.truncated [2,4]),(.truncated [2,5]),(.truncated [2,6]),(.truncated [2,7]),(.truncated [2,8]),(.truncated [2,9]),(.truncated [10,2]),(.truncated [10,3]),(.truncated [10,4]),(.truncated [10,5]),(.truncated [10,6]),(.truncated [10,7]),(.truncated [10,8]),(.truncated [10,9]),(.truncated [10,10]),(.truncated [10,11]),(.truncated [10,12]),(.truncated [10,13]),(.truncated [10,14]),(.truncated [10,15]),(.truncated [10,16]),(.truncated [10,17]),(.truncated [10,18]),(.truncated [11,0]),(.truncated [11,1]),(.truncated [11,2]),(.truncated [11,3]),(.truncated [11,4]),(.truncated [11,5]),(.truncated [11,6]),(.truncated [11,7]),(.truncated [11,8]),(.truncated [11,9]),(.truncated [11,10]),(.truncated [11,11]),(.truncated [11,12]),(.truncated [11,13]),(.truncated [11,14]),(.truncated [11,15]),(.truncated [11,16]),(.truncated [11,17]),(.truncated [12,2]),(.truncated [12,3]),(.truncated [12,4]),(.truncated [12,5]),(.truncated [12,6]),(.truncated [12,7]),(.truncated [12,8]),(.truncated [12,9]),(.truncated [12,10]),(.truncated [12,11]),(.truncated [12,12]),(.truncated [12,13]),(.truncated [12,14]),(.truncated [12,15]),(.truncated [12,16]),(.truncated [12,17]),(.truncated [13,0]),(.truncated [13,1]),(.truncated [13,2]),(.truncated [13,3]),(.truncated [13,4]),(.truncated [13,5]),(.truncated [13,6]),(.truncated [13,7]),(.truncated [13,8]),(.truncated [13,10]),(.truncated [13,11]),(.truncated [13,12]),(.truncated [13,13]),(.truncated [13,14]),(.truncated [13,15]),(.truncated [13,16]),(.truncated [13,17]),(.truncated [12,18]),(.truncated [13,9]),(.truncated [14,0]),(.truncated [14,1]),(.truncated [14,2]),(.truncated [14,3]),(.truncated [14,4]),(.truncated [14,5]),(.truncated [14,6]),(.truncated [14,7]),(.truncated [14,8]),(.truncated [14,9]),(.truncated [18,10]),(.truncated [18,11]),(.truncated [18,12]),(.truncated [18,13]),(.truncated [18,14]),(.truncated [18,15]),(.truncated [18,16]),(.truncated [18,17]),(.truncated [18,18])]

theorem s14_9_tail : runViews 2 (commonPrefix.drop 14) s14_9 = s18_2 := by
  have hs : runViews 2 [43] s14_9 = s15_3 := by decide
  change runViews 2 ([43] ++ (commonPrefix.drop 15)) s14_9 = s18_2
  rw [runViews_append, hs]
  exact s15_3_tail

def s14_10 : List CausalView := [(.truncated [18,10]),(.truncated [18,11]),(.truncated [18,12]),(.truncated [18,13]),(.truncated [18,14]),(.truncated [18,15]),(.truncated [18,16]),(.truncated [18,17]),(.truncated [18,18]),(.truncated [5,0]),(.truncated [5,1]),(.truncated [5,2]),(.truncated [5,3]),(.truncated [5,4]),(.truncated [5,5]),(.truncated [5,6]),(.truncated [5,7]),(.truncated [5,8]),(.truncated [5,10]),(.truncated [5,11]),(.truncated [5,12]),(.truncated [5,13]),(.truncated [2,10]),(.truncated [2,11]),(.truncated [2,12]),(.truncated [2,13]),(.truncated [2,14]),(.truncated [2,15]),(.truncated [2,16]),(.truncated [2,17]),(.truncated [2,18]),(.truncated [3,0]),(.truncated [3,1]),(.truncated [3,2]),(.truncated [3,3]),(.truncated [3,4]),(.truncated [3,5]),(.truncated [3,6]),(.truncated [3,7]),(.truncated [3,8]),(.truncated [3,9]),(.truncated [3,10]),(.truncated [3,11]),(.truncated [3,12]),(.truncated [3,13]),(.truncated [3,14]),(.truncated [3,15]),(.truncated [3,16]),(.truncated [3,17]),(.truncated [4,18]),(.truncated [5,9]),(.truncated [6,0]),(.truncated [6,1]),(.truncated [4,2]),(.truncated [4,3]),(.truncated [4,4]),(.truncated [4,5]),(.truncated [4,6]),(.truncated [4,7]),(.truncated [4,8]),(.truncated [4,9]),(.truncated [4,10]),(.truncated [4,11]),(.truncated [4,12]),(.truncated [4,13]),(.truncated [4,14]),(.truncated [4,15]),(.truncated [4,16]),(.truncated [4,17]),(.truncated [1,14]),(.truncated [1,15]),(.truncated [1,16]),(.truncated [1,17]),(.truncated [0,18]),(.truncated [1,9]),(.truncated [2,0]),(.truncated [2,1]),(.truncated [2,2]),(.truncated [2,3]),(.truncated [2,4]),(.truncated [2,5]),(.truncated [2,6]),(.truncated [2,7]),(.truncated [2,8]),(.truncated [2,9]),(.truncated [10,10]),(.truncated [10,11]),(.truncated [10,12]),(.truncated [10,13]),(.truncated [10,14]),(.truncated [10,15]),(.truncated [10,16]),(.truncated [10,17]),(.truncated [10,18]),(.truncated [11,0]),(.truncated [11,1]),(.truncated [11,2]),(.truncated [11,3]),(.truncated [11,4]),(.truncated [11,5]),(.truncated [11,6]),(.truncated [11,7]),(.truncated [11,8]),(.truncated [11,9]),(.truncated [11,10]),(.truncated [11,11]),(.truncated [11,12]),(.truncated [11,13]),(.truncated [11,14]),(.truncated [11,15]),(.truncated [11,16]),(.truncated [11,17]),(.truncated [12,18]),(.truncated [13,9]),(.truncated [14,0]),(.truncated [14,1])]

theorem s14_10_tail : runViews 2 (commonPrefix.drop 14) s14_10 = s18_1 := by
  have hs : runViews 2 [43] s14_10 = s15_6 := by decide
  change runViews 2 ([43] ++ (commonPrefix.drop 15)) s14_10 = s18_1
  rw [runViews_append, hs]
  exact s15_6_tail

def s14_11 : List CausalView := [(.truncated [10,2]),(.truncated [10,3]),(.truncated [10,4]),(.truncated [10,5]),(.truncated [10,6]),(.truncated [10,7]),(.truncated [10,8]),(.truncated [10,9]),(.truncated [10,10]),(.truncated [10,11]),(.truncated [10,12]),(.truncated [10,13]),(.truncated [10,14]),(.truncated [10,15]),(.truncated [10,16]),(.truncated [10,17]),(.truncated [10,18]),(.truncated [11,0]),(.truncated [11,1]),(.truncated [11,2]),(.truncated [11,3]),(.truncated [11,4]),(.truncated [11,5]),(.truncated [11,6]),(.truncated [11,7]),(.truncated [11,8]),(.truncated [11,9]),(.truncated [11,10]),(.truncated [11,11]),(.truncated [11,12]),(.truncated [11,13]),(.truncated [11,14]),(.truncated [11,15]),(.truncated [11,16]),(.truncated [11,17]),(.truncated [12,2]),(.truncated [12,3]),(.truncated [12,4]),(.truncated [12,5]),(.truncated [12,6]),(.truncated [12,7]),(.truncated [12,8]),(.truncated [12,9]),(.truncated [12,10]),(.truncated [12,11]),(.truncated [12,12]),(.truncated [12,13]),(.truncated [12,14]),(.truncated [12,15]),(.truncated [12,16]),(.truncated [12,17]),(.truncated [13,0]),(.truncated [13,1]),(.truncated [13,2]),(.truncated [13,3]),(.truncated [13,4]),(.truncated [13,5]),(.truncated [13,6]),(.truncated [13,7]),(.truncated [13,8]),(.truncated [13,10]),(.truncated [13,11]),(.truncated [13,12]),(.truncated [13,13]),(.truncated [13,14]),(.truncated [13,15]),(.truncated [13,16]),(.truncated [13,17]),(.truncated [12,18]),(.truncated [13,9]),(.truncated [14,0]),(.truncated [14,1]),(.truncated [14,2]),(.truncated [14,3]),(.truncated [14,4]),(.truncated [14,5]),(.truncated [14,6]),(.truncated [14,7]),(.truncated [14,8]),(.truncated [14,9]),(.truncated [18,10]),(.truncated [18,11]),(.truncated [18,12]),(.truncated [18,13]),(.truncated [18,14]),(.truncated [18,15]),(.truncated [18,16]),(.truncated [18,17]),(.truncated [18,18]),(.truncated [5,0]),(.truncated [5,1]),(.truncated [5,2]),(.truncated [5,3]),(.truncated [5,4]),(.truncated [5,5]),(.truncated [5,6]),(.truncated [5,7]),(.truncated [5,8]),(.truncated [5,10]),(.truncated [5,11]),(.truncated [5,12]),(.truncated [5,13]),(.truncated [1,14]),(.truncated [1,15]),(.truncated [1,16]),(.truncated [1,17]),(.truncated [0,18]),(.truncated [1,9]),(.truncated [2,0]),(.truncated [2,1]),(.truncated [2,2]),(.truncated [2,3]),(.truncated [2,4]),(.truncated [2,5]),(.truncated [2,6]),(.truncated [2,7]),(.truncated [2,8]),(.truncated [2,9]),(.truncated [2,10]),(.truncated [2,11]),(.truncated [2,12]),(.truncated [2,13]),(.truncated [2,14]),(.truncated [2,15]),(.truncated [2,16]),(.truncated [2,17]),(.truncated [2,18]),(.truncated [3,0]),(.truncated [3,1]),(.truncated [3,2]),(.truncated [3,3]),(.truncated [3,4]),(.truncated [3,5]),(.truncated [3,6]),(.truncated [3,7]),(.truncated [3,8]),(.truncated [3,9]),(.truncated [3,10]),(.truncated [3,11]),(.truncated [3,12]),(.truncated [3,13]),(.truncated [3,14]),(.truncated [3,15]),(.truncated [3,16]),(.truncated [3,17]),(.truncated [4,18]),(.truncated [5,9]),(.truncated [6,0]),(.truncated [6,1]),(.truncated [4,2]),(.truncated [4,3]),(.truncated [4,4]),(.truncated [4,5]),(.truncated [4,6]),(.truncated [4,7]),(.truncated [4,8]),(.truncated [4,9]),(.truncated [4,10]),(.truncated [4,11]),(.truncated [4,12]),(.truncated [4,13]),(.truncated [4,14]),(.truncated [4,15]),(.truncated [4,16]),(.truncated [4,17])]

theorem s14_11_tail : runViews 2 (commonPrefix.drop 14) s14_11 = s18_2 := by
  have hs : runViews 2 [43] s14_11 = s15_3 := by decide
  change runViews 2 ([43] ++ (commonPrefix.drop 15)) s14_11 = s18_2
  rw [runViews_append, hs]
  exact s15_3_tail


end Fusion196.VerticalStack.PrebadgeMacroCorrelation.PrefixCache
