import P196.VerticalStack.PrebadgeFixedObservationCacheMiddle

namespace Fusion196.VerticalStack.PrebadgeMacroCorrelation.PrefixCache
open Agent107.FoldedTransducer Agent107.FoldedDFA

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

def s8_0 : List CausalView := []

theorem s8_0_tail : runViews 2 (commonPrefix.drop 8) s8_0 = s18_0 := by
  have hs : runViews 2 [2] s8_0 = s9_0 := by decide
  change runViews 2 ([2] ++ (commonPrefix.drop 9)) s8_0 = s18_0
  rw [runViews_append, hs]
  exact s9_0_tail

def s8_1 : List CausalView := [(.truncated [3,7]),(.truncated [3,8]),(.truncated [2,9]),(.truncated [2,10]),(.truncated [2,11]),(.truncated [2,12])]

theorem s8_1_tail : runViews 2 (commonPrefix.drop 8) s8_1 = s18_0 := by
  have hs : runViews 2 [2] s8_1 = s9_1 := by decide
  change runViews 2 ([2] ++ (commonPrefix.drop 9)) s8_1 = s18_0
  rw [runViews_append, hs]
  exact s9_1_tail

def s8_2 : List CausalView := [(.truncated [2,15]),(.truncated [2,16])]

theorem s8_2_tail : runViews 2 (commonPrefix.drop 8) s8_2 = s18_0 := by
  have hs : runViews 2 [2] s8_2 = s9_2 := by decide
  change runViews 2 ([2] ++ (commonPrefix.drop 9)) s8_2 = s18_0
  rw [runViews_append, hs]
  exact s9_2_tail

def s8_3 : List CausalView := [(.truncated [2,13]),(.truncated [2,14]),(.truncated [2,15]),(.truncated [2,16]),(.truncated [2,17]),(.truncated [2,18]),(.truncated [2,9]),(.truncated [3,0])]

theorem s8_3_tail : runViews 2 (commonPrefix.drop 8) s8_3 = s18_1 := by
  have hs : runViews 2 [2] s8_3 = s9_3 := by decide
  change runViews 2 ([2] ++ (commonPrefix.drop 9)) s8_3 = s18_1
  rw [runViews_append, hs]
  exact s9_3_tail

def s8_4 : List CausalView := [(.truncated [3,1]),(.truncated [3,2]),(.truncated [3,3]),(.truncated [3,4]),(.truncated [3,5]),(.truncated [3,6]),(.truncated [3,7]),(.truncated [3,8])]

theorem s8_4_tail : runViews 2 (commonPrefix.drop 8) s8_4 = s18_2 := by
  have hs : runViews 2 [2] s8_4 = s9_4 := by decide
  change runViews 2 ([2] ++ (commonPrefix.drop 9)) s8_4 = s18_2
  rw [runViews_append, hs]
  exact s9_4_tail

def s8_5 : List CausalView := [(.truncated [2,9]),(.truncated [2,10]),(.truncated [2,11]),(.truncated [2,12]),(.truncated [2,13]),(.truncated [2,14]),(.truncated [2,15]),(.truncated [2,16]),(.truncated [2,17]),(.truncated [2,18])]

theorem s8_5_tail : runViews 2 (commonPrefix.drop 8) s8_5 = s18_0 := by
  have hs : runViews 2 [2] s8_5 = s9_5 := by decide
  change runViews 2 ([2] ++ (commonPrefix.drop 9)) s8_5 = s18_0
  rw [runViews_append, hs]
  exact s9_5_tail

def s8_6 : List CausalView := [(.truncated [2,9]),(.truncated [3,0]),(.truncated [3,1]),(.truncated [3,2]),(.truncated [3,3]),(.truncated [3,4]),(.truncated [3,5]),(.truncated [3,6]),(.truncated [3,7]),(.truncated [3,8])]

theorem s8_6_tail : runViews 2 (commonPrefix.drop 8) s8_6 = s18_2 := by
  have hs : runViews 2 [2] s8_6 = s9_6 := by decide
  change runViews 2 ([2] ++ (commonPrefix.drop 9)) s8_6 = s18_2
  rw [runViews_append, hs]
  exact s9_6_tail

def s8_7 : List CausalView := [(.truncated [4,17]),(.truncated [4,18])]

theorem s8_7_tail : runViews 2 (commonPrefix.drop 8) s8_7 = s18_0 := by
  have hs : runViews 2 [2] s8_7 = s9_7 := by decide
  change runViews 2 ([2] ++ (commonPrefix.drop 9)) s8_7 = s18_0
  rw [runViews_append, hs]
  exact s9_7_tail

def s8_8 : List CausalView := [(.truncated [3,5]),(.truncated [3,6]),(.truncated [3,7]),(.truncated [3,8]),(.truncated [4,11]),(.truncated [4,12]),(.truncated [4,13]),(.truncated [4,14]),(.truncated [4,15]),(.truncated [4,16]),(.truncated [4,17]),(.truncated [4,18])]

theorem s8_8_tail : runViews 2 (commonPrefix.drop 8) s8_8 = s18_0 := by
  have hs : runViews 2 [2] s8_8 = s9_8 := by decide
  change runViews 2 ([2] ++ (commonPrefix.drop 9)) s8_8 = s18_0
  rw [runViews_append, hs]
  exact s9_8_tail

def s8_9 : List CausalView := [(.truncated [4,9]),(.truncated [5,0]),(.truncated [5,1]),(.truncated [5,2]),(.truncated [5,3]),(.truncated [5,4]),(.truncated [5,5]),(.truncated [5,6])]

theorem s8_9_tail : runViews 2 (commonPrefix.drop 8) s8_9 = s18_0 := by
  have hs : runViews 2 [2] s8_9 = s9_9 := by decide
  change runViews 2 ([2] ++ (commonPrefix.drop 9)) s8_9 = s18_0
  rw [runViews_append, hs]
  exact s9_9_tail

def s8_10 : List CausalView := [(.truncated [4,15]),(.truncated [4,16])]

theorem s8_10_tail : runViews 2 (commonPrefix.drop 8) s8_10 = s18_0 := by
  have hs : runViews 2 [2] s8_10 = s9_10 := by decide
  change runViews 2 ([2] ++ (commonPrefix.drop 9)) s8_10 = s18_0
  rw [runViews_append, hs]
  exact s9_10_tail

def s8_11 : List CausalView := [(.truncated [5,7]),(.truncated [5,8]),(.truncated [5,9]),(.truncated [5,10]),(.truncated [5,11]),(.truncated [5,12]),(.truncated [4,11]),(.truncated [4,12]),(.truncated [4,13]),(.truncated [4,14]),(.truncated [4,15]),(.truncated [4,16])]

theorem s8_11_tail : runViews 2 (commonPrefix.drop 8) s8_11 = s18_0 := by
  have hs : runViews 2 [2] s8_11 = s9_11 := by decide
  change runViews 2 ([2] ++ (commonPrefix.drop 9)) s8_11 = s18_0
  rw [runViews_append, hs]
  exact s9_11_tail

def s8_12 : List CausalView := [(.truncated [4,17]),(.truncated [4,18]),(.truncated [4,9]),(.truncated [5,0]),(.truncated [5,1]),(.truncated [5,2]),(.truncated [5,3]),(.truncated [5,4])]

theorem s8_12_tail : runViews 2 (commonPrefix.drop 8) s8_12 = s18_0 := by
  have hs : runViews 2 [2] s8_12 = s9_12 := by decide
  change runViews 2 ([2] ++ (commonPrefix.drop 9)) s8_12 = s18_0
  rw [runViews_append, hs]
  exact s9_12_tail

def s8_13 : List CausalView := [(.truncated [3,3]),(.truncated [3,4])]

theorem s8_13_tail : runViews 2 (commonPrefix.drop 8) s8_13 = s18_2 := by
  have hs : runViews 2 [2] s8_13 = s9_13 := by decide
  change runViews 2 ([2] ++ (commonPrefix.drop 9)) s8_13 = s18_2
  rw [runViews_append, hs]
  exact s9_13_tail

def s8_14 : List CausalView := [(.truncated [5,5]),(.truncated [5,6])]

theorem s8_14_tail : runViews 2 (commonPrefix.drop 8) s8_14 = s18_0 := by
  have hs : runViews 2 [2] s8_14 = s9_14 := by decide
  change runViews 2 ([2] ++ (commonPrefix.drop 9)) s8_14 = s18_0
  rw [runViews_append, hs]
  exact s9_14_tail

def s8_15 : List CausalView := [(.truncated [2,13]),(.truncated [2,14]),(.truncated [2,15]),(.truncated [2,16]),(.truncated [2,17]),(.truncated [2,18]),(.truncated [2,9]),(.truncated [3,0]),(.truncated [3,1]),(.truncated [3,2]),(.truncated [3,3]),(.truncated [3,4]),(.truncated [3,5]),(.truncated [3,6]),(.truncated [3,7]),(.truncated [3,8])]

theorem s8_15_tail : runViews 2 (commonPrefix.drop 8) s8_15 = s18_2 := by
  have hs : runViews 2 [2] s8_15 = s9_15 := by decide
  change runViews 2 ([2] ++ (commonPrefix.drop 9)) s8_15 = s18_2
  rw [runViews_append, hs]
  exact s9_15_tail

def s8_16 : List CausalView := [(.truncated [2,10]),(.truncated [2,11]),(.truncated [2,12]),(.truncated [2,13]),(.truncated [2,14]),(.truncated [2,15]),(.truncated [2,16]),(.truncated [2,17]),(.truncated [2,18]),(.truncated [2,9]),(.truncated [3,0]),(.truncated [3,1]),(.truncated [3,2]),(.truncated [3,3]),(.truncated [3,4]),(.truncated [3,5]),(.truncated [3,6]),(.truncated [3,7]),(.truncated [3,8])]

theorem s8_16_tail : runViews 2 (commonPrefix.drop 8) s8_16 = s18_2 := by
  have hs : runViews 2 [2] s8_16 = s9_16 := by decide
  change runViews 2 ([2] ++ (commonPrefix.drop 9)) s8_16 = s18_2
  rw [runViews_append, hs]
  exact s9_16_tail

def s8_17 : List CausalView := [(.truncated [3,5]),(.truncated [3,6]),(.truncated [3,7]),(.truncated [3,8]),(.truncated [4,11]),(.truncated [4,12]),(.truncated [4,13]),(.truncated [4,14]),(.truncated [4,15]),(.truncated [4,16]),(.truncated [4,17]),(.truncated [4,18]),(.truncated [4,9]),(.truncated [5,0]),(.truncated [5,1]),(.truncated [5,2]),(.truncated [5,3]),(.truncated [5,4]),(.truncated [5,5]),(.truncated [5,6])]

theorem s8_17_tail : runViews 2 (commonPrefix.drop 8) s8_17 = s18_0 := by
  have hs : runViews 2 [2] s8_17 = s9_17 := by decide
  change runViews 2 ([2] ++ (commonPrefix.drop 9)) s8_17 = s18_0
  rw [runViews_append, hs]
  exact s9_17_tail

def s8_18 : List CausalView := [(.truncated [5,7]),(.truncated [5,8]),(.truncated [5,9]),(.truncated [5,10]),(.truncated [5,11]),(.truncated [5,12]),(.truncated [4,11]),(.truncated [4,12]),(.truncated [4,13]),(.truncated [4,14]),(.truncated [4,15]),(.truncated [4,16]),(.truncated [4,17]),(.truncated [4,18]),(.truncated [4,9]),(.truncated [5,0]),(.truncated [5,1]),(.truncated [5,2]),(.truncated [5,3]),(.truncated [5,4])]

theorem s8_18_tail : runViews 2 (commonPrefix.drop 8) s8_18 = s18_0 := by
  have hs : runViews 2 [2] s8_18 = s9_18 := by decide
  change runViews 2 ([2] ++ (commonPrefix.drop 9)) s8_18 = s18_0
  rw [runViews_append, hs]
  exact s9_18_tail

def s8_19 : List CausalView := [(.truncated [3,7]),(.truncated [3,8]),(.truncated [2,10]),(.truncated [2,11]),(.truncated [2,12]),(.truncated [2,13]),(.truncated [2,14]),(.truncated [2,15]),(.truncated [2,16]),(.truncated [2,17]),(.truncated [2,18]),(.truncated [2,9]),(.truncated [3,0])]

theorem s8_19_tail : runViews 2 (commonPrefix.drop 8) s8_19 = s18_1 := by
  have hs : runViews 2 [2] s8_19 = s9_19 := by decide
  change runViews 2 ([2] ++ (commonPrefix.drop 9)) s8_19 = s18_1
  rw [runViews_append, hs]
  exact s9_19_tail

def s8_20 : List CausalView := [(.truncated [3,1]),(.truncated [3,2]),(.truncated [3,3]),(.truncated [3,4]),(.truncated [3,5]),(.truncated [3,6]),(.truncated [3,7]),(.truncated [3,8]),(.truncated [2,9]),(.truncated [2,10]),(.truncated [2,11]),(.truncated [2,12]),(.truncated [2,13]),(.truncated [2,14]),(.truncated [2,15]),(.truncated [2,16]),(.truncated [2,17]),(.truncated [2,18])]

theorem s8_20_tail : runViews 2 (commonPrefix.drop 8) s8_20 = s18_2 := by
  have hs : runViews 2 [2] s8_20 = s9_20 := by decide
  change runViews 2 ([2] ++ (commonPrefix.drop 9)) s8_20 = s18_2
  rw [runViews_append, hs]
  exact s9_20_tail

def s8_21 : List CausalView := [(.truncated [2,9]),(.truncated [3,0]),(.truncated [3,1]),(.truncated [3,2]),(.truncated [3,3]),(.truncated [3,4]),(.truncated [3,5]),(.truncated [3,6]),(.truncated [3,7]),(.truncated [3,8]),(.truncated [4,11]),(.truncated [4,12]),(.truncated [4,13]),(.truncated [4,14]),(.truncated [4,15]),(.truncated [4,16]),(.truncated [4,17]),(.truncated [4,18])]

theorem s8_21_tail : runViews 2 (commonPrefix.drop 8) s8_21 = s18_2 := by
  have hs : runViews 2 [2] s8_21 = s9_21 := by decide
  change runViews 2 ([2] ++ (commonPrefix.drop 9)) s8_21 = s18_2
  rw [runViews_append, hs]
  exact s9_21_tail

def s8_22 : List CausalView := [(.truncated [4,9]),(.truncated [5,0]),(.truncated [5,1]),(.truncated [5,2]),(.truncated [5,3]),(.truncated [5,4]),(.truncated [5,5]),(.truncated [5,6]),(.truncated [5,7]),(.truncated [5,8]),(.truncated [5,9]),(.truncated [5,10]),(.truncated [5,11]),(.truncated [5,12]),(.truncated [4,11]),(.truncated [4,12]),(.truncated [4,13]),(.truncated [4,14]),(.truncated [4,15]),(.truncated [4,16])]

theorem s8_22_tail : runViews 2 (commonPrefix.drop 8) s8_22 = s18_0 := by
  have hs : runViews 2 [2] s8_22 = s9_22 := by decide
  change runViews 2 ([2] ++ (commonPrefix.drop 9)) s8_22 = s18_0
  rw [runViews_append, hs]
  exact s9_22_tail

def s7_0 : List CausalView := []

theorem s7_0_tail : runViews 2 (commonPrefix.drop 7) s7_0 = s18_0 := by
  have hs : runViews 2 [1] s7_0 = s8_0 := by decide
  change runViews 2 ([1] ++ (commonPrefix.drop 8)) s7_0 = s18_0
  rw [runViews_append, hs]
  exact s8_0_tail

def s7_1 : List CausalView := [(.truncated [11,13]),(.truncated [11,4]),(.truncated [11,5])]

theorem s7_1_tail : runViews 2 (commonPrefix.drop 7) s7_1 = s18_0 := by
  have hs : runViews 2 [1] s7_1 = s8_1 := by decide
  change runViews 2 ([1] ++ (commonPrefix.drop 8)) s7_1 = s18_0
  rw [runViews_append, hs]
  exact s8_1_tail

def s7_2 : List CausalView := [(.truncated [11,7])]

theorem s7_2_tail : runViews 2 (commonPrefix.drop 7) s7_2 = s18_0 := by
  have hs : runViews 2 [1] s7_2 = s8_2 := by decide
  change runViews 2 ([1] ++ (commonPrefix.drop 8)) s7_2 = s18_0
  rw [runViews_append, hs]
  exact s8_2_tail

def s7_3 : List CausalView := [(.truncated [11,6]),(.truncated [11,7]),(.truncated [11,8]),(.truncated [11,9])]

theorem s7_3_tail : runViews 2 (commonPrefix.drop 7) s7_3 = s18_1 := by
  have hs : runViews 2 [1] s7_3 = s8_3 := by decide
  change runViews 2 ([1] ++ (commonPrefix.drop 8)) s7_3 = s18_1
  rw [runViews_append, hs]
  exact s8_3_tail

def s7_4 : List CausalView := [(.truncated [11,10]),(.truncated [11,11]),(.truncated [11,12]),(.truncated [11,13])]

theorem s7_4_tail : runViews 2 (commonPrefix.drop 7) s7_4 = s18_2 := by
  have hs : runViews 2 [1] s7_4 = s8_4 := by decide
  change runViews 2 ([1] ++ (commonPrefix.drop 8)) s7_4 = s18_2
  rw [runViews_append, hs]
  exact s8_4_tail

def s7_5 : List CausalView := [(.truncated [11,4]),(.truncated [11,5]),(.truncated [11,6]),(.truncated [11,7]),(.truncated [11,8])]

theorem s7_5_tail : runViews 2 (commonPrefix.drop 7) s7_5 = s18_0 := by
  have hs : runViews 2 [1] s7_5 = s8_5 := by decide
  change runViews 2 ([1] ++ (commonPrefix.drop 8)) s7_5 = s18_0
  rw [runViews_append, hs]
  exact s8_5_tail

def s7_6 : List CausalView := [(.truncated [11,9]),(.truncated [11,10]),(.truncated [11,11]),(.truncated [11,12]),(.truncated [11,13])]

theorem s7_6_tail : runViews 2 (commonPrefix.drop 7) s7_6 = s18_2 := by
  have hs : runViews 2 [1] s7_6 = s8_6 := by decide
  change runViews 2 ([1] ++ (commonPrefix.drop 8)) s7_6 = s18_2
  rw [runViews_append, hs]
  exact s8_6_tail

def s7_7 : List CausalView := [(.truncated [12,8])]

theorem s7_7_tail : runViews 2 (commonPrefix.drop 7) s7_7 = s18_0 := by
  have hs : runViews 2 [1] s7_7 = s8_7 := by decide
  change runViews 2 ([1] ++ (commonPrefix.drop 8)) s7_7 = s18_0
  rw [runViews_append, hs]
  exact s8_7_tail

def s7_8 : List CausalView := [(.truncated [11,12]),(.truncated [11,13]),(.truncated [12,5]),(.truncated [12,6]),(.truncated [12,7]),(.truncated [12,8])]

theorem s7_8_tail : runViews 2 (commonPrefix.drop 7) s7_8 = s18_0 := by
  have hs : runViews 2 [1] s7_8 = s8_8 := by decide
  change runViews 2 ([1] ++ (commonPrefix.drop 8)) s7_8 = s18_0
  rw [runViews_append, hs]
  exact s8_8_tail

def s7_9 : List CausalView := [(.truncated [12,9]),(.truncated [12,10]),(.truncated [12,11]),(.truncated [12,12])]

theorem s7_9_tail : runViews 2 (commonPrefix.drop 7) s7_9 = s18_0 := by
  have hs : runViews 2 [1] s7_9 = s8_9 := by decide
  change runViews 2 ([1] ++ (commonPrefix.drop 8)) s7_9 = s18_0
  rw [runViews_append, hs]
  exact s8_9_tail

def s7_10 : List CausalView := [(.truncated [12,7])]

theorem s7_10_tail : runViews 2 (commonPrefix.drop 7) s7_10 = s18_0 := by
  have hs : runViews 2 [1] s7_10 = s8_10 := by decide
  change runViews 2 ([1] ++ (commonPrefix.drop 8)) s7_10 = s18_0
  rw [runViews_append, hs]
  exact s8_10_tail

def s7_11 : List CausalView := [(.truncated [12,13]),(.truncated [12,14]),(.truncated [12,15]),(.truncated [12,5]),(.truncated [12,6]),(.truncated [12,7])]

theorem s7_11_tail : runViews 2 (commonPrefix.drop 7) s7_11 = s18_0 := by
  have hs : runViews 2 [1] s7_11 = s8_11 := by decide
  change runViews 2 ([1] ++ (commonPrefix.drop 8)) s7_11 = s18_0
  rw [runViews_append, hs]
  exact s8_11_tail

def s7_12 : List CausalView := [(.truncated [12,8]),(.truncated [12,9]),(.truncated [12,10]),(.truncated [12,11])]

theorem s7_12_tail : runViews 2 (commonPrefix.drop 7) s7_12 = s18_0 := by
  have hs : runViews 2 [1] s7_12 = s8_12 := by decide
  change runViews 2 ([1] ++ (commonPrefix.drop 8)) s7_12 = s18_0
  rw [runViews_append, hs]
  exact s8_12_tail

def s7_13 : List CausalView := [(.truncated [11,11])]

theorem s7_13_tail : runViews 2 (commonPrefix.drop 7) s7_13 = s18_2 := by
  have hs : runViews 2 [1] s7_13 = s8_13 := by decide
  change runViews 2 ([1] ++ (commonPrefix.drop 8)) s7_13 = s18_2
  rw [runViews_append, hs]
  exact s8_13_tail

def s7_14 : List CausalView := [(.truncated [12,12])]

theorem s7_14_tail : runViews 2 (commonPrefix.drop 7) s7_14 = s18_0 := by
  have hs : runViews 2 [1] s7_14 = s8_14 := by decide
  change runViews 2 ([1] ++ (commonPrefix.drop 8)) s7_14 = s18_0
  rw [runViews_append, hs]
  exact s8_14_tail

def s7_15 : List CausalView := [(.truncated [11,6]),(.truncated [11,7]),(.truncated [11,8]),(.truncated [11,9]),(.truncated [11,10]),(.truncated [11,11]),(.truncated [11,12]),(.truncated [11,13])]

theorem s7_15_tail : runViews 2 (commonPrefix.drop 7) s7_15 = s18_2 := by
  have hs : runViews 2 [1] s7_15 = s8_15 := by decide
  change runViews 2 ([1] ++ (commonPrefix.drop 8)) s7_15 = s18_2
  rw [runViews_append, hs]
  exact s8_15_tail

def s7_16 : List CausalView := [(.truncated [11,4]),(.truncated [11,5]),(.truncated [11,6]),(.truncated [11,7]),(.truncated [11,8]),(.truncated [11,9]),(.truncated [11,10]),(.truncated [11,11]),(.truncated [11,12]),(.truncated [11,13])]

theorem s7_16_tail : runViews 2 (commonPrefix.drop 7) s7_16 = s18_2 := by
  have hs : runViews 2 [1] s7_16 = s8_16 := by decide
  change runViews 2 ([1] ++ (commonPrefix.drop 8)) s7_16 = s18_2
  rw [runViews_append, hs]
  exact s8_16_tail

def s7_17 : List CausalView := [(.truncated [11,12]),(.truncated [11,13]),(.truncated [12,5]),(.truncated [12,6]),(.truncated [12,7]),(.truncated [12,8]),(.truncated [12,9]),(.truncated [12,10]),(.truncated [12,11]),(.truncated [12,12])]

theorem s7_17_tail : runViews 2 (commonPrefix.drop 7) s7_17 = s18_0 := by
  have hs : runViews 2 [1] s7_17 = s8_17 := by decide
  change runViews 2 ([1] ++ (commonPrefix.drop 8)) s7_17 = s18_0
  rw [runViews_append, hs]
  exact s8_17_tail

def s7_18 : List CausalView := [(.truncated [12,13]),(.truncated [12,14]),(.truncated [12,15]),(.truncated [12,5]),(.truncated [12,6]),(.truncated [12,7]),(.truncated [12,8]),(.truncated [12,9]),(.truncated [12,10]),(.truncated [12,11])]

theorem s7_18_tail : runViews 2 (commonPrefix.drop 7) s7_18 = s18_0 := by
  have hs : runViews 2 [1] s7_18 = s8_18 := by decide
  change runViews 2 ([1] ++ (commonPrefix.drop 8)) s7_18 = s18_0
  rw [runViews_append, hs]
  exact s8_18_tail

def s7_19 : List CausalView := [(.truncated [11,13]),(.truncated [11,4]),(.truncated [11,5]),(.truncated [11,6]),(.truncated [11,7]),(.truncated [11,8]),(.truncated [11,9])]

theorem s7_19_tail : runViews 2 (commonPrefix.drop 7) s7_19 = s18_1 := by
  have hs : runViews 2 [1] s7_19 = s8_19 := by decide
  change runViews 2 ([1] ++ (commonPrefix.drop 8)) s7_19 = s18_1
  rw [runViews_append, hs]
  exact s8_19_tail

def s7_20 : List CausalView := [(.truncated [11,10]),(.truncated [11,11]),(.truncated [11,12]),(.truncated [11,13]),(.truncated [11,4]),(.truncated [11,5]),(.truncated [11,6]),(.truncated [11,7]),(.truncated [11,8])]

theorem s7_20_tail : runViews 2 (commonPrefix.drop 7) s7_20 = s18_2 := by
  have hs : runViews 2 [1] s7_20 = s8_20 := by decide
  change runViews 2 ([1] ++ (commonPrefix.drop 8)) s7_20 = s18_2
  rw [runViews_append, hs]
  exact s8_20_tail

def s7_21 : List CausalView := [(.truncated [11,9]),(.truncated [11,10]),(.truncated [11,11]),(.truncated [11,12]),(.truncated [11,13]),(.truncated [12,5]),(.truncated [12,6]),(.truncated [12,7]),(.truncated [12,8])]

theorem s7_21_tail : runViews 2 (commonPrefix.drop 7) s7_21 = s18_2 := by
  have hs : runViews 2 [1] s7_21 = s8_21 := by decide
  change runViews 2 ([1] ++ (commonPrefix.drop 8)) s7_21 = s18_2
  rw [runViews_append, hs]
  exact s8_21_tail

def s7_22 : List CausalView := [(.truncated [12,9]),(.truncated [12,10]),(.truncated [12,11]),(.truncated [12,12]),(.truncated [12,13]),(.truncated [12,14]),(.truncated [12,15]),(.truncated [12,5]),(.truncated [12,6]),(.truncated [12,7])]

theorem s7_22_tail : runViews 2 (commonPrefix.drop 7) s7_22 = s18_0 := by
  have hs : runViews 2 [1] s7_22 = s8_22 := by decide
  change runViews 2 ([1] ++ (commonPrefix.drop 8)) s7_22 = s18_0
  rw [runViews_append, hs]
  exact s8_22_tail

def s6_0 : List CausalView := []

theorem s6_0_tail : runViews 2 (commonPrefix.drop 6) s6_0 = s18_0 := by
  have hs : runViews 2 [21] s6_0 = s7_0 := by decide
  change runViews 2 ([21] ++ (commonPrefix.drop 7)) s6_0 = s18_0
  rw [runViews_append, hs]
  exact s7_0_tail

def s6_1 : List CausalView := [(.truncated [14,8]),(.truncated [14,9])]

theorem s6_1_tail : runViews 2 (commonPrefix.drop 6) s6_1 = s18_0 := by
  have hs : runViews 2 [21] s6_1 = s7_1 := by decide
  change runViews 2 ([21] ++ (commonPrefix.drop 7)) s6_1 = s18_0
  rw [runViews_append, hs]
  exact s7_1_tail

def s6_2 : List CausalView := [(.truncated [14,11])]

theorem s6_2_tail : runViews 2 (commonPrefix.drop 6) s6_2 = s18_0 := by
  have hs : runViews 2 [21] s6_2 = s7_2 := by decide
  change runViews 2 ([21] ++ (commonPrefix.drop 7)) s6_2 = s18_0
  rw [runViews_append, hs]
  exact s7_2_tail

def s6_3 : List CausalView := [(.truncated [14,10]),(.truncated [14,11]),(.truncated [14,12]),(.truncated [14,13])]

theorem s6_3_tail : runViews 2 (commonPrefix.drop 6) s6_3 = s18_1 := by
  have hs : runViews 2 [21] s6_3 = s7_3 := by decide
  change runViews 2 ([21] ++ (commonPrefix.drop 7)) s6_3 = s18_1
  rw [runViews_append, hs]
  exact s7_3_tail

def s6_4 : List CausalView := [(.truncated [14,14]),(.truncated [14,15]),(.truncated [14,16]),(.truncated [14,17]),(.truncated [14,8])]

theorem s6_4_tail : runViews 2 (commonPrefix.drop 6) s6_4 = s18_2 := by
  have hs : runViews 2 [21] s6_4 = s7_4 := by decide
  change runViews 2 ([21] ++ (commonPrefix.drop 7)) s6_4 = s18_2
  rw [runViews_append, hs]
  exact s7_4_tail

def s6_5 : List CausalView := [(.truncated [14,9]),(.truncated [14,10]),(.truncated [14,11]),(.truncated [14,12])]

theorem s6_5_tail : runViews 2 (commonPrefix.drop 6) s6_5 = s18_0 := by
  have hs : runViews 2 [21] s6_5 = s7_5 := by decide
  change runViews 2 ([21] ++ (commonPrefix.drop 7)) s6_5 = s18_0
  rw [runViews_append, hs]
  exact s7_5_tail

def s6_6 : List CausalView := [(.truncated [14,13]),(.truncated [14,14]),(.truncated [14,15]),(.truncated [14,16]),(.truncated [14,17])]

theorem s6_6_tail : runViews 2 (commonPrefix.drop 6) s6_6 = s18_2 := by
  have hs : runViews 2 [21] s6_6 = s7_6 := by decide
  change runViews 2 ([21] ++ (commonPrefix.drop 7)) s6_6 = s18_2
  rw [runViews_append, hs]
  exact s7_6_tail

def s6_7 : List CausalView := [(.truncated [15,11])]

theorem s6_7_tail : runViews 2 (commonPrefix.drop 6) s6_7 = s18_0 := by
  have hs : runViews 2 [21] s6_7 = s7_7 := by decide
  change runViews 2 ([21] ++ (commonPrefix.drop 7)) s6_7 = s18_0
  rw [runViews_append, hs]
  exact s7_7_tail

def s6_8 : List CausalView := [(.truncated [14,16]),(.truncated [14,17]),(.truncated [14,8]),(.truncated [15,9]),(.truncated [15,10]),(.truncated [15,11])]

theorem s6_8_tail : runViews 2 (commonPrefix.drop 6) s6_8 = s18_0 := by
  have hs : runViews 2 [21] s6_8 = s7_8 := by decide
  change runViews 2 ([21] ++ (commonPrefix.drop 7)) s6_8 = s18_0
  rw [runViews_append, hs]
  exact s7_8_tail

def s6_9 : List CausalView := [(.truncated [15,12]),(.truncated [15,13]),(.truncated [15,14]),(.truncated [15,15])]

theorem s6_9_tail : runViews 2 (commonPrefix.drop 6) s6_9 = s18_0 := by
  have hs : runViews 2 [21] s6_9 = s7_9 := by decide
  change runViews 2 ([21] ++ (commonPrefix.drop 7)) s6_9 = s18_0
  rw [runViews_append, hs]
  exact s7_9_tail

def s6_10 : List CausalView := [(.truncated [15,10])]

theorem s6_10_tail : runViews 2 (commonPrefix.drop 6) s6_10 = s18_0 := by
  have hs : runViews 2 [21] s6_10 = s7_10 := by decide
  change runViews 2 ([21] ++ (commonPrefix.drop 7)) s6_10 = s18_0
  rw [runViews_append, hs]
  exact s7_10_tail

def s6_11 : List CausalView := [(.truncated [15,16]),(.truncated [15,17]),(.truncated [15,18]),(.truncated [15,9]),(.truncated [15,10])]

theorem s6_11_tail : runViews 2 (commonPrefix.drop 6) s6_11 = s18_0 := by
  have hs : runViews 2 [21] s6_11 = s7_11 := by decide
  change runViews 2 ([21] ++ (commonPrefix.drop 7)) s6_11 = s18_0
  rw [runViews_append, hs]
  exact s7_11_tail

def s6_12 : List CausalView := [(.truncated [15,11]),(.truncated [15,12]),(.truncated [15,13]),(.truncated [15,14])]

theorem s6_12_tail : runViews 2 (commonPrefix.drop 6) s6_12 = s18_0 := by
  have hs : runViews 2 [21] s6_12 = s7_12 := by decide
  change runViews 2 ([21] ++ (commonPrefix.drop 7)) s6_12 = s18_0
  rw [runViews_append, hs]
  exact s7_12_tail

def s6_13 : List CausalView := [(.truncated [14,15])]

theorem s6_13_tail : runViews 2 (commonPrefix.drop 6) s6_13 = s18_2 := by
  have hs : runViews 2 [21] s6_13 = s7_13 := by decide
  change runViews 2 ([21] ++ (commonPrefix.drop 7)) s6_13 = s18_2
  rw [runViews_append, hs]
  exact s7_13_tail

def s6_14 : List CausalView := [(.truncated [15,15])]

theorem s6_14_tail : runViews 2 (commonPrefix.drop 6) s6_14 = s18_0 := by
  have hs : runViews 2 [21] s6_14 = s7_14 := by decide
  change runViews 2 ([21] ++ (commonPrefix.drop 7)) s6_14 = s18_0
  rw [runViews_append, hs]
  exact s7_14_tail

def s6_15 : List CausalView := [(.truncated [14,10]),(.truncated [14,11]),(.truncated [14,12]),(.truncated [14,13]),(.truncated [14,14]),(.truncated [14,15]),(.truncated [14,16]),(.truncated [14,17]),(.truncated [14,8])]

theorem s6_15_tail : runViews 2 (commonPrefix.drop 6) s6_15 = s18_2 := by
  have hs : runViews 2 [21] s6_15 = s7_15 := by decide
  change runViews 2 ([21] ++ (commonPrefix.drop 7)) s6_15 = s18_2
  rw [runViews_append, hs]
  exact s7_15_tail

def s6_16 : List CausalView := [(.truncated [14,9]),(.truncated [14,10]),(.truncated [14,11]),(.truncated [14,12]),(.truncated [14,13]),(.truncated [14,14]),(.truncated [14,15]),(.truncated [14,16]),(.truncated [14,17])]

theorem s6_16_tail : runViews 2 (commonPrefix.drop 6) s6_16 = s18_2 := by
  have hs : runViews 2 [21] s6_16 = s7_16 := by decide
  change runViews 2 ([21] ++ (commonPrefix.drop 7)) s6_16 = s18_2
  rw [runViews_append, hs]
  exact s7_16_tail

def s6_17 : List CausalView := [(.truncated [14,16]),(.truncated [14,17]),(.truncated [14,8]),(.truncated [15,9]),(.truncated [15,10]),(.truncated [15,11]),(.truncated [15,12]),(.truncated [15,13]),(.truncated [15,14]),(.truncated [15,15])]

theorem s6_17_tail : runViews 2 (commonPrefix.drop 6) s6_17 = s18_0 := by
  have hs : runViews 2 [21] s6_17 = s7_17 := by decide
  change runViews 2 ([21] ++ (commonPrefix.drop 7)) s6_17 = s18_0
  rw [runViews_append, hs]
  exact s7_17_tail

def s6_18 : List CausalView := [(.truncated [15,16]),(.truncated [15,17]),(.truncated [15,18]),(.truncated [15,9]),(.truncated [15,10]),(.truncated [15,11]),(.truncated [15,12]),(.truncated [15,13]),(.truncated [15,14])]

theorem s6_18_tail : runViews 2 (commonPrefix.drop 6) s6_18 = s18_0 := by
  have hs : runViews 2 [21] s6_18 = s7_18 := by decide
  change runViews 2 ([21] ++ (commonPrefix.drop 7)) s6_18 = s18_0
  rw [runViews_append, hs]
  exact s7_18_tail

def s6_19 : List CausalView := [(.truncated [14,8]),(.truncated [14,9]),(.truncated [14,10]),(.truncated [14,11]),(.truncated [14,12]),(.truncated [14,13])]

theorem s6_19_tail : runViews 2 (commonPrefix.drop 6) s6_19 = s18_1 := by
  have hs : runViews 2 [21] s6_19 = s7_19 := by decide
  change runViews 2 ([21] ++ (commonPrefix.drop 7)) s6_19 = s18_1
  rw [runViews_append, hs]
  exact s7_19_tail

def s6_20 : List CausalView := [(.truncated [14,14]),(.truncated [14,15]),(.truncated [14,16]),(.truncated [14,17]),(.truncated [14,8]),(.truncated [14,9]),(.truncated [14,10]),(.truncated [14,11]),(.truncated [14,12])]

theorem s6_20_tail : runViews 2 (commonPrefix.drop 6) s6_20 = s18_2 := by
  have hs : runViews 2 [21] s6_20 = s7_20 := by decide
  change runViews 2 ([21] ++ (commonPrefix.drop 7)) s6_20 = s18_2
  rw [runViews_append, hs]
  exact s7_20_tail

def s6_21 : List CausalView := [(.truncated [14,13]),(.truncated [14,14]),(.truncated [14,15]),(.truncated [14,16]),(.truncated [14,17]),(.truncated [14,8]),(.truncated [15,9]),(.truncated [15,10]),(.truncated [15,11])]

theorem s6_21_tail : runViews 2 (commonPrefix.drop 6) s6_21 = s18_2 := by
  have hs : runViews 2 [21] s6_21 = s7_21 := by decide
  change runViews 2 ([21] ++ (commonPrefix.drop 7)) s6_21 = s18_2
  rw [runViews_append, hs]
  exact s7_21_tail

def s6_22 : List CausalView := [(.truncated [15,12]),(.truncated [15,13]),(.truncated [15,14]),(.truncated [15,15]),(.truncated [15,16]),(.truncated [15,17]),(.truncated [15,18]),(.truncated [15,9]),(.truncated [15,10])]

theorem s6_22_tail : runViews 2 (commonPrefix.drop 6) s6_22 = s18_0 := by
  have hs : runViews 2 [21] s6_22 = s7_22 := by decide
  change runViews 2 ([21] ++ (commonPrefix.drop 7)) s6_22 = s18_0
  rw [runViews_append, hs]
  exact s7_22_tail

def s5_0 : List CausalView := []

theorem s5_0_tail : runViews 2 (commonPrefix.drop 5) s5_0 = s18_0 := by
  have hs : runViews 2 [30] s5_0 = s6_0 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_0 = s18_0
  rw [runViews_append, hs]
  exact s6_0_tail

def s5_1 : List CausalView := [(.truncated [16,18]),(.truncated [7,1]),(.truncated [7,2])]

theorem s5_1_tail : runViews 2 (commonPrefix.drop 5) s5_1 = s18_0 := by
  have hs : runViews 2 [30] s5_1 = s6_1 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_1 = s18_0
  rw [runViews_append, hs]
  exact s6_1_tail

def s5_2 : List CausalView := [(.truncated [7,4])]

theorem s5_2_tail : runViews 2 (commonPrefix.drop 5) s5_2 = s18_0 := by
  have hs : runViews 2 [30] s5_2 = s6_2 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_2 = s18_0
  rw [runViews_append, hs]
  exact s6_2_tail

def s5_3 : List CausalView := [(.truncated [7,3]),(.truncated [7,4]),(.truncated [7,5]),(.truncated [7,6])]

theorem s5_3_tail : runViews 2 (commonPrefix.drop 5) s5_3 = s18_1 := by
  have hs : runViews 2 [30] s5_3 = s6_3 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_3 = s18_1
  rw [runViews_append, hs]
  exact s6_3_tail

def s5_4 : List CausalView := [(.truncated [7,7]),(.truncated [7,8]),(.truncated [7,9]),(.truncated [7,10]),(.truncated [7,1])]

theorem s5_4_tail : runViews 2 (commonPrefix.drop 5) s5_4 = s18_2 := by
  have hs : runViews 2 [30] s5_4 = s6_4 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_4 = s18_2
  rw [runViews_append, hs]
  exact s6_4_tail

def s5_5 : List CausalView := [(.truncated [7,2]),(.truncated [7,3]),(.truncated [7,4]),(.truncated [7,5])]

theorem s5_5_tail : runViews 2 (commonPrefix.drop 5) s5_5 = s18_0 := by
  have hs : runViews 2 [30] s5_5 = s6_5 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_5 = s18_0
  rw [runViews_append, hs]
  exact s6_5_tail

def s5_6 : List CausalView := [(.truncated [7,6]),(.truncated [7,7]),(.truncated [7,8]),(.truncated [7,9])]

theorem s5_6_tail : runViews 2 (commonPrefix.drop 5) s5_6 = s18_2 := by
  have hs : runViews 2 [30] s5_6 = s6_6 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_6 = s18_2
  rw [runViews_append, hs]
  exact s6_6_tail

def s5_7 : List CausalView := [(.truncated [8,3])]

theorem s5_7_tail : runViews 2 (commonPrefix.drop 5) s5_7 = s18_0 := by
  have hs : runViews 2 [30] s5_7 = s6_7 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_7 = s18_0
  rw [runViews_append, hs]
  exact s6_7_tail

def s5_8 : List CausalView := [(.truncated [7,9]),(.truncated [7,10]),(.truncated [8,1]),(.truncated [8,2]),(.truncated [8,3])]

theorem s5_8_tail : runViews 2 (commonPrefix.drop 5) s5_8 = s18_0 := by
  have hs : runViews 2 [30] s5_8 = s6_8 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_8 = s18_0
  rw [runViews_append, hs]
  exact s6_8_tail

def s5_9 : List CausalView := [(.truncated [8,4]),(.truncated [8,5]),(.truncated [8,6]),(.truncated [8,7])]

theorem s5_9_tail : runViews 2 (commonPrefix.drop 5) s5_9 = s18_0 := by
  have hs : runViews 2 [30] s5_9 = s6_9 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_9 = s18_0
  rw [runViews_append, hs]
  exact s6_9_tail

def s5_10 : List CausalView := [(.truncated [8,2])]

theorem s5_10_tail : runViews 2 (commonPrefix.drop 5) s5_10 = s18_0 := by
  have hs : runViews 2 [30] s5_10 = s6_10 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_10 = s18_0
  rw [runViews_append, hs]
  exact s6_10_tail

def s5_11 : List CausalView := [(.truncated [8,8]),(.truncated [8,9]),(.truncated [8,10]),(.truncated [8,11]),(.truncated [8,2])]

theorem s5_11_tail : runViews 2 (commonPrefix.drop 5) s5_11 = s18_0 := by
  have hs : runViews 2 [30] s5_11 = s6_11 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_11 = s18_0
  rw [runViews_append, hs]
  exact s6_11_tail

def s5_12 : List CausalView := [(.truncated [8,3]),(.truncated [8,4]),(.truncated [8,5]),(.truncated [8,6])]

theorem s5_12_tail : runViews 2 (commonPrefix.drop 5) s5_12 = s18_0 := by
  have hs : runViews 2 [30] s5_12 = s6_12 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_12 = s18_0
  rw [runViews_append, hs]
  exact s6_12_tail

def s5_13 : List CausalView := [(.truncated [16,18])]

theorem s5_13_tail : runViews 2 (commonPrefix.drop 5) s5_13 = s18_0 := by
  have hs : runViews 2 [30] s5_13 = s6_0 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_13 = s18_0
  rw [runViews_append, hs]
  exact s6_0_tail

def s5_14 : List CausalView := [(.truncated [7,8])]

theorem s5_14_tail : runViews 2 (commonPrefix.drop 5) s5_14 = s18_2 := by
  have hs : runViews 2 [30] s5_14 = s6_13 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_14 = s18_2
  rw [runViews_append, hs]
  exact s6_13_tail

def s5_15 : List CausalView := [(.truncated [8,7])]

theorem s5_15_tail : runViews 2 (commonPrefix.drop 5) s5_15 = s18_0 := by
  have hs : runViews 2 [30] s5_15 = s6_14 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_15 = s18_0
  rw [runViews_append, hs]
  exact s6_14_tail

def s5_16 : List CausalView := [(.truncated [10,9])]

theorem s5_16_tail : runViews 2 (commonPrefix.drop 5) s5_16 = s18_0 := by
  have hs : runViews 2 [30] s5_16 = s6_0 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_16 = s18_0
  rw [runViews_append, hs]
  exact s6_0_tail

def s5_17 : List CausalView := [(.truncated [10,9]),(.truncated [10,10]),(.truncated [10,11]),(.truncated [10,12])]

theorem s5_17_tail : runViews 2 (commonPrefix.drop 5) s5_17 = s18_0 := by
  have hs : runViews 2 [30] s5_17 = s6_0 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_17 = s18_0
  rw [runViews_append, hs]
  exact s6_0_tail

def s5_18 : List CausalView := [(.truncated [11,8])]

theorem s5_18_tail : runViews 2 (commonPrefix.drop 5) s5_18 = s18_0 := by
  have hs : runViews 2 [30] s5_18 = s6_0 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_18 = s18_0
  rw [runViews_append, hs]
  exact s6_0_tail

def s5_19 : List CausalView := [(.truncated [9,11]),(.truncated [9,12]),(.truncated [10,3]),(.truncated [11,5]),(.truncated [11,6])]

theorem s5_19_tail : runViews 2 (commonPrefix.drop 5) s5_19 = s18_0 := by
  have hs : runViews 2 [30] s5_19 = s6_0 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_19 = s18_0
  rw [runViews_append, hs]
  exact s6_0_tail

def s5_20 : List CausalView := [(.truncated [11,7]),(.truncated [11,8]),(.truncated [11,9]),(.truncated [11,10])]

theorem s5_20_tail : runViews 2 (commonPrefix.drop 5) s5_20 = s18_0 := by
  have hs : runViews 2 [30] s5_20 = s6_0 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_20 = s18_0
  rw [runViews_append, hs]
  exact s6_0_tail

def s5_21 : List CausalView := [(.truncated [11,7])]

theorem s5_21_tail : runViews 2 (commonPrefix.drop 5) s5_21 = s18_0 := by
  have hs : runViews 2 [30] s5_21 = s6_0 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_21 = s18_0
  rw [runViews_append, hs]
  exact s6_0_tail

def s5_22 : List CausalView := [(.truncated [11,11]),(.truncated [11,12]),(.truncated [11,13]),(.truncated [11,14]),(.truncated [11,5])]

theorem s5_22_tail : runViews 2 (commonPrefix.drop 5) s5_22 = s18_0 := by
  have hs : runViews 2 [30] s5_22 = s6_0 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_22 = s18_0
  rw [runViews_append, hs]
  exact s6_0_tail

def s5_23 : List CausalView := [(.truncated [11,6]),(.truncated [11,7]),(.truncated [11,8]),(.truncated [11,9])]

theorem s5_23_tail : runViews 2 (commonPrefix.drop 5) s5_23 = s18_0 := by
  have hs : runViews 2 [30] s5_23 = s6_0 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_23 = s18_0
  rw [runViews_append, hs]
  exact s6_0_tail

def s5_24 : List CausalView := [(.truncated [12,6])]

theorem s5_24_tail : runViews 2 (commonPrefix.drop 5) s5_24 = s18_0 := by
  have hs : runViews 2 [30] s5_24 = s6_0 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_24 = s18_0
  rw [runViews_append, hs]
  exact s6_0_tail

def s5_25 : List CausalView := [(.truncated [11,10]),(.truncated [11,11]),(.truncated [11,12]),(.truncated [11,13])]

theorem s5_25_tail : runViews 2 (commonPrefix.drop 5) s5_25 = s18_0 := by
  have hs : runViews 2 [30] s5_25 = s6_0 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_25 = s18_0
  rw [runViews_append, hs]
  exact s6_0_tail

def s5_26 : List CausalView := [(.truncated [11,13]),(.truncated [11,14]),(.truncated [12,5]),(.truncated [12,6]),(.truncated [12,7])]

theorem s5_26_tail : runViews 2 (commonPrefix.drop 5) s5_26 = s18_0 := by
  have hs : runViews 2 [30] s5_26 = s6_0 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_26 = s18_0
  rw [runViews_append, hs]
  exact s6_0_tail

def s5_27 : List CausalView := [(.truncated [12,8]),(.truncated [12,9]),(.truncated [12,10]),(.truncated [12,11])]

theorem s5_27_tail : runViews 2 (commonPrefix.drop 5) s5_27 = s18_0 := by
  have hs : runViews 2 [30] s5_27 = s6_0 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_27 = s18_0
  rw [runViews_append, hs]
  exact s6_0_tail

def s5_28 : List CausalView := [(.truncated [12,12]),(.truncated [12,13]),(.truncated [12,14]),(.truncated [12,15]),(.truncated [12,6])]

theorem s5_28_tail : runViews 2 (commonPrefix.drop 5) s5_28 = s18_0 := by
  have hs : runViews 2 [30] s5_28 = s6_0 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_28 = s18_0
  rw [runViews_append, hs]
  exact s6_0_tail

def s5_29 : List CausalView := [(.truncated [9,12])]

theorem s5_29_tail : runViews 2 (commonPrefix.drop 5) s5_29 = s18_0 := by
  have hs : runViews 2 [30] s5_29 = s6_0 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_29 = s18_0
  rw [runViews_append, hs]
  exact s6_0_tail

def s5_30 : List CausalView := [(.truncated [12,7]),(.truncated [12,8]),(.truncated [12,9]),(.truncated [12,10])]

theorem s5_30_tail : runViews 2 (commonPrefix.drop 5) s5_30 = s18_0 := by
  have hs : runViews 2 [30] s5_30 = s6_0 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_30 = s18_0
  rw [runViews_append, hs]
  exact s6_0_tail

def s5_31 : List CausalView := [(.truncated [12,11]),(.truncated [12,12]),(.truncated [12,13]),(.truncated [12,14])]

theorem s5_31_tail : runViews 2 (commonPrefix.drop 5) s5_31 = s18_0 := by
  have hs : runViews 2 [30] s5_31 = s6_0 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_31 = s18_0
  rw [runViews_append, hs]
  exact s6_0_tail

def s5_32 : List CausalView := [(.truncated [11,12])]

theorem s5_32_tail : runViews 2 (commonPrefix.drop 5) s5_32 = s18_0 := by
  have hs : runViews 2 [30] s5_32 = s6_0 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_32 = s18_0
  rw [runViews_append, hs]
  exact s6_0_tail

def s5_33 : List CausalView := [(.truncated [12,11])]

theorem s5_33_tail : runViews 2 (commonPrefix.drop 5) s5_33 = s18_0 := by
  have hs : runViews 2 [30] s5_33 = s6_0 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_33 = s18_0
  rw [runViews_append, hs]
  exact s6_0_tail

def s5_34 : List CausalView := [(.truncated [12,10])]

theorem s5_34_tail : runViews 2 (commonPrefix.drop 5) s5_34 = s18_0 := by
  have hs : runViews 2 [30] s5_34 = s6_0 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_34 = s18_0
  rw [runViews_append, hs]
  exact s6_0_tail

def s5_35 : List CausalView := [(.truncated [15,11])]

theorem s5_35_tail : runViews 2 (commonPrefix.drop 5) s5_35 = s18_0 := by
  have hs : runViews 2 [30] s5_35 = s6_0 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_35 = s18_0
  rw [runViews_append, hs]
  exact s6_0_tail

def s5_36 : List CausalView := [(.truncated [15,11]),(.truncated [15,12]),(.truncated [15,13]),(.truncated [15,14])]

theorem s5_36_tail : runViews 2 (commonPrefix.drop 5) s5_36 = s18_0 := by
  have hs : runViews 2 [30] s5_36 = s6_0 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_36 = s18_0
  rw [runViews_append, hs]
  exact s6_0_tail

def s5_37 : List CausalView := [(.truncated [15,15]),(.truncated [15,16]),(.truncated [15,17]),(.truncated [15,18]),(.truncated [15,9])]

theorem s5_37_tail : runViews 2 (commonPrefix.drop 5) s5_37 = s18_0 := by
  have hs : runViews 2 [30] s5_37 = s6_0 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_37 = s18_0
  rw [runViews_append, hs]
  exact s6_0_tail

def s5_38 : List CausalView := [(.truncated [15,10]),(.truncated [15,11]),(.truncated [15,12]),(.truncated [15,13])]

theorem s5_38_tail : runViews 2 (commonPrefix.drop 5) s5_38 = s18_0 := by
  have hs : runViews 2 [30] s5_38 = s6_0 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_38 = s18_0
  rw [runViews_append, hs]
  exact s6_0_tail

def s5_39 : List CausalView := [(.truncated [15,14]),(.truncated [15,15]),(.truncated [15,16]),(.truncated [15,17])]

theorem s5_39_tail : runViews 2 (commonPrefix.drop 5) s5_39 = s18_0 := by
  have hs : runViews 2 [30] s5_39 = s6_0 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_39 = s18_0
  rw [runViews_append, hs]
  exact s6_0_tail

def s5_40 : List CausalView := [(.truncated [16,10])]

theorem s5_40_tail : runViews 2 (commonPrefix.drop 5) s5_40 = s18_0 := by
  have hs : runViews 2 [30] s5_40 = s6_0 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_40 = s18_0
  rw [runViews_append, hs]
  exact s6_0_tail

def s5_41 : List CausalView := [(.truncated [15,17]),(.truncated [15,18]),(.truncated [16,9]),(.truncated [16,10]),(.truncated [16,11])]

theorem s5_41_tail : runViews 2 (commonPrefix.drop 5) s5_41 = s18_0 := by
  have hs : runViews 2 [30] s5_41 = s6_0 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_41 = s18_0
  rw [runViews_append, hs]
  exact s6_0_tail

def s5_42 : List CausalView := [(.truncated [16,12]),(.truncated [16,13]),(.truncated [16,14]),(.truncated [16,15])]

theorem s5_42_tail : runViews 2 (commonPrefix.drop 5) s5_42 = s18_0 := by
  have hs : runViews 2 [30] s5_42 = s6_0 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_42 = s18_0
  rw [runViews_append, hs]
  exact s6_0_tail

def s5_43 : List CausalView := [(.truncated [16,16]),(.truncated [16,17]),(.truncated [16,18])]

theorem s5_43_tail : runViews 2 (commonPrefix.drop 5) s5_43 = s18_0 := by
  have hs : runViews 2 [30] s5_43 = s6_0 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_43 = s18_0
  rw [runViews_append, hs]
  exact s6_0_tail

def s5_44 : List CausalView := [(.truncated [7,3]),(.truncated [7,4]),(.truncated [7,5]),(.truncated [7,6]),(.truncated [7,7]),(.truncated [7,8]),(.truncated [7,9]),(.truncated [7,10]),(.truncated [7,1])]

theorem s5_44_tail : runViews 2 (commonPrefix.drop 5) s5_44 = s18_2 := by
  have hs : runViews 2 [30] s5_44 = s6_15 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_44 = s18_2
  rw [runViews_append, hs]
  exact s6_15_tail

def s5_45 : List CausalView := [(.truncated [7,2]),(.truncated [7,3]),(.truncated [7,4]),(.truncated [7,5]),(.truncated [7,6]),(.truncated [7,7]),(.truncated [7,8]),(.truncated [7,9])]

theorem s5_45_tail : runViews 2 (commonPrefix.drop 5) s5_45 = s18_2 := by
  have hs : runViews 2 [30] s5_45 = s6_16 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_45 = s18_2
  rw [runViews_append, hs]
  exact s6_16_tail

def s5_46 : List CausalView := [(.truncated [7,9]),(.truncated [7,10]),(.truncated [8,1]),(.truncated [8,2]),(.truncated [8,3]),(.truncated [8,4]),(.truncated [8,5]),(.truncated [8,6]),(.truncated [8,7])]

theorem s5_46_tail : runViews 2 (commonPrefix.drop 5) s5_46 = s18_0 := by
  have hs : runViews 2 [30] s5_46 = s6_17 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_46 = s18_0
  rw [runViews_append, hs]
  exact s6_17_tail

def s5_47 : List CausalView := [(.truncated [8,8]),(.truncated [8,9]),(.truncated [8,10]),(.truncated [8,11]),(.truncated [8,2]),(.truncated [8,3]),(.truncated [8,4]),(.truncated [8,5]),(.truncated [8,6])]

theorem s5_47_tail : runViews 2 (commonPrefix.drop 5) s5_47 = s18_0 := by
  have hs : runViews 2 [30] s5_47 = s6_18 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_47 = s18_0
  rw [runViews_append, hs]
  exact s6_18_tail

def s5_48 : List CausalView := [(.truncated [16,18]),(.truncated [7,1]),(.truncated [7,2]),(.truncated [7,3]),(.truncated [7,4]),(.truncated [7,5]),(.truncated [7,6])]

theorem s5_48_tail : runViews 2 (commonPrefix.drop 5) s5_48 = s18_1 := by
  have hs : runViews 2 [30] s5_48 = s6_19 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_48 = s18_1
  rw [runViews_append, hs]
  exact s6_19_tail

def s5_49 : List CausalView := [(.truncated [7,7]),(.truncated [7,8]),(.truncated [7,9]),(.truncated [7,10]),(.truncated [7,1]),(.truncated [7,2]),(.truncated [7,3]),(.truncated [7,4]),(.truncated [7,5])]

theorem s5_49_tail : runViews 2 (commonPrefix.drop 5) s5_49 = s18_2 := by
  have hs : runViews 2 [30] s5_49 = s6_20 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_49 = s18_2
  rw [runViews_append, hs]
  exact s6_20_tail

def s5_50 : List CausalView := [(.truncated [7,6]),(.truncated [7,7]),(.truncated [7,8]),(.truncated [7,9]),(.truncated [7,10]),(.truncated [8,1]),(.truncated [8,2]),(.truncated [8,3])]

theorem s5_50_tail : runViews 2 (commonPrefix.drop 5) s5_50 = s18_2 := by
  have hs : runViews 2 [30] s5_50 = s6_21 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_50 = s18_2
  rw [runViews_append, hs]
  exact s6_21_tail

def s5_51 : List CausalView := [(.truncated [8,4]),(.truncated [8,5]),(.truncated [8,6]),(.truncated [8,7]),(.truncated [8,8]),(.truncated [8,9]),(.truncated [8,10]),(.truncated [8,11]),(.truncated [8,2])]

theorem s5_51_tail : runViews 2 (commonPrefix.drop 5) s5_51 = s18_0 := by
  have hs : runViews 2 [30] s5_51 = s6_22 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_51 = s18_0
  rw [runViews_append, hs]
  exact s6_22_tail

def s5_52 : List CausalView := [(.truncated [8,8]),(.truncated [8,9]),(.truncated [8,10]),(.truncated [8,11]),(.truncated [8,2]),(.truncated [8,3]),(.truncated [8,4]),(.truncated [8,5]),(.truncated [8,6]),(.truncated [10,9]),(.truncated [10,10]),(.truncated [10,11]),(.truncated [10,12])]

theorem s5_52_tail : runViews 2 (commonPrefix.drop 5) s5_52 = s18_0 := by
  have hs : runViews 2 [30] s5_52 = s6_18 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_52 = s18_0
  rw [runViews_append, hs]
  exact s6_18_tail

def s5_53 : List CausalView := [(.truncated [9,11]),(.truncated [9,12]),(.truncated [10,3]),(.truncated [11,5]),(.truncated [11,6]),(.truncated [11,7]),(.truncated [11,8]),(.truncated [11,9]),(.truncated [11,10])]

theorem s5_53_tail : runViews 2 (commonPrefix.drop 5) s5_53 = s18_0 := by
  have hs : runViews 2 [30] s5_53 = s6_0 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_53 = s18_0
  rw [runViews_append, hs]
  exact s6_0_tail

def s5_54 : List CausalView := [(.truncated [11,11]),(.truncated [11,12]),(.truncated [11,13]),(.truncated [11,14]),(.truncated [11,5]),(.truncated [11,6]),(.truncated [11,7]),(.truncated [11,8]),(.truncated [11,9])]

theorem s5_54_tail : runViews 2 (commonPrefix.drop 5) s5_54 = s18_0 := by
  have hs : runViews 2 [30] s5_54 = s6_0 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_54 = s18_0
  rw [runViews_append, hs]
  exact s6_0_tail

def s5_55 : List CausalView := [(.truncated [11,10]),(.truncated [11,11]),(.truncated [11,12]),(.truncated [11,13]),(.truncated [11,14]),(.truncated [12,5]),(.truncated [12,6]),(.truncated [12,7])]

theorem s5_55_tail : runViews 2 (commonPrefix.drop 5) s5_55 = s18_0 := by
  have hs : runViews 2 [30] s5_55 = s6_0 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_55 = s18_0
  rw [runViews_append, hs]
  exact s6_0_tail

def s5_56 : List CausalView := [(.truncated [12,8]),(.truncated [12,9]),(.truncated [12,10]),(.truncated [12,11]),(.truncated [12,12]),(.truncated [12,13]),(.truncated [12,14]),(.truncated [12,15]),(.truncated [12,6])]

theorem s5_56_tail : runViews 2 (commonPrefix.drop 5) s5_56 = s18_0 := by
  have hs : runViews 2 [30] s5_56 = s6_0 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_56 = s18_0
  rw [runViews_append, hs]
  exact s6_0_tail

def s5_57 : List CausalView := [(.truncated [12,7]),(.truncated [12,8]),(.truncated [12,9]),(.truncated [12,10]),(.truncated [12,11]),(.truncated [12,12]),(.truncated [12,13]),(.truncated [12,14]),(.truncated [9,11]),(.truncated [9,12]),(.truncated [10,3]),(.truncated [11,5]),(.truncated [11,6])]

theorem s5_57_tail : runViews 2 (commonPrefix.drop 5) s5_57 = s18_0 := by
  have hs : runViews 2 [30] s5_57 = s6_0 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_57 = s18_0
  rw [runViews_append, hs]
  exact s6_0_tail

def s5_58 : List CausalView := [(.truncated [11,7]),(.truncated [11,8]),(.truncated [11,9]),(.truncated [11,10]),(.truncated [11,11]),(.truncated [11,12]),(.truncated [11,13]),(.truncated [11,14]),(.truncated [11,5])]

theorem s5_58_tail : runViews 2 (commonPrefix.drop 5) s5_58 = s18_0 := by
  have hs : runViews 2 [30] s5_58 = s6_0 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_58 = s18_0
  rw [runViews_append, hs]
  exact s6_0_tail

def s5_59 : List CausalView := [(.truncated [11,6]),(.truncated [11,7]),(.truncated [11,8]),(.truncated [11,9]),(.truncated [11,10]),(.truncated [11,11]),(.truncated [11,12]),(.truncated [11,13])]

theorem s5_59_tail : runViews 2 (commonPrefix.drop 5) s5_59 = s18_0 := by
  have hs : runViews 2 [30] s5_59 = s6_0 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_59 = s18_0
  rw [runViews_append, hs]
  exact s6_0_tail

def s5_60 : List CausalView := [(.truncated [11,13]),(.truncated [11,14]),(.truncated [12,5]),(.truncated [12,6]),(.truncated [12,7]),(.truncated [12,8]),(.truncated [12,9]),(.truncated [12,10]),(.truncated [12,11])]

theorem s5_60_tail : runViews 2 (commonPrefix.drop 5) s5_60 = s18_0 := by
  have hs : runViews 2 [30] s5_60 = s6_0 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_60 = s18_0
  rw [runViews_append, hs]
  exact s6_0_tail

def s5_61 : List CausalView := [(.truncated [12,12]),(.truncated [12,13]),(.truncated [12,14]),(.truncated [12,15]),(.truncated [12,6]),(.truncated [12,7]),(.truncated [12,8]),(.truncated [12,9]),(.truncated [12,10])]

theorem s5_61_tail : runViews 2 (commonPrefix.drop 5) s5_61 = s18_0 := by
  have hs : runViews 2 [30] s5_61 = s6_0 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_61 = s18_0
  rw [runViews_append, hs]
  exact s6_0_tail

def s5_62 : List CausalView := [(.truncated [15,11]),(.truncated [15,12]),(.truncated [15,13]),(.truncated [15,14]),(.truncated [15,15]),(.truncated [15,16]),(.truncated [15,17]),(.truncated [15,18]),(.truncated [15,9])]

theorem s5_62_tail : runViews 2 (commonPrefix.drop 5) s5_62 = s18_0 := by
  have hs : runViews 2 [30] s5_62 = s6_0 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_62 = s18_0
  rw [runViews_append, hs]
  exact s6_0_tail

def s5_63 : List CausalView := [(.truncated [15,10]),(.truncated [15,11]),(.truncated [15,12]),(.truncated [15,13]),(.truncated [15,14]),(.truncated [15,15]),(.truncated [15,16]),(.truncated [15,17])]

theorem s5_63_tail : runViews 2 (commonPrefix.drop 5) s5_63 = s18_0 := by
  have hs : runViews 2 [30] s5_63 = s6_0 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_63 = s18_0
  rw [runViews_append, hs]
  exact s6_0_tail

def s5_64 : List CausalView := [(.truncated [15,17]),(.truncated [15,18]),(.truncated [16,9]),(.truncated [16,10]),(.truncated [16,11]),(.truncated [16,12]),(.truncated [16,13]),(.truncated [16,14]),(.truncated [16,15])]

theorem s5_64_tail : runViews 2 (commonPrefix.drop 5) s5_64 = s18_0 := by
  have hs : runViews 2 [30] s5_64 = s6_0 := by decide
  change runViews 2 ([30] ++ (commonPrefix.drop 6)) s5_64 = s18_0
  rw [runViews_append, hs]
  exact s6_0_tail

def cacheAt : Nat → List CausalView
  | 0 => s5_0
  | 1 => s5_1
  | 2 => s5_2
  | 3 => s5_3
  | 4 => s5_4
  | 5 => s5_5
  | 6 => s5_6
  | 7 => s5_7
  | 8 => s5_8
  | 9 => s5_9
  | 10 => s5_10
  | 11 => s5_11
  | 12 => s5_12
  | 13 => s5_13
  | 14 => s5_14
  | 15 => s5_15
  | 16 => s5_16
  | 17 => s5_17
  | 18 => s5_18
  | 19 => s5_19
  | 20 => s5_20
  | 21 => s5_21
  | 22 => s5_22
  | 23 => s5_23
  | 24 => s5_24
  | 25 => s5_25
  | 26 => s5_26
  | 27 => s5_27
  | 28 => s5_28
  | 29 => s5_29
  | 30 => s5_30
  | 31 => s5_31
  | 32 => s5_32
  | 33 => s5_33
  | 34 => s5_34
  | 35 => s5_35
  | 36 => s5_36
  | 37 => s5_37
  | 38 => s5_38
  | 39 => s5_39
  | 40 => s5_40
  | 41 => s5_41
  | 42 => s5_42
  | 43 => s5_43
  | 44 => s5_44
  | 45 => s5_45
  | 46 => s5_46
  | 47 => s5_47
  | 48 => s5_48
  | 49 => s5_49
  | 50 => s5_50
  | 51 => s5_51
  | 52 => s5_52
  | 53 => s5_53
  | 54 => s5_54
  | 55 => s5_55
  | 56 => s5_56
  | 57 => s5_57
  | 58 => s5_58
  | 59 => s5_59
  | 60 => s5_60
  | 61 => s5_61
  | 62 => s5_62
  | 63 => s5_63
  | 64 => s5_64
  | _ => []

def suffixCovered (xs : List CausalView) : Prop :=
  prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) xs) ys) = true

theorem cacheAt_covered : ∀ i : Nat, suffixCovered (cacheAt i)
  | 0 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_0) ys) = true
    rw [s5_0_tail]
    exact s18_0_covered
  | 1 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_1) ys) = true
    rw [s5_1_tail]
    exact s18_0_covered
  | 2 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_2) ys) = true
    rw [s5_2_tail]
    exact s18_0_covered
  | 3 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_3) ys) = true
    rw [s5_3_tail]
    exact s18_1_covered
  | 4 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_4) ys) = true
    rw [s5_4_tail]
    exact s18_2_covered
  | 5 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_5) ys) = true
    rw [s5_5_tail]
    exact s18_0_covered
  | 6 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_6) ys) = true
    rw [s5_6_tail]
    exact s18_2_covered
  | 7 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_7) ys) = true
    rw [s5_7_tail]
    exact s18_0_covered
  | 8 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_8) ys) = true
    rw [s5_8_tail]
    exact s18_0_covered
  | 9 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_9) ys) = true
    rw [s5_9_tail]
    exact s18_0_covered
  | 10 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_10) ys) = true
    rw [s5_10_tail]
    exact s18_0_covered
  | 11 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_11) ys) = true
    rw [s5_11_tail]
    exact s18_0_covered
  | 12 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_12) ys) = true
    rw [s5_12_tail]
    exact s18_0_covered
  | 13 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_13) ys) = true
    rw [s5_13_tail]
    exact s18_0_covered
  | 14 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_14) ys) = true
    rw [s5_14_tail]
    exact s18_2_covered
  | 15 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_15) ys) = true
    rw [s5_15_tail]
    exact s18_0_covered
  | 16 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_16) ys) = true
    rw [s5_16_tail]
    exact s18_0_covered
  | 17 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_17) ys) = true
    rw [s5_17_tail]
    exact s18_0_covered
  | 18 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_18) ys) = true
    rw [s5_18_tail]
    exact s18_0_covered
  | 19 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_19) ys) = true
    rw [s5_19_tail]
    exact s18_0_covered
  | 20 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_20) ys) = true
    rw [s5_20_tail]
    exact s18_0_covered
  | 21 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_21) ys) = true
    rw [s5_21_tail]
    exact s18_0_covered
  | 22 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_22) ys) = true
    rw [s5_22_tail]
    exact s18_0_covered
  | 23 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_23) ys) = true
    rw [s5_23_tail]
    exact s18_0_covered
  | 24 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_24) ys) = true
    rw [s5_24_tail]
    exact s18_0_covered
  | 25 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_25) ys) = true
    rw [s5_25_tail]
    exact s18_0_covered
  | 26 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_26) ys) = true
    rw [s5_26_tail]
    exact s18_0_covered
  | 27 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_27) ys) = true
    rw [s5_27_tail]
    exact s18_0_covered
  | 28 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_28) ys) = true
    rw [s5_28_tail]
    exact s18_0_covered
  | 29 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_29) ys) = true
    rw [s5_29_tail]
    exact s18_0_covered
  | 30 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_30) ys) = true
    rw [s5_30_tail]
    exact s18_0_covered
  | 31 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_31) ys) = true
    rw [s5_31_tail]
    exact s18_0_covered
  | 32 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_32) ys) = true
    rw [s5_32_tail]
    exact s18_0_covered
  | 33 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_33) ys) = true
    rw [s5_33_tail]
    exact s18_0_covered
  | 34 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_34) ys) = true
    rw [s5_34_tail]
    exact s18_0_covered
  | 35 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_35) ys) = true
    rw [s5_35_tail]
    exact s18_0_covered
  | 36 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_36) ys) = true
    rw [s5_36_tail]
    exact s18_0_covered
  | 37 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_37) ys) = true
    rw [s5_37_tail]
    exact s18_0_covered
  | 38 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_38) ys) = true
    rw [s5_38_tail]
    exact s18_0_covered
  | 39 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_39) ys) = true
    rw [s5_39_tail]
    exact s18_0_covered
  | 40 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_40) ys) = true
    rw [s5_40_tail]
    exact s18_0_covered
  | 41 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_41) ys) = true
    rw [s5_41_tail]
    exact s18_0_covered
  | 42 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_42) ys) = true
    rw [s5_42_tail]
    exact s18_0_covered
  | 43 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_43) ys) = true
    rw [s5_43_tail]
    exact s18_0_covered
  | 44 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_44) ys) = true
    rw [s5_44_tail]
    exact s18_2_covered
  | 45 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_45) ys) = true
    rw [s5_45_tail]
    exact s18_2_covered
  | 46 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_46) ys) = true
    rw [s5_46_tail]
    exact s18_0_covered
  | 47 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_47) ys) = true
    rw [s5_47_tail]
    exact s18_0_covered
  | 48 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_48) ys) = true
    rw [s5_48_tail]
    exact s18_1_covered
  | 49 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_49) ys) = true
    rw [s5_49_tail]
    exact s18_2_covered
  | 50 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_50) ys) = true
    rw [s5_50_tail]
    exact s18_2_covered
  | 51 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_51) ys) = true
    rw [s5_51_tail]
    exact s18_0_covered
  | 52 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_52) ys) = true
    rw [s5_52_tail]
    exact s18_0_covered
  | 53 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_53) ys) = true
    rw [s5_53_tail]
    exact s18_0_covered
  | 54 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_54) ys) = true
    rw [s5_54_tail]
    exact s18_0_covered
  | 55 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_55) ys) = true
    rw [s5_55_tail]
    exact s18_0_covered
  | 56 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_56) ys) = true
    rw [s5_56_tail]
    exact s18_0_covered
  | 57 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_57) ys) = true
    rw [s5_57_tail]
    exact s18_0_covered
  | 58 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_58) ys) = true
    rw [s5_58_tail]
    exact s18_0_covered
  | 59 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_59) ys) = true
    rw [s5_59_tail]
    exact s18_0_covered
  | 60 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_60) ys) = true
    rw [s5_60_tail]
    exact s18_0_covered
  | 61 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_61) ys) = true
    rw [s5_61_tail]
    exact s18_0_covered
  | 62 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_62) ys) = true
    rw [s5_62_tail]
    exact s18_0_covered
  | 63 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_63) ys) = true
    rw [s5_63_tail]
    exact s18_0_covered
  | 64 => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) s5_64) ys) = true
    rw [s5_64_tail]
    exact s18_0_covered
  | Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (n))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) => by
    change prefixGroups_2.any (fun ys => sameViews (runViews 2 (commonPrefix.drop 5) []) ys) = true
    decide

def headMatches (r : CausalView × Nat) : Bool :=
  decide (runViews 2 (commonPrefix.take 5) [r.1] = cacheAt r.2)

theorem prefixCovered_of_headMatch (r : CausalView × Nat)
    (h : headMatches r = true) :
    prefixCovered prefixGroups_2 2 r.1 = true := by
  have hh : runViews 2 (commonPrefix.take 5) [r.1] = cacheAt r.2 :=
    of_decide_eq_true h
  have hw : runViews 2 commonPrefix [r.1] =
      runViews 2 (commonPrefix.drop 5) (cacheAt r.2) := by
    change runViews 2 ((commonPrefix.take 5) ++ (commonPrefix.drop 5)) [r.1] =
      runViews 2 (commonPrefix.drop 5) (cacheAt r.2)
    rw [runViews_append, hh]
  unfold prefixCovered
  rw [hw]
  exact cacheAt_covered r.2

theorem rows_cover (rows : List (CausalView × Nat))
    (h : rows.all headMatches = true) :
    (rows.map Prod.fst).all (prefixCovered prefixGroups_2 2) = true := by
  apply List.all_eq_true.mpr
  intro v hv
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hv
  exact prefixCovered_of_headMatch r ((List.all_eq_true.mp h) r hr)

#print axioms cacheAt_covered
#print axioms prefixCovered_of_headMatch
#print axioms rows_cover

end Fusion196.VerticalStack.PrebadgeMacroCorrelation.PrefixCache
