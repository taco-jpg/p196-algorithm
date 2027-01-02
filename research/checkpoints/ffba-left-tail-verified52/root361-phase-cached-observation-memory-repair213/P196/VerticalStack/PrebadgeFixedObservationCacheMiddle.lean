import P196.VerticalStack.PrebadgeFixedObservationCacheTerminal

namespace Fusion196.VerticalStack.PrebadgeMacroCorrelation.PrefixCache
open Agent107.FoldedTransducer Agent107.FoldedDFA

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

def s13_0 : List CausalView := []

theorem s13_0_tail : runViews 2 (commonPrefix.drop 13) s13_0 = s18_0 := by
  have hs : runViews 2 [0] s13_0 = s14_0 := by decide
  change runViews 2 ([0] ++ (commonPrefix.drop 14)) s13_0 = s18_0
  rw [runViews_append, hs]
  exact s14_0_tail

def s13_1 : List CausalView := [(.truncated [11,1]),(.truncated [11,2]),(.truncated [11,3]),(.truncated [11,4]),(.truncated [9,5]),(.truncated [9,6]),(.truncated [9,7]),(.truncated [9,8]),(.truncated [9,10]),(.truncated [9,11]),(.truncated [9,12]),(.truncated [9,13]),(.truncated [9,14]),(.truncated [9,15]),(.truncated [9,16]),(.truncated [9,17]),(.truncated [9,18]),(.truncated [11,0]),(.truncated [10,1]),(.truncated [10,2]),(.truncated [10,3]),(.truncated [10,4]),(.truncated [10,5]),(.truncated [10,6]),(.truncated [10,7]),(.truncated [10,8]),(.truncated [10,9]),(.truncated [10,10]),(.truncated [10,11]),(.truncated [10,12]),(.truncated [10,13]),(.truncated [10,14]),(.truncated [10,15]),(.truncated [10,16]),(.truncated [0,17]),(.truncated [0,18]),(.truncated [0,9]),(.truncated [1,0]),(.truncated [1,1]),(.truncated [1,2]),(.truncated [1,3]),(.truncated [1,4]),(.truncated [9,9])]

theorem s13_1_tail : runViews 2 (commonPrefix.drop 13) s13_1 = s18_0 := by
  have hs : runViews 2 [0] s13_1 = s14_1 := by decide
  change runViews 2 ([0] ++ (commonPrefix.drop 14)) s13_1 = s18_0
  rw [runViews_append, hs]
  exact s14_1_tail

def s13_2 : List CausalView := [(.truncated [1,1]),(.truncated [1,2]),(.truncated [1,3]),(.truncated [1,4]),(.truncated [1,5]),(.truncated [1,6]),(.truncated [1,7]),(.truncated [1,8]),(.truncated [1,9]),(.truncated [1,10]),(.truncated [1,11]),(.truncated [1,12]),(.truncated [1,13]),(.truncated [1,14]),(.truncated [1,15]),(.truncated [1,16]),(.truncated [1,17]),(.truncated [1,18]),(.truncated [3,0]),(.truncated [2,1]),(.truncated [2,2]),(.truncated [2,3]),(.truncated [2,4]),(.truncated [2,5]),(.truncated [2,6]),(.truncated [2,7]),(.truncated [2,8]),(.truncated [2,9]),(.truncated [2,10]),(.truncated [2,11]),(.truncated [2,12])]

theorem s13_2_tail : runViews 2 (commonPrefix.drop 13) s13_2 = s18_0 := by
  have hs : runViews 2 [0] s13_2 = s14_2 := by decide
  change runViews 2 ([0] ++ (commonPrefix.drop 14)) s13_2 = s18_0
  rw [runViews_append, hs]
  exact s14_2_tail

def s13_3 : List CausalView := [(.truncated [9,9]),(.truncated [2,10]),(.truncated [2,11]),(.truncated [2,12]),(.truncated [2,13]),(.truncated [2,14]),(.truncated [2,15]),(.truncated [2,16]),(.truncated [1,5]),(.truncated [1,6]),(.truncated [1,7]),(.truncated [1,8]),(.truncated [1,9]),(.truncated [1,10]),(.truncated [1,11]),(.truncated [1,12]),(.truncated [1,13]),(.truncated [1,14]),(.truncated [1,15]),(.truncated [1,16]),(.truncated [1,17]),(.truncated [1,18]),(.truncated [2,9]),(.truncated [3,0]),(.truncated [2,1]),(.truncated [2,2]),(.truncated [2,3]),(.truncated [2,4]),(.truncated [2,5]),(.truncated [2,6]),(.truncated [2,7]),(.truncated [2,8]),(.truncated [0,17]),(.truncated [0,18]),(.truncated [0,9]),(.truncated [1,0]),(.truncated [1,1]),(.truncated [1,2]),(.truncated [1,3]),(.truncated [1,4]),(.truncated [5,5]),(.truncated [5,6]),(.truncated [5,7]),(.truncated [5,8]),(.truncated [5,9]),(.truncated [5,10]),(.truncated [5,11]),(.truncated [5,12]),(.truncated [5,13]),(.truncated [5,14]),(.truncated [5,15]),(.truncated [5,16]),(.truncated [5,17]),(.truncated [5,18]),(.truncated [6,9]),(.truncated [7,0])]

theorem s13_3_tail : runViews 2 (commonPrefix.drop 13) s13_3 = s18_1 := by
  have hs : runViews 2 [0] s13_3 = s14_3 := by decide
  change runViews 2 ([0] ++ (commonPrefix.drop 14)) s13_3 = s18_1
  rw [runViews_append, hs]
  exact s14_3_tail

def s13_4 : List CausalView := [(.truncated [5,1]),(.truncated [5,2]),(.truncated [5,3]),(.truncated [5,4]),(.truncated [5,5]),(.truncated [5,6]),(.truncated [5,7]),(.truncated [5,8]),(.truncated [5,9]),(.truncated [5,10]),(.truncated [5,11]),(.truncated [5,12]),(.truncated [5,13]),(.truncated [5,14]),(.truncated [5,15]),(.truncated [5,16]),(.truncated [5,17]),(.truncated [5,18]),(.truncated [6,1]),(.truncated [6,2]),(.truncated [6,3]),(.truncated [6,4]),(.truncated [6,5]),(.truncated [6,6]),(.truncated [6,7]),(.truncated [6,8]),(.truncated [6,10]),(.truncated [6,11]),(.truncated [6,12]),(.truncated [6,13]),(.truncated [6,14]),(.truncated [6,15]),(.truncated [6,16]),(.truncated [6,17]),(.truncated [6,18]),(.truncated [6,9]),(.truncated [7,0]),(.truncated [7,1]),(.truncated [7,2]),(.truncated [7,3]),(.truncated [7,4]),(.truncated [10,17]),(.truncated [10,18]),(.truncated [11,1]),(.truncated [11,2]),(.truncated [11,3]),(.truncated [11,4]),(.truncated [9,5]),(.truncated [9,6]),(.truncated [9,7]),(.truncated [9,8]),(.truncated [9,9]),(.truncated [9,10]),(.truncated [9,11]),(.truncated [9,12]),(.truncated [9,13]),(.truncated [9,14]),(.truncated [9,15]),(.truncated [9,16]),(.truncated [9,17]),(.truncated [9,18]),(.truncated [11,0]),(.truncated [10,1]),(.truncated [10,2]),(.truncated [10,3]),(.truncated [10,4]),(.truncated [10,5]),(.truncated [10,6]),(.truncated [10,7]),(.truncated [10,8]),(.truncated [10,9]),(.truncated [10,10]),(.truncated [10,11]),(.truncated [10,12]),(.truncated [10,13]),(.truncated [10,14]),(.truncated [10,15]),(.truncated [10,16])]

theorem s13_4_tail : runViews 2 (commonPrefix.drop 13) s13_4 = s18_2 := by
  have hs : runViews 2 [0] s13_4 = s14_4 := by decide
  change runViews 2 ([0] ++ (commonPrefix.drop 14)) s13_4 = s18_2
  rw [runViews_append, hs]
  exact s14_4_tail

def s13_5 : List CausalView := [(.truncated [9,9]),(.truncated [2,10]),(.truncated [2,11]),(.truncated [2,12]),(.truncated [2,13]),(.truncated [2,14]),(.truncated [2,15]),(.truncated [2,16]),(.truncated [0,17]),(.truncated [0,18]),(.truncated [0,9]),(.truncated [1,0]),(.truncated [1,1]),(.truncated [1,2]),(.truncated [1,3]),(.truncated [1,4]),(.truncated [1,5]),(.truncated [1,6]),(.truncated [1,7]),(.truncated [1,8]),(.truncated [1,9]),(.truncated [1,10]),(.truncated [1,11]),(.truncated [1,12]),(.truncated [1,13]),(.truncated [1,14]),(.truncated [1,15]),(.truncated [1,16]),(.truncated [1,17]),(.truncated [1,18]),(.truncated [2,9]),(.truncated [3,0]),(.truncated [2,1]),(.truncated [2,2]),(.truncated [2,3]),(.truncated [2,4]),(.truncated [2,5]),(.truncated [2,6]),(.truncated [2,7]),(.truncated [2,8])]

theorem s13_5_tail : runViews 2 (commonPrefix.drop 13) s13_5 = s18_0 := by
  have hs : runViews 2 [0] s13_5 = s14_5 := by decide
  change runViews 2 ([0] ++ (commonPrefix.drop 14)) s13_5 = s18_0
  rw [runViews_append, hs]
  exact s14_5_tail

def s13_6 : List CausalView := [(.truncated [0,17]),(.truncated [0,18]),(.truncated [0,9]),(.truncated [1,0]),(.truncated [1,1]),(.truncated [1,2]),(.truncated [1,3]),(.truncated [1,4]),(.truncated [5,1]),(.truncated [5,2]),(.truncated [5,3]),(.truncated [5,4]),(.truncated [5,5]),(.truncated [5,6]),(.truncated [5,7]),(.truncated [5,8]),(.truncated [5,9]),(.truncated [5,10]),(.truncated [5,11]),(.truncated [5,12]),(.truncated [5,13]),(.truncated [5,14]),(.truncated [5,15]),(.truncated [5,16]),(.truncated [5,17]),(.truncated [5,18]),(.truncated [6,1]),(.truncated [6,2]),(.truncated [6,3]),(.truncated [6,4]),(.truncated [6,5]),(.truncated [6,6]),(.truncated [6,7]),(.truncated [6,8]),(.truncated [6,10]),(.truncated [6,11]),(.truncated [6,12]),(.truncated [6,13]),(.truncated [6,14]),(.truncated [6,15]),(.truncated [6,16]),(.truncated [6,17]),(.truncated [6,18]),(.truncated [6,9]),(.truncated [7,0]),(.truncated [7,1]),(.truncated [7,2]),(.truncated [7,3]),(.truncated [7,4]),(.truncated [10,17]),(.truncated [10,18]),(.truncated [11,1]),(.truncated [11,2]),(.truncated [11,3]),(.truncated [11,4]),(.truncated [9,5]),(.truncated [9,6]),(.truncated [9,7]),(.truncated [9,8]),(.truncated [9,9]),(.truncated [9,10]),(.truncated [9,11]),(.truncated [9,12]),(.truncated [9,13]),(.truncated [9,14]),(.truncated [9,15]),(.truncated [9,16]),(.truncated [9,17]),(.truncated [9,18]),(.truncated [11,0]),(.truncated [10,1]),(.truncated [10,2]),(.truncated [10,3]),(.truncated [10,4]),(.truncated [10,5]),(.truncated [10,6]),(.truncated [10,7]),(.truncated [10,8]),(.truncated [10,9]),(.truncated [10,10]),(.truncated [10,11]),(.truncated [10,12]),(.truncated [10,13]),(.truncated [10,14]),(.truncated [10,15]),(.truncated [10,16])]

theorem s13_6_tail : runViews 2 (commonPrefix.drop 13) s13_6 = s18_2 := by
  have hs : runViews 2 [0] s13_6 = s14_6 := by decide
  change runViews 2 ([0] ++ (commonPrefix.drop 14)) s13_6 = s18_2
  rw [runViews_append, hs]
  exact s14_6_tail

def s13_7 : List CausalView := [(.truncated [10,17]),(.truncated [10,18]),(.truncated [11,1]),(.truncated [11,2]),(.truncated [11,3]),(.truncated [11,4]),(.truncated [9,5]),(.truncated [9,6]),(.truncated [9,7]),(.truncated [9,8]),(.truncated [9,9]),(.truncated [9,10]),(.truncated [9,11]),(.truncated [9,12]),(.truncated [9,13]),(.truncated [9,14]),(.truncated [9,15]),(.truncated [9,16]),(.truncated [9,17]),(.truncated [9,18]),(.truncated [11,0]),(.truncated [10,1]),(.truncated [10,2]),(.truncated [10,3]),(.truncated [10,4]),(.truncated [10,5]),(.truncated [10,6]),(.truncated [10,7]),(.truncated [10,8]),(.truncated [10,9]),(.truncated [10,10]),(.truncated [10,11]),(.truncated [10,12]),(.truncated [10,13]),(.truncated [10,14]),(.truncated [10,15]),(.truncated [10,16])]

theorem s13_7_tail : runViews 2 (commonPrefix.drop 13) s13_7 = s18_0 := by
  have hs : runViews 2 [0] s13_7 = s14_7 := by decide
  change runViews 2 ([0] ++ (commonPrefix.drop 14)) s13_7 = s18_0
  rw [runViews_append, hs]
  exact s14_7_tail

def s13_8 : List CausalView := [(.truncated [5,17]),(.truncated [5,18]),(.truncated [6,1]),(.truncated [6,2]),(.truncated [6,3]),(.truncated [6,4]),(.truncated [6,5]),(.truncated [6,6]),(.truncated [6,7]),(.truncated [6,8]),(.truncated [6,10]),(.truncated [6,11]),(.truncated [6,12]),(.truncated [6,13]),(.truncated [6,14]),(.truncated [6,15]),(.truncated [6,16]),(.truncated [6,17]),(.truncated [6,18]),(.truncated [6,9]),(.truncated [7,0]),(.truncated [7,1]),(.truncated [7,2]),(.truncated [7,3]),(.truncated [7,4]),(.truncated [9,5]),(.truncated [9,6]),(.truncated [9,7]),(.truncated [9,8]),(.truncated [9,9]),(.truncated [9,10]),(.truncated [9,11]),(.truncated [9,12])]

theorem s13_8_tail : runViews 2 (commonPrefix.drop 13) s13_8 = s18_2 := by
  have hs : runViews 2 [0] s13_8 = s14_8 := by decide
  change runViews 2 ([0] ++ (commonPrefix.drop 14)) s13_8 = s18_2
  rw [runViews_append, hs]
  exact s14_8_tail

def s13_9 : List CausalView := [(.truncated [2,10]),(.truncated [2,11]),(.truncated [2,12]),(.truncated [2,13]),(.truncated [2,14]),(.truncated [2,15]),(.truncated [2,16]),(.truncated [1,5]),(.truncated [1,6]),(.truncated [1,7]),(.truncated [1,8]),(.truncated [1,9]),(.truncated [1,10]),(.truncated [1,11]),(.truncated [1,12]),(.truncated [1,13]),(.truncated [1,14]),(.truncated [1,15]),(.truncated [1,16]),(.truncated [1,17]),(.truncated [1,18]),(.truncated [2,9]),(.truncated [3,0]),(.truncated [2,1]),(.truncated [2,2]),(.truncated [2,3]),(.truncated [2,4]),(.truncated [2,5]),(.truncated [2,6]),(.truncated [2,7]),(.truncated [2,8]),(.truncated [0,17]),(.truncated [0,18]),(.truncated [0,9]),(.truncated [1,0]),(.truncated [1,1]),(.truncated [1,2]),(.truncated [1,3]),(.truncated [1,4]),(.truncated [5,1]),(.truncated [5,2]),(.truncated [5,3]),(.truncated [5,4]),(.truncated [5,5]),(.truncated [5,6]),(.truncated [5,7]),(.truncated [5,8]),(.truncated [5,9]),(.truncated [5,10]),(.truncated [5,11]),(.truncated [5,12]),(.truncated [5,13]),(.truncated [5,14]),(.truncated [5,15]),(.truncated [5,16]),(.truncated [5,17]),(.truncated [5,18]),(.truncated [6,1]),(.truncated [6,2]),(.truncated [6,3]),(.truncated [6,4]),(.truncated [6,5]),(.truncated [6,6]),(.truncated [6,7]),(.truncated [6,8]),(.truncated [6,10]),(.truncated [6,11]),(.truncated [6,12]),(.truncated [6,13]),(.truncated [6,14]),(.truncated [6,15]),(.truncated [6,16]),(.truncated [6,17]),(.truncated [6,18]),(.truncated [6,9]),(.truncated [7,0]),(.truncated [7,1]),(.truncated [7,2]),(.truncated [7,3]),(.truncated [7,4]),(.truncated [10,17]),(.truncated [10,18]),(.truncated [11,1]),(.truncated [11,2]),(.truncated [11,3]),(.truncated [11,4]),(.truncated [9,5]),(.truncated [9,6]),(.truncated [9,7]),(.truncated [9,8]),(.truncated [9,9]),(.truncated [9,10]),(.truncated [9,11]),(.truncated [9,12]),(.truncated [9,13]),(.truncated [9,14]),(.truncated [9,15]),(.truncated [9,16]),(.truncated [9,17]),(.truncated [9,18]),(.truncated [11,0]),(.truncated [10,1]),(.truncated [10,2]),(.truncated [10,3]),(.truncated [10,4]),(.truncated [10,5]),(.truncated [10,6]),(.truncated [10,7]),(.truncated [10,8]),(.truncated [10,9]),(.truncated [10,10]),(.truncated [10,11]),(.truncated [10,12]),(.truncated [10,13]),(.truncated [10,14]),(.truncated [10,15]),(.truncated [10,16])]

theorem s13_9_tail : runViews 2 (commonPrefix.drop 13) s13_9 = s18_2 := by
  have hs : runViews 2 [0] s13_9 = s14_9 := by decide
  change runViews 2 ([0] ++ (commonPrefix.drop 14)) s13_9 = s18_2
  rw [runViews_append, hs]
  exact s14_9_tail

def s13_10 : List CausalView := [(.truncated [11,1]),(.truncated [11,2]),(.truncated [11,3]),(.truncated [11,4]),(.truncated [9,5]),(.truncated [9,6]),(.truncated [9,7]),(.truncated [9,8]),(.truncated [9,10]),(.truncated [9,11]),(.truncated [9,12]),(.truncated [9,13]),(.truncated [9,14]),(.truncated [9,15]),(.truncated [9,16]),(.truncated [9,17]),(.truncated [9,18]),(.truncated [11,0]),(.truncated [10,1]),(.truncated [10,2]),(.truncated [10,3]),(.truncated [10,4]),(.truncated [10,5]),(.truncated [10,6]),(.truncated [10,7]),(.truncated [10,8]),(.truncated [10,9]),(.truncated [10,10]),(.truncated [10,11]),(.truncated [10,12]),(.truncated [10,13]),(.truncated [10,14]),(.truncated [10,15]),(.truncated [10,16]),(.truncated [9,9]),(.truncated [2,10]),(.truncated [2,11]),(.truncated [2,12]),(.truncated [2,13]),(.truncated [2,14]),(.truncated [2,15]),(.truncated [2,16]),(.truncated [1,5]),(.truncated [1,6]),(.truncated [1,7]),(.truncated [1,8]),(.truncated [1,9]),(.truncated [1,10]),(.truncated [1,11]),(.truncated [1,12]),(.truncated [1,13]),(.truncated [1,14]),(.truncated [1,15]),(.truncated [1,16]),(.truncated [1,17]),(.truncated [1,18]),(.truncated [2,9]),(.truncated [3,0]),(.truncated [2,1]),(.truncated [2,2]),(.truncated [2,3]),(.truncated [2,4]),(.truncated [2,5]),(.truncated [2,6]),(.truncated [2,7]),(.truncated [2,8]),(.truncated [0,17]),(.truncated [0,18]),(.truncated [0,9]),(.truncated [1,0]),(.truncated [1,1]),(.truncated [1,2]),(.truncated [1,3]),(.truncated [1,4]),(.truncated [5,5]),(.truncated [5,6]),(.truncated [5,7]),(.truncated [5,8]),(.truncated [5,9]),(.truncated [5,10]),(.truncated [5,11]),(.truncated [5,12]),(.truncated [5,13]),(.truncated [5,14]),(.truncated [5,15]),(.truncated [5,16]),(.truncated [5,17]),(.truncated [5,18]),(.truncated [6,9]),(.truncated [7,0])]

theorem s13_10_tail : runViews 2 (commonPrefix.drop 13) s13_10 = s18_1 := by
  have hs : runViews 2 [0] s13_10 = s14_10 := by decide
  change runViews 2 ([0] ++ (commonPrefix.drop 14)) s13_10 = s18_1
  rw [runViews_append, hs]
  exact s14_10_tail

def s13_11 : List CausalView := [(.truncated [5,1]),(.truncated [5,2]),(.truncated [5,3]),(.truncated [5,4]),(.truncated [5,5]),(.truncated [5,6]),(.truncated [5,7]),(.truncated [5,8]),(.truncated [5,9]),(.truncated [5,10]),(.truncated [5,11]),(.truncated [5,12]),(.truncated [5,13]),(.truncated [5,14]),(.truncated [5,15]),(.truncated [5,16]),(.truncated [5,17]),(.truncated [5,18]),(.truncated [6,1]),(.truncated [6,2]),(.truncated [6,3]),(.truncated [6,4]),(.truncated [6,5]),(.truncated [6,6]),(.truncated [6,7]),(.truncated [6,8]),(.truncated [6,10]),(.truncated [6,11]),(.truncated [6,12]),(.truncated [6,13]),(.truncated [6,14]),(.truncated [6,15]),(.truncated [6,16]),(.truncated [6,17]),(.truncated [6,18]),(.truncated [6,9]),(.truncated [7,0]),(.truncated [7,1]),(.truncated [7,2]),(.truncated [7,3]),(.truncated [7,4]),(.truncated [10,17]),(.truncated [10,18]),(.truncated [11,1]),(.truncated [11,2]),(.truncated [11,3]),(.truncated [11,4]),(.truncated [9,5]),(.truncated [9,6]),(.truncated [9,7]),(.truncated [9,8]),(.truncated [9,10]),(.truncated [9,11]),(.truncated [9,12]),(.truncated [9,13]),(.truncated [9,14]),(.truncated [9,15]),(.truncated [9,16]),(.truncated [9,17]),(.truncated [9,18]),(.truncated [11,0]),(.truncated [10,1]),(.truncated [10,2]),(.truncated [10,3]),(.truncated [10,4]),(.truncated [10,5]),(.truncated [10,6]),(.truncated [10,7]),(.truncated [10,8]),(.truncated [10,9]),(.truncated [10,10]),(.truncated [10,11]),(.truncated [10,12]),(.truncated [10,13]),(.truncated [10,14]),(.truncated [10,15]),(.truncated [10,16]),(.truncated [9,9]),(.truncated [2,10]),(.truncated [2,11]),(.truncated [2,12]),(.truncated [2,13]),(.truncated [2,14]),(.truncated [2,15]),(.truncated [2,16]),(.truncated [0,17]),(.truncated [0,18]),(.truncated [0,9]),(.truncated [1,0]),(.truncated [1,1]),(.truncated [1,2]),(.truncated [1,3]),(.truncated [1,4]),(.truncated [1,5]),(.truncated [1,6]),(.truncated [1,7]),(.truncated [1,8]),(.truncated [1,9]),(.truncated [1,10]),(.truncated [1,11]),(.truncated [1,12]),(.truncated [1,13]),(.truncated [1,14]),(.truncated [1,15]),(.truncated [1,16]),(.truncated [1,17]),(.truncated [1,18]),(.truncated [2,9]),(.truncated [3,0]),(.truncated [2,1]),(.truncated [2,2]),(.truncated [2,3]),(.truncated [2,4]),(.truncated [2,5]),(.truncated [2,6]),(.truncated [2,7]),(.truncated [2,8])]

theorem s13_11_tail : runViews 2 (commonPrefix.drop 13) s13_11 = s18_2 := by
  have hs : runViews 2 [0] s13_11 = s14_11 := by decide
  change runViews 2 ([0] ++ (commonPrefix.drop 14)) s13_11 = s18_2
  rw [runViews_append, hs]
  exact s14_11_tail

def s12_0 : List CausalView := []

theorem s12_0_tail : runViews 2 (commonPrefix.drop 12) s12_0 = s18_0 := by
  have hs : runViews 2 [1] s12_0 = s13_0 := by decide
  change runViews 2 ([1] ++ (commonPrefix.drop 13)) s12_0 = s18_0
  rw [runViews_append, hs]
  exact s13_0_tail

def s12_1 : List CausalView := [(.truncated [15,10]),(.truncated [15,11]),(.truncated [14,12]),(.truncated [14,13]),(.truncated [14,14]),(.truncated [14,15]),(.truncated [14,16]),(.truncated [14,17]),(.truncated [14,18]),(.truncated [15,9]),(.truncated [15,0]),(.truncated [15,1]),(.truncated [15,2]),(.truncated [15,3]),(.truncated [15,4]),(.truncated [15,5]),(.truncated [15,6]),(.truncated [15,7]),(.truncated [7,0]),(.truncated [7,1]),(.truncated [7,2]),(.truncated [7,3]),(.truncated [9,6]),(.truncated [9,7]),(.truncated [10,8]),(.truncated [10,9]),(.truncated [10,10]),(.truncated [10,11]),(.truncated [8,14]),(.truncated [8,15]),(.truncated [8,16]),(.truncated [8,17]),(.truncated [8,18]),(.truncated [9,9]),(.truncated [9,0]),(.truncated [9,1]),(.truncated [9,2]),(.truncated [9,3]),(.truncated [9,4]),(.truncated [9,5]),(.truncated [8,6]),(.truncated [8,7]),(.truncated [8,8]),(.truncated [8,9]),(.truncated [8,10]),(.truncated [8,11]),(.truncated [8,12]),(.truncated [8,13])]

theorem s12_1_tail : runViews 2 (commonPrefix.drop 12) s12_1 = s18_0 := by
  have hs : runViews 2 [1] s12_1 = s13_1 := by decide
  change runViews 2 ([1] ++ (commonPrefix.drop 13)) s12_1 = s18_0
  rw [runViews_append, hs]
  exact s13_1_tail

def s12_2 : List CausalView := [(.truncated [10,10]),(.truncated [10,11]),(.truncated [10,12]),(.truncated [10,13]),(.truncated [10,14]),(.truncated [10,15]),(.truncated [10,16]),(.truncated [10,17]),(.truncated [10,18]),(.truncated [11,9]),(.truncated [11,0]),(.truncated [11,1]),(.truncated [11,2]),(.truncated [11,3]),(.truncated [11,4]),(.truncated [11,5])]

theorem s12_2_tail : runViews 2 (commonPrefix.drop 12) s12_2 = s18_0 := by
  have hs : runViews 2 [1] s12_2 = s13_2 := by decide
  change runViews 2 ([1] ++ (commonPrefix.drop 13)) s12_2 = s18_0
  rw [runViews_append, hs]
  exact s13_2_tail

def s12_3 : List CausalView := [(.truncated [8,14]),(.truncated [8,15]),(.truncated [8,16]),(.truncated [8,17]),(.truncated [8,18]),(.truncated [9,9]),(.truncated [9,0]),(.truncated [9,1]),(.truncated [9,2]),(.truncated [9,3]),(.truncated [9,4]),(.truncated [9,5]),(.truncated [11,4]),(.truncated [11,5]),(.truncated [11,6]),(.truncated [11,7]),(.truncated [10,12]),(.truncated [10,13]),(.truncated [10,14]),(.truncated [10,15]),(.truncated [10,16]),(.truncated [10,17]),(.truncated [10,18]),(.truncated [11,9]),(.truncated [11,0]),(.truncated [11,1]),(.truncated [11,2]),(.truncated [11,3]),(.truncated [7,0]),(.truncated [7,1]),(.truncated [7,2]),(.truncated [7,3]),(.truncated [9,6]),(.truncated [9,7]),(.truncated [10,8]),(.truncated [10,9]),(.truncated [10,10]),(.truncated [10,11]),(.truncated [12,12]),(.truncated [12,13]),(.truncated [12,14]),(.truncated [12,15]),(.truncated [12,16]),(.truncated [12,17]),(.truncated [12,18]),(.truncated [13,9])]

theorem s12_3_tail : runViews 2 (commonPrefix.drop 12) s12_3 = s18_1 := by
  have hs : runViews 2 [1] s12_3 = s13_3 := by decide
  change runViews 2 ([1] ++ (commonPrefix.drop 13)) s12_3 = s18_1
  rw [runViews_append, hs]
  exact s13_3_tail

def s12_4 : List CausalView := [(.truncated [12,10]),(.truncated [12,11]),(.truncated [12,12]),(.truncated [12,13]),(.truncated [12,14]),(.truncated [12,15]),(.truncated [12,16]),(.truncated [12,17]),(.truncated [12,18]),(.truncated [13,0]),(.truncated [13,1]),(.truncated [13,2]),(.truncated [13,3]),(.truncated [13,4]),(.truncated [13,5]),(.truncated [13,6]),(.truncated [13,7]),(.truncated [13,8]),(.truncated [13,9]),(.truncated [13,10]),(.truncated [13,11]),(.truncated [15,8]),(.truncated [15,10]),(.truncated [15,11]),(.truncated [14,12]),(.truncated [14,13]),(.truncated [14,14]),(.truncated [14,15]),(.truncated [14,16]),(.truncated [14,17]),(.truncated [14,18]),(.truncated [15,9]),(.truncated [15,0]),(.truncated [15,1]),(.truncated [15,2]),(.truncated [15,3]),(.truncated [15,4]),(.truncated [15,5]),(.truncated [15,6]),(.truncated [15,7])]

theorem s12_4_tail : runViews 2 (commonPrefix.drop 12) s12_4 = s18_2 := by
  have hs : runViews 2 [1] s12_4 = s13_4 := by decide
  change runViews 2 ([1] ++ (commonPrefix.drop 13)) s12_4 = s18_2
  rw [runViews_append, hs]
  exact s13_4_tail

def s12_5 : List CausalView := [(.truncated [7,0]),(.truncated [7,1]),(.truncated [7,2]),(.truncated [7,3]),(.truncated [8,6]),(.truncated [8,7]),(.truncated [8,8]),(.truncated [8,9]),(.truncated [8,10]),(.truncated [8,11]),(.truncated [8,12]),(.truncated [8,13]),(.truncated [8,14]),(.truncated [8,15]),(.truncated [8,16]),(.truncated [8,17]),(.truncated [8,18]),(.truncated [9,9]),(.truncated [9,0]),(.truncated [9,1]),(.truncated [9,2]),(.truncated [9,3]),(.truncated [9,4]),(.truncated [9,5]),(.truncated [9,6]),(.truncated [9,7]),(.truncated [11,4]),(.truncated [11,5]),(.truncated [11,6]),(.truncated [11,7]),(.truncated [10,8]),(.truncated [10,9]),(.truncated [10,10]),(.truncated [10,11]),(.truncated [10,12]),(.truncated [10,13]),(.truncated [10,14]),(.truncated [10,15]),(.truncated [10,16]),(.truncated [10,17]),(.truncated [10,18]),(.truncated [11,9]),(.truncated [11,0]),(.truncated [11,1]),(.truncated [11,2]),(.truncated [11,3])]

theorem s12_5_tail : runViews 2 (commonPrefix.drop 12) s12_5 = s18_0 := by
  have hs : runViews 2 [1] s12_5 = s13_5 := by decide
  change runViews 2 ([1] ++ (commonPrefix.drop 13)) s12_5 = s18_0
  rw [runViews_append, hs]
  exact s13_5_tail

def s12_6 : List CausalView := [(.truncated [7,0]),(.truncated [7,1]),(.truncated [7,2]),(.truncated [7,3]),(.truncated [9,6]),(.truncated [9,7]),(.truncated [10,8]),(.truncated [10,9]),(.truncated [10,10]),(.truncated [10,11]),(.truncated [12,10]),(.truncated [12,11]),(.truncated [12,12]),(.truncated [12,13]),(.truncated [12,14]),(.truncated [12,15]),(.truncated [12,16]),(.truncated [12,17]),(.truncated [12,18]),(.truncated [13,0]),(.truncated [13,1]),(.truncated [13,2]),(.truncated [13,3]),(.truncated [13,4]),(.truncated [13,5]),(.truncated [13,6]),(.truncated [13,7]),(.truncated [13,8]),(.truncated [13,9]),(.truncated [13,10]),(.truncated [13,11]),(.truncated [15,8]),(.truncated [15,10]),(.truncated [15,11]),(.truncated [14,12]),(.truncated [14,13]),(.truncated [14,14]),(.truncated [14,15]),(.truncated [14,16]),(.truncated [14,17]),(.truncated [14,18]),(.truncated [15,9]),(.truncated [15,0]),(.truncated [15,1]),(.truncated [15,2]),(.truncated [15,3]),(.truncated [15,4]),(.truncated [15,5]),(.truncated [15,6]),(.truncated [15,7])]

theorem s12_6_tail : runViews 2 (commonPrefix.drop 12) s12_6 = s18_2 := by
  have hs : runViews 2 [1] s12_6 = s13_6 := by decide
  change runViews 2 ([1] ++ (commonPrefix.drop 13)) s12_6 = s18_2
  rw [runViews_append, hs]
  exact s13_6_tail

def s12_7 : List CausalView := [(.truncated [15,8]),(.truncated [15,10]),(.truncated [15,11]),(.truncated [14,12]),(.truncated [14,13]),(.truncated [14,14]),(.truncated [14,15]),(.truncated [14,16]),(.truncated [14,17]),(.truncated [14,18]),(.truncated [15,9]),(.truncated [15,0]),(.truncated [15,1]),(.truncated [15,2]),(.truncated [15,3]),(.truncated [15,4]),(.truncated [15,5]),(.truncated [15,6]),(.truncated [15,7])]

theorem s12_7_tail : runViews 2 (commonPrefix.drop 12) s12_7 = s18_0 := by
  have hs : runViews 2 [1] s12_7 = s13_7 := by decide
  change runViews 2 ([1] ++ (commonPrefix.drop 13)) s12_7 = s18_0
  rw [runViews_append, hs]
  exact s13_7_tail

def s12_8 : List CausalView := [(.truncated [12,18]),(.truncated [13,0]),(.truncated [13,1]),(.truncated [13,2]),(.truncated [13,3]),(.truncated [13,4]),(.truncated [13,5]),(.truncated [13,6]),(.truncated [13,7]),(.truncated [13,8]),(.truncated [13,9]),(.truncated [13,10]),(.truncated [13,11]),(.truncated [14,12]),(.truncated [14,13]),(.truncated [14,14]),(.truncated [14,15])]

theorem s12_8_tail : runViews 2 (commonPrefix.drop 12) s12_8 = s18_2 := by
  have hs : runViews 2 [1] s12_8 = s13_8 := by decide
  change runViews 2 ([1] ++ (commonPrefix.drop 13)) s12_8 = s18_2
  rw [runViews_append, hs]
  exact s13_8_tail

def s12_9 : List CausalView := [(.truncated [8,14]),(.truncated [8,15]),(.truncated [8,16]),(.truncated [8,17]),(.truncated [8,18]),(.truncated [9,9]),(.truncated [9,0]),(.truncated [9,1]),(.truncated [9,2]),(.truncated [9,3]),(.truncated [9,4]),(.truncated [9,5]),(.truncated [11,4]),(.truncated [11,5]),(.truncated [11,6]),(.truncated [11,7]),(.truncated [10,12]),(.truncated [10,13]),(.truncated [10,14]),(.truncated [10,15]),(.truncated [10,16]),(.truncated [10,17]),(.truncated [10,18]),(.truncated [11,9]),(.truncated [11,0]),(.truncated [11,1]),(.truncated [11,2]),(.truncated [11,3]),(.truncated [7,0]),(.truncated [7,1]),(.truncated [7,2]),(.truncated [7,3]),(.truncated [9,6]),(.truncated [9,7]),(.truncated [10,8]),(.truncated [10,9]),(.truncated [10,10]),(.truncated [10,11]),(.truncated [12,10]),(.truncated [12,11]),(.truncated [12,12]),(.truncated [12,13]),(.truncated [12,14]),(.truncated [12,15]),(.truncated [12,16]),(.truncated [12,17]),(.truncated [12,18]),(.truncated [13,0]),(.truncated [13,1]),(.truncated [13,2]),(.truncated [13,3]),(.truncated [13,4]),(.truncated [13,5]),(.truncated [13,6]),(.truncated [13,7]),(.truncated [13,8]),(.truncated [13,9]),(.truncated [13,10]),(.truncated [13,11]),(.truncated [15,8]),(.truncated [15,10]),(.truncated [15,11]),(.truncated [14,12]),(.truncated [14,13]),(.truncated [14,14]),(.truncated [14,15]),(.truncated [14,16]),(.truncated [14,17]),(.truncated [14,18]),(.truncated [15,9]),(.truncated [15,0]),(.truncated [15,1]),(.truncated [15,2]),(.truncated [15,3]),(.truncated [15,4]),(.truncated [15,5]),(.truncated [15,6]),(.truncated [15,7])]

theorem s12_9_tail : runViews 2 (commonPrefix.drop 12) s12_9 = s18_2 := by
  have hs : runViews 2 [1] s12_9 = s13_9 := by decide
  change runViews 2 ([1] ++ (commonPrefix.drop 13)) s12_9 = s18_2
  rw [runViews_append, hs]
  exact s13_9_tail

def s12_10 : List CausalView := [(.truncated [8,6]),(.truncated [8,7]),(.truncated [8,8]),(.truncated [8,9]),(.truncated [8,10]),(.truncated [8,11]),(.truncated [8,12]),(.truncated [8,13]),(.truncated [8,14]),(.truncated [8,15]),(.truncated [8,16]),(.truncated [8,17]),(.truncated [8,18]),(.truncated [9,9]),(.truncated [9,0]),(.truncated [9,1]),(.truncated [9,2]),(.truncated [9,3]),(.truncated [9,4]),(.truncated [9,5]),(.truncated [11,4]),(.truncated [11,5]),(.truncated [11,6]),(.truncated [11,7]),(.truncated [10,12]),(.truncated [10,13]),(.truncated [10,14]),(.truncated [10,15]),(.truncated [10,16]),(.truncated [10,17]),(.truncated [10,18]),(.truncated [11,9]),(.truncated [11,0]),(.truncated [11,1]),(.truncated [11,2]),(.truncated [11,3]),(.truncated [7,0]),(.truncated [7,1]),(.truncated [7,2]),(.truncated [7,3]),(.truncated [9,6]),(.truncated [9,7]),(.truncated [10,8]),(.truncated [10,9]),(.truncated [10,10]),(.truncated [10,11]),(.truncated [12,10]),(.truncated [12,11]),(.truncated [12,12]),(.truncated [12,13]),(.truncated [12,14]),(.truncated [12,15]),(.truncated [12,16]),(.truncated [12,17]),(.truncated [12,18]),(.truncated [13,0]),(.truncated [13,1]),(.truncated [13,2]),(.truncated [13,3]),(.truncated [13,4]),(.truncated [13,5]),(.truncated [13,6]),(.truncated [13,7]),(.truncated [13,8]),(.truncated [13,9]),(.truncated [13,10]),(.truncated [13,11]),(.truncated [15,8]),(.truncated [15,10]),(.truncated [15,11]),(.truncated [14,12]),(.truncated [14,13]),(.truncated [14,14]),(.truncated [14,15]),(.truncated [14,16]),(.truncated [14,17]),(.truncated [14,18]),(.truncated [15,9]),(.truncated [15,0]),(.truncated [15,1]),(.truncated [15,2]),(.truncated [15,3]),(.truncated [15,4]),(.truncated [15,5]),(.truncated [15,6]),(.truncated [15,7])]

theorem s12_10_tail : runViews 2 (commonPrefix.drop 12) s12_10 = s18_2 := by
  have hs : runViews 2 [1] s12_10 = s13_9 := by decide
  change runViews 2 ([1] ++ (commonPrefix.drop 13)) s12_10 = s18_2
  rw [runViews_append, hs]
  exact s13_9_tail

def s12_11 : List CausalView := [(.truncated [15,10]),(.truncated [15,11]),(.truncated [14,12]),(.truncated [14,13]),(.truncated [14,14]),(.truncated [14,15]),(.truncated [14,16]),(.truncated [14,17]),(.truncated [14,18]),(.truncated [15,9]),(.truncated [15,0]),(.truncated [15,1]),(.truncated [15,2]),(.truncated [15,3]),(.truncated [15,4]),(.truncated [15,5]),(.truncated [15,6]),(.truncated [15,7]),(.truncated [8,6]),(.truncated [8,7]),(.truncated [8,8]),(.truncated [8,9]),(.truncated [8,10]),(.truncated [8,11]),(.truncated [8,12]),(.truncated [8,13]),(.truncated [8,14]),(.truncated [8,15]),(.truncated [8,16]),(.truncated [8,17]),(.truncated [8,18]),(.truncated [9,9]),(.truncated [9,0]),(.truncated [9,1]),(.truncated [9,2]),(.truncated [9,3]),(.truncated [9,4]),(.truncated [9,5]),(.truncated [11,4]),(.truncated [11,5]),(.truncated [11,6]),(.truncated [11,7]),(.truncated [10,12]),(.truncated [10,13]),(.truncated [10,14]),(.truncated [10,15]),(.truncated [10,16]),(.truncated [10,17]),(.truncated [10,18]),(.truncated [11,9]),(.truncated [11,0]),(.truncated [11,1]),(.truncated [11,2]),(.truncated [11,3]),(.truncated [7,0]),(.truncated [7,1]),(.truncated [7,2]),(.truncated [7,3]),(.truncated [9,6]),(.truncated [9,7]),(.truncated [10,8]),(.truncated [10,9]),(.truncated [10,10]),(.truncated [10,11]),(.truncated [12,12]),(.truncated [12,13]),(.truncated [12,14]),(.truncated [12,15]),(.truncated [12,16]),(.truncated [12,17]),(.truncated [12,18]),(.truncated [13,9])]

theorem s12_11_tail : runViews 2 (commonPrefix.drop 12) s12_11 = s18_1 := by
  have hs : runViews 2 [1] s12_11 = s13_10 := by decide
  change runViews 2 ([1] ++ (commonPrefix.drop 13)) s12_11 = s18_1
  rw [runViews_append, hs]
  exact s13_10_tail

def s12_12 : List CausalView := [(.truncated [12,10]),(.truncated [12,11]),(.truncated [12,12]),(.truncated [12,13]),(.truncated [12,14]),(.truncated [12,15]),(.truncated [12,16]),(.truncated [12,17]),(.truncated [12,18]),(.truncated [13,0]),(.truncated [13,1]),(.truncated [13,2]),(.truncated [13,3]),(.truncated [13,4]),(.truncated [13,5]),(.truncated [13,6]),(.truncated [13,7]),(.truncated [13,8]),(.truncated [13,9]),(.truncated [13,10]),(.truncated [13,11]),(.truncated [15,8]),(.truncated [15,10]),(.truncated [15,11]),(.truncated [14,12]),(.truncated [14,13]),(.truncated [14,14]),(.truncated [14,15]),(.truncated [14,16]),(.truncated [14,17]),(.truncated [14,18]),(.truncated [15,9]),(.truncated [15,0]),(.truncated [15,1]),(.truncated [15,2]),(.truncated [15,3]),(.truncated [15,4]),(.truncated [15,5]),(.truncated [15,6]),(.truncated [15,7]),(.truncated [7,0]),(.truncated [7,1]),(.truncated [7,2]),(.truncated [7,3]),(.truncated [8,6]),(.truncated [8,7]),(.truncated [8,8]),(.truncated [8,9]),(.truncated [8,10]),(.truncated [8,11]),(.truncated [8,12]),(.truncated [8,13]),(.truncated [8,14]),(.truncated [8,15]),(.truncated [8,16]),(.truncated [8,17]),(.truncated [8,18]),(.truncated [9,9]),(.truncated [9,0]),(.truncated [9,1]),(.truncated [9,2]),(.truncated [9,3]),(.truncated [9,4]),(.truncated [9,5]),(.truncated [9,6]),(.truncated [9,7]),(.truncated [11,4]),(.truncated [11,5]),(.truncated [11,6]),(.truncated [11,7]),(.truncated [10,8]),(.truncated [10,9]),(.truncated [10,10]),(.truncated [10,11]),(.truncated [10,12]),(.truncated [10,13]),(.truncated [10,14]),(.truncated [10,15]),(.truncated [10,16]),(.truncated [10,17]),(.truncated [10,18]),(.truncated [11,9]),(.truncated [11,0]),(.truncated [11,1]),(.truncated [11,2]),(.truncated [11,3])]

theorem s12_12_tail : runViews 2 (commonPrefix.drop 12) s12_12 = s18_2 := by
  have hs : runViews 2 [1] s12_12 = s13_11 := by decide
  change runViews 2 ([1] ++ (commonPrefix.drop 13)) s12_12 = s18_2
  rw [runViews_append, hs]
  exact s13_11_tail

def s11_0 : List CausalView := []

theorem s11_0_tail : runViews 2 (commonPrefix.drop 11) s11_0 = s18_0 := by
  have hs : runViews 2 [0] s11_0 = s12_0 := by decide
  change runViews 2 ([0] ++ (commonPrefix.drop 12)) s11_0 = s18_0
  rw [runViews_append, hs]
  exact s12_0_tail

def s11_1 : List CausalView := [(.truncated [7,15]),(.truncated [7,6]),(.truncated [7,7]),(.truncated [7,8]),(.truncated [7,9]),(.truncated [7,10]),(.truncated [7,11]),(.truncated [7,12]),(.truncated [7,13]),(.truncated [3,10]),(.truncated [3,11]),(.truncated [4,13]),(.truncated [5,4]),(.truncated [5,5]),(.truncated [4,7]),(.truncated [4,8]),(.truncated [4,9]),(.truncated [4,10]),(.truncated [4,11]),(.truncated [4,12]),(.truncated [4,3]),(.truncated [4,4]),(.truncated [4,5]),(.truncated [4,6])]

theorem s11_1_tail : runViews 2 (commonPrefix.drop 11) s11_1 = s18_0 := by
  have hs : runViews 2 [0] s11_1 = s12_1 := by decide
  change runViews 2 ([0] ++ (commonPrefix.drop 12)) s11_1 = s18_0
  rw [runViews_append, hs]
  exact s12_1_tail

def s11_2 : List CausalView := [(.truncated [5,5]),(.truncated [5,6]),(.truncated [5,7]),(.truncated [5,8]),(.truncated [5,9]),(.truncated [5,10]),(.truncated [5,11]),(.truncated [5,12])]

theorem s11_2_tail : runViews 2 (commonPrefix.drop 11) s11_2 = s18_0 := by
  have hs : runViews 2 [0] s11_2 = s12_2 := by decide
  change runViews 2 ([0] ++ (commonPrefix.drop 12)) s11_2 = s18_0
  rw [runViews_append, hs]
  exact s12_2_tail

def s11_3 : List CausalView := [(.truncated [4,7]),(.truncated [4,8]),(.truncated [4,9]),(.truncated [4,10]),(.truncated [4,11]),(.truncated [4,12]),(.truncated [5,12]),(.truncated [5,13]),(.truncated [5,6]),(.truncated [5,7]),(.truncated [5,8]),(.truncated [5,9]),(.truncated [5,10]),(.truncated [5,11]),(.truncated [3,10]),(.truncated [3,11]),(.truncated [4,13]),(.truncated [5,4]),(.truncated [5,5]),(.truncated [6,6]),(.truncated [6,7]),(.truncated [6,8]),(.truncated [6,9])]

theorem s11_3_tail : runViews 2 (commonPrefix.drop 11) s11_3 = s18_1 := by
  have hs : runViews 2 [0] s11_3 = s12_3 := by decide
  change runViews 2 ([0] ++ (commonPrefix.drop 12)) s11_3 = s18_1
  rw [runViews_append, hs]
  exact s12_3_tail

def s11_4 : List CausalView := [(.truncated [6,5]),(.truncated [6,6]),(.truncated [6,7]),(.truncated [6,8]),(.truncated [6,9]),(.truncated [6,10]),(.truncated [6,11]),(.truncated [6,12]),(.truncated [6,13]),(.truncated [6,14]),(.truncated [6,15]),(.truncated [7,14]),(.truncated [7,15]),(.truncated [7,6]),(.truncated [7,7]),(.truncated [7,8]),(.truncated [7,9]),(.truncated [7,10]),(.truncated [7,11]),(.truncated [7,12]),(.truncated [7,13])]

theorem s11_4_tail : runViews 2 (commonPrefix.drop 11) s11_4 = s18_2 := by
  have hs : runViews 2 [0] s11_4 = s12_4 := by decide
  change runViews 2 ([0] ++ (commonPrefix.drop 12)) s11_4 = s18_2
  rw [runViews_append, hs]
  exact s12_4_tail

def s11_5 : List CausalView := [(.truncated [3,10]),(.truncated [3,11]),(.truncated [4,3]),(.truncated [4,4]),(.truncated [4,5]),(.truncated [4,6]),(.truncated [4,7]),(.truncated [4,8]),(.truncated [4,9]),(.truncated [4,10]),(.truncated [4,11]),(.truncated [4,12]),(.truncated [4,13]),(.truncated [5,12]),(.truncated [5,13]),(.truncated [5,4]),(.truncated [5,5]),(.truncated [5,6]),(.truncated [5,7]),(.truncated [5,8]),(.truncated [5,9]),(.truncated [5,10]),(.truncated [5,11])]

theorem s11_5_tail : runViews 2 (commonPrefix.drop 11) s11_5 = s18_0 := by
  have hs : runViews 2 [0] s11_5 = s12_5 := by decide
  change runViews 2 ([0] ++ (commonPrefix.drop 12)) s11_5 = s18_0
  rw [runViews_append, hs]
  exact s12_5_tail

def s11_6 : List CausalView := [(.truncated [3,10]),(.truncated [3,11]),(.truncated [4,13]),(.truncated [5,4]),(.truncated [5,5]),(.truncated [6,5]),(.truncated [6,6]),(.truncated [6,7]),(.truncated [6,8]),(.truncated [6,9]),(.truncated [6,10]),(.truncated [6,11]),(.truncated [6,12]),(.truncated [6,13]),(.truncated [6,14]),(.truncated [6,15]),(.truncated [7,14]),(.truncated [7,15]),(.truncated [7,6]),(.truncated [7,7]),(.truncated [7,8]),(.truncated [7,9]),(.truncated [7,10]),(.truncated [7,11]),(.truncated [7,12]),(.truncated [7,13])]

theorem s11_6_tail : runViews 2 (commonPrefix.drop 11) s11_6 = s18_2 := by
  have hs : runViews 2 [0] s11_6 = s12_6 := by decide
  change runViews 2 ([0] ++ (commonPrefix.drop 12)) s11_6 = s18_2
  rw [runViews_append, hs]
  exact s12_6_tail

def s11_7 : List CausalView := [(.truncated [7,14]),(.truncated [7,15]),(.truncated [7,6]),(.truncated [7,7]),(.truncated [7,8]),(.truncated [7,9]),(.truncated [7,10]),(.truncated [7,11]),(.truncated [7,12]),(.truncated [7,13])]

theorem s11_7_tail : runViews 2 (commonPrefix.drop 11) s11_7 = s18_0 := by
  have hs : runViews 2 [0] s11_7 = s12_7 := by decide
  change runViews 2 ([0] ++ (commonPrefix.drop 12)) s11_7 = s18_0
  rw [runViews_append, hs]
  exact s12_7_tail

def s11_8 : List CausalView := [(.truncated [6,9]),(.truncated [6,10]),(.truncated [6,11]),(.truncated [6,12]),(.truncated [6,13]),(.truncated [6,14]),(.truncated [6,15]),(.truncated [7,6]),(.truncated [7,7])]

theorem s11_8_tail : runViews 2 (commonPrefix.drop 11) s11_8 = s18_2 := by
  have hs : runViews 2 [0] s11_8 = s12_8 := by decide
  change runViews 2 ([0] ++ (commonPrefix.drop 12)) s11_8 = s18_2
  rw [runViews_append, hs]
  exact s12_8_tail

def s11_9 : List CausalView := [(.truncated [4,7]),(.truncated [4,8]),(.truncated [4,9]),(.truncated [4,10]),(.truncated [4,11]),(.truncated [4,12]),(.truncated [5,12]),(.truncated [5,13]),(.truncated [5,6]),(.truncated [5,7]),(.truncated [5,8]),(.truncated [5,9]),(.truncated [5,10]),(.truncated [5,11]),(.truncated [3,10]),(.truncated [3,11]),(.truncated [4,13]),(.truncated [5,4]),(.truncated [5,5]),(.truncated [6,5]),(.truncated [6,6]),(.truncated [6,7]),(.truncated [6,8]),(.truncated [6,9]),(.truncated [6,10]),(.truncated [6,11]),(.truncated [6,12]),(.truncated [6,13]),(.truncated [6,14]),(.truncated [6,15]),(.truncated [7,14]),(.truncated [7,15]),(.truncated [7,6]),(.truncated [7,7]),(.truncated [7,8]),(.truncated [7,9]),(.truncated [7,10]),(.truncated [7,11]),(.truncated [7,12]),(.truncated [7,13])]

theorem s11_9_tail : runViews 2 (commonPrefix.drop 11) s11_9 = s18_2 := by
  have hs : runViews 2 [0] s11_9 = s12_9 := by decide
  change runViews 2 ([0] ++ (commonPrefix.drop 12)) s11_9 = s18_2
  rw [runViews_append, hs]
  exact s12_9_tail

def s11_10 : List CausalView := [(.truncated [4,3]),(.truncated [4,4]),(.truncated [4,5]),(.truncated [4,6]),(.truncated [4,7]),(.truncated [4,8]),(.truncated [4,9]),(.truncated [4,10]),(.truncated [4,11]),(.truncated [4,12]),(.truncated [5,12]),(.truncated [5,13]),(.truncated [5,6]),(.truncated [5,7]),(.truncated [5,8]),(.truncated [5,9]),(.truncated [5,10]),(.truncated [5,11]),(.truncated [3,10]),(.truncated [3,11]),(.truncated [4,13]),(.truncated [5,4]),(.truncated [5,5]),(.truncated [6,5]),(.truncated [6,6]),(.truncated [6,7]),(.truncated [6,8]),(.truncated [6,9]),(.truncated [6,10]),(.truncated [6,11]),(.truncated [6,12]),(.truncated [6,13]),(.truncated [6,14]),(.truncated [6,15]),(.truncated [7,14]),(.truncated [7,15]),(.truncated [7,6]),(.truncated [7,7]),(.truncated [7,8]),(.truncated [7,9]),(.truncated [7,10]),(.truncated [7,11]),(.truncated [7,12]),(.truncated [7,13])]

theorem s11_10_tail : runViews 2 (commonPrefix.drop 11) s11_10 = s18_2 := by
  have hs : runViews 2 [0] s11_10 = s12_10 := by decide
  change runViews 2 ([0] ++ (commonPrefix.drop 12)) s11_10 = s18_2
  rw [runViews_append, hs]
  exact s12_10_tail

def s11_11 : List CausalView := [(.truncated [7,15]),(.truncated [7,6]),(.truncated [7,7]),(.truncated [7,8]),(.truncated [7,9]),(.truncated [7,10]),(.truncated [7,11]),(.truncated [7,12]),(.truncated [7,13]),(.truncated [4,3]),(.truncated [4,4]),(.truncated [4,5]),(.truncated [4,6]),(.truncated [4,7]),(.truncated [4,8]),(.truncated [4,9]),(.truncated [4,10]),(.truncated [4,11]),(.truncated [4,12]),(.truncated [5,12]),(.truncated [5,13]),(.truncated [5,6]),(.truncated [5,7]),(.truncated [5,8]),(.truncated [5,9]),(.truncated [5,10]),(.truncated [5,11]),(.truncated [3,10]),(.truncated [3,11]),(.truncated [4,13]),(.truncated [5,4]),(.truncated [5,5]),(.truncated [6,6]),(.truncated [6,7]),(.truncated [6,8]),(.truncated [6,9])]

theorem s11_11_tail : runViews 2 (commonPrefix.drop 11) s11_11 = s18_1 := by
  have hs : runViews 2 [0] s11_11 = s12_11 := by decide
  change runViews 2 ([0] ++ (commonPrefix.drop 12)) s11_11 = s18_1
  rw [runViews_append, hs]
  exact s12_11_tail

def s11_12 : List CausalView := [(.truncated [6,5]),(.truncated [6,6]),(.truncated [6,7]),(.truncated [6,8]),(.truncated [6,9]),(.truncated [6,10]),(.truncated [6,11]),(.truncated [6,12]),(.truncated [6,13]),(.truncated [6,14]),(.truncated [6,15]),(.truncated [7,14]),(.truncated [7,15]),(.truncated [7,6]),(.truncated [7,7]),(.truncated [7,8]),(.truncated [7,9]),(.truncated [7,10]),(.truncated [7,11]),(.truncated [7,12]),(.truncated [7,13]),(.truncated [3,10]),(.truncated [3,11]),(.truncated [4,3]),(.truncated [4,4]),(.truncated [4,5]),(.truncated [4,6]),(.truncated [4,7]),(.truncated [4,8]),(.truncated [4,9]),(.truncated [4,10]),(.truncated [4,11]),(.truncated [4,12]),(.truncated [4,13]),(.truncated [5,12]),(.truncated [5,13]),(.truncated [5,4]),(.truncated [5,5]),(.truncated [5,6]),(.truncated [5,7]),(.truncated [5,8]),(.truncated [5,9]),(.truncated [5,10]),(.truncated [5,11])]

theorem s11_12_tail : runViews 2 (commonPrefix.drop 11) s11_12 = s18_2 := by
  have hs : runViews 2 [0] s11_12 = s12_12 := by decide
  change runViews 2 ([0] ++ (commonPrefix.drop 12)) s11_12 = s18_2
  rw [runViews_append, hs]
  exact s12_12_tail

def s10_0 : List CausalView := []

theorem s10_0_tail : runViews 2 (commonPrefix.drop 10) s10_0 = s18_0 := by
  have hs : runViews 2 [15] s10_0 = s11_0 := by decide
  change runViews 2 ([15] ++ (commonPrefix.drop 11)) s10_0 = s18_0
  rw [runViews_append, hs]
  exact s11_0_tail

def s10_1 : List CausalView := [(.truncated [16,8]),(.truncated [16,9]),(.truncated [16,10]),(.truncated [16,11]),(.truncated [16,12]),(.truncated [16,13]),(.truncated [16,14]),(.truncated [16,15]),(.truncated [12,16]),(.truncated [12,17]),(.truncated [13,18]),(.truncated [14,9]),(.truncated [13,0]),(.truncated [13,1]),(.truncated [13,2]),(.truncated [13,3]),(.truncated [13,4]),(.truncated [13,5]),(.truncated [13,6]),(.truncated [13,7]),(.truncated [13,8]),(.truncated [13,9]),(.truncated [13,10]),(.truncated [13,11])]

theorem s10_1_tail : runViews 2 (commonPrefix.drop 10) s10_1 = s18_0 := by
  have hs : runViews 2 [15] s10_1 = s11_1 := by decide
  change runViews 2 ([15] ++ (commonPrefix.drop 11)) s10_1 = s18_0
  rw [runViews_append, hs]
  exact s11_1_tail

def s10_2 : List CausalView := [(.truncated [14,0]),(.truncated [14,1]),(.truncated [14,2]),(.truncated [14,3]),(.truncated [14,4]),(.truncated [14,5]),(.truncated [14,6]),(.truncated [14,7])]

theorem s10_2_tail : runViews 2 (commonPrefix.drop 10) s10_2 = s18_0 := by
  have hs : runViews 2 [15] s10_2 = s11_2 := by decide
  change runViews 2 ([15] ++ (commonPrefix.drop 11)) s10_2 = s18_0
  rw [runViews_append, hs]
  exact s11_2_tail

def s10_3 : List CausalView := [(.truncated [13,12]),(.truncated [13,13]),(.truncated [13,14]),(.truncated [13,15]),(.truncated [13,16]),(.truncated [13,17]),(.truncated [14,0]),(.truncated [14,1]),(.truncated [14,2]),(.truncated [14,3]),(.truncated [14,4]),(.truncated [14,5]),(.truncated [14,6]),(.truncated [14,7]),(.truncated [14,8]),(.truncated [14,10]),(.truncated [14,11]),(.truncated [14,12]),(.truncated [14,13]),(.truncated [14,14]),(.truncated [14,15]),(.truncated [12,16]),(.truncated [12,17]),(.truncated [13,18]),(.truncated [14,9]),(.truncated [15,0]),(.truncated [15,1]),(.truncated [15,2]),(.truncated [15,3])]

theorem s10_3_tail : runViews 2 (commonPrefix.drop 10) s10_3 = s18_1 := by
  have hs : runViews 2 [15] s10_3 = s11_3 := by decide
  change runViews 2 ([15] ++ (commonPrefix.drop 11)) s10_3 = s18_1
  rw [runViews_append, hs]
  exact s11_3_tail

def s10_4 : List CausalView := [(.truncated [15,4]),(.truncated [15,5]),(.truncated [15,6]),(.truncated [15,7]),(.truncated [15,8]),(.truncated [15,9]),(.truncated [15,10]),(.truncated [15,11]),(.truncated [15,12]),(.truncated [15,13]),(.truncated [15,14]),(.truncated [15,15]),(.truncated [15,16]),(.truncated [15,17]),(.truncated [15,18]),(.truncated [16,0]),(.truncated [16,1]),(.truncated [16,2]),(.truncated [16,3]),(.truncated [16,4]),(.truncated [16,5]),(.truncated [16,6]),(.truncated [16,7]),(.truncated [16,8]),(.truncated [16,9]),(.truncated [16,10]),(.truncated [16,11]),(.truncated [16,12]),(.truncated [16,13]),(.truncated [16,14]),(.truncated [16,15])]

theorem s10_4_tail : runViews 2 (commonPrefix.drop 10) s10_4 = s18_2 := by
  have hs : runViews 2 [15] s10_4 = s11_4 := by decide
  change runViews 2 ([15] ++ (commonPrefix.drop 11)) s10_4 = s18_2
  rw [runViews_append, hs]
  exact s11_4_tail

def s10_5 : List CausalView := [(.truncated [12,16]),(.truncated [12,17]),(.truncated [13,0]),(.truncated [13,1]),(.truncated [13,2]),(.truncated [13,3]),(.truncated [13,4]),(.truncated [13,5]),(.truncated [13,6]),(.truncated [13,7]),(.truncated [13,8]),(.truncated [13,9]),(.truncated [13,10]),(.truncated [13,11]),(.truncated [13,12]),(.truncated [13,13]),(.truncated [13,14]),(.truncated [13,15]),(.truncated [13,16]),(.truncated [13,17]),(.truncated [13,18]),(.truncated [14,0]),(.truncated [14,1]),(.truncated [14,2]),(.truncated [14,3]),(.truncated [14,4]),(.truncated [14,5]),(.truncated [14,6]),(.truncated [14,7]),(.truncated [14,8]),(.truncated [14,9]),(.truncated [14,10]),(.truncated [14,11]),(.truncated [14,12]),(.truncated [14,13]),(.truncated [14,14]),(.truncated [14,15])]

theorem s10_5_tail : runViews 2 (commonPrefix.drop 10) s10_5 = s18_0 := by
  have hs : runViews 2 [15] s10_5 = s11_5 := by decide
  change runViews 2 ([15] ++ (commonPrefix.drop 11)) s10_5 = s18_0
  rw [runViews_append, hs]
  exact s11_5_tail

def s10_6 : List CausalView := [(.truncated [12,16]),(.truncated [12,17]),(.truncated [13,18]),(.truncated [14,9]),(.truncated [15,0]),(.truncated [15,1]),(.truncated [15,2]),(.truncated [15,3]),(.truncated [15,4]),(.truncated [15,5]),(.truncated [15,6]),(.truncated [15,7]),(.truncated [15,8]),(.truncated [15,9]),(.truncated [15,10]),(.truncated [15,11]),(.truncated [15,12]),(.truncated [15,13]),(.truncated [15,14]),(.truncated [15,15]),(.truncated [15,16]),(.truncated [15,17]),(.truncated [15,18]),(.truncated [16,0]),(.truncated [16,1]),(.truncated [16,2]),(.truncated [16,3]),(.truncated [16,4]),(.truncated [16,5]),(.truncated [16,6]),(.truncated [16,7]),(.truncated [16,8]),(.truncated [16,9]),(.truncated [16,10]),(.truncated [16,11]),(.truncated [16,12]),(.truncated [16,13]),(.truncated [16,14]),(.truncated [16,15])]

theorem s10_6_tail : runViews 2 (commonPrefix.drop 10) s10_6 = s18_2 := by
  have hs : runViews 2 [15] s10_6 = s11_6 := by decide
  change runViews 2 ([15] ++ (commonPrefix.drop 11)) s10_6 = s18_2
  rw [runViews_append, hs]
  exact s11_6_tail

def s10_7 : List CausalView := [(.truncated [16,0]),(.truncated [16,1]),(.truncated [16,2]),(.truncated [16,3]),(.truncated [16,4]),(.truncated [16,5]),(.truncated [16,6]),(.truncated [16,7]),(.truncated [16,8]),(.truncated [16,9]),(.truncated [16,10]),(.truncated [16,11]),(.truncated [16,12]),(.truncated [16,13]),(.truncated [16,14]),(.truncated [16,15])]

theorem s10_7_tail : runViews 2 (commonPrefix.drop 10) s10_7 = s18_0 := by
  have hs : runViews 2 [15] s10_7 = s11_7 := by decide
  change runViews 2 ([15] ++ (commonPrefix.drop 11)) s10_7 = s18_0
  rw [runViews_append, hs]
  exact s11_7_tail

def s10_8 : List CausalView := [(.truncated [15,12]),(.truncated [15,13]),(.truncated [15,14]),(.truncated [15,15]),(.truncated [15,16]),(.truncated [15,17]),(.truncated [15,18]),(.truncated [16,9])]

theorem s10_8_tail : runViews 2 (commonPrefix.drop 10) s10_8 = s18_2 := by
  have hs : runViews 2 [15] s10_8 = s11_8 := by decide
  change runViews 2 ([15] ++ (commonPrefix.drop 11)) s10_8 = s18_2
  rw [runViews_append, hs]
  exact s11_8_tail

def s10_9 : List CausalView := [(.truncated [13,12]),(.truncated [13,13]),(.truncated [13,14]),(.truncated [13,15]),(.truncated [13,16]),(.truncated [13,17]),(.truncated [14,0]),(.truncated [14,1]),(.truncated [14,2]),(.truncated [14,3]),(.truncated [14,4]),(.truncated [14,5]),(.truncated [14,6]),(.truncated [14,7]),(.truncated [14,8]),(.truncated [14,10]),(.truncated [14,11]),(.truncated [14,12]),(.truncated [14,13]),(.truncated [14,14]),(.truncated [14,15]),(.truncated [12,16]),(.truncated [12,17]),(.truncated [13,18]),(.truncated [14,9]),(.truncated [15,0]),(.truncated [15,1]),(.truncated [15,2]),(.truncated [15,3]),(.truncated [15,4]),(.truncated [15,5]),(.truncated [15,6]),(.truncated [15,7]),(.truncated [15,8]),(.truncated [15,9]),(.truncated [15,10]),(.truncated [15,11]),(.truncated [15,12]),(.truncated [15,13]),(.truncated [15,14]),(.truncated [15,15]),(.truncated [15,16]),(.truncated [15,17]),(.truncated [15,18]),(.truncated [16,0]),(.truncated [16,1]),(.truncated [16,2]),(.truncated [16,3]),(.truncated [16,4]),(.truncated [16,5]),(.truncated [16,6]),(.truncated [16,7]),(.truncated [16,8]),(.truncated [16,9]),(.truncated [16,10]),(.truncated [16,11]),(.truncated [16,12]),(.truncated [16,13]),(.truncated [16,14]),(.truncated [16,15])]

theorem s10_9_tail : runViews 2 (commonPrefix.drop 10) s10_9 = s18_2 := by
  have hs : runViews 2 [15] s10_9 = s11_9 := by decide
  change runViews 2 ([15] ++ (commonPrefix.drop 11)) s10_9 = s18_2
  rw [runViews_append, hs]
  exact s11_9_tail

def s10_10 : List CausalView := [(.truncated [13,0]),(.truncated [13,1]),(.truncated [13,2]),(.truncated [13,3]),(.truncated [13,4]),(.truncated [13,5]),(.truncated [13,6]),(.truncated [13,7]),(.truncated [13,8]),(.truncated [13,9]),(.truncated [13,10]),(.truncated [13,11]),(.truncated [13,12]),(.truncated [13,13]),(.truncated [13,14]),(.truncated [13,15]),(.truncated [13,16]),(.truncated [13,17]),(.truncated [14,0]),(.truncated [14,1]),(.truncated [14,2]),(.truncated [14,3]),(.truncated [14,4]),(.truncated [14,5]),(.truncated [14,6]),(.truncated [14,7]),(.truncated [14,8]),(.truncated [14,10]),(.truncated [14,11]),(.truncated [14,12]),(.truncated [14,13]),(.truncated [14,14]),(.truncated [14,15]),(.truncated [12,16]),(.truncated [12,17]),(.truncated [13,18]),(.truncated [14,9]),(.truncated [15,0]),(.truncated [15,1]),(.truncated [15,2]),(.truncated [15,3]),(.truncated [15,4]),(.truncated [15,5]),(.truncated [15,6]),(.truncated [15,7]),(.truncated [15,8]),(.truncated [15,9]),(.truncated [15,10]),(.truncated [15,11]),(.truncated [15,12]),(.truncated [15,13]),(.truncated [15,14]),(.truncated [15,15]),(.truncated [15,16]),(.truncated [15,17]),(.truncated [15,18]),(.truncated [16,0]),(.truncated [16,1]),(.truncated [16,2]),(.truncated [16,3]),(.truncated [16,4]),(.truncated [16,5]),(.truncated [16,6]),(.truncated [16,7]),(.truncated [16,8]),(.truncated [16,9]),(.truncated [16,10]),(.truncated [16,11]),(.truncated [16,12]),(.truncated [16,13]),(.truncated [16,14]),(.truncated [16,15])]

theorem s10_10_tail : runViews 2 (commonPrefix.drop 10) s10_10 = s18_2 := by
  have hs : runViews 2 [15] s10_10 = s11_10 := by decide
  change runViews 2 ([15] ++ (commonPrefix.drop 11)) s10_10 = s18_2
  rw [runViews_append, hs]
  exact s11_10_tail

def s10_11 : List CausalView := [(.truncated [16,8]),(.truncated [16,9]),(.truncated [16,10]),(.truncated [16,11]),(.truncated [16,12]),(.truncated [16,13]),(.truncated [16,14]),(.truncated [16,15]),(.truncated [13,0]),(.truncated [13,1]),(.truncated [13,2]),(.truncated [13,3]),(.truncated [13,4]),(.truncated [13,5]),(.truncated [13,6]),(.truncated [13,7]),(.truncated [13,8]),(.truncated [13,9]),(.truncated [13,10]),(.truncated [13,11]),(.truncated [13,12]),(.truncated [13,13]),(.truncated [13,14]),(.truncated [13,15]),(.truncated [13,16]),(.truncated [13,17]),(.truncated [14,0]),(.truncated [14,1]),(.truncated [14,2]),(.truncated [14,3]),(.truncated [14,4]),(.truncated [14,5]),(.truncated [14,6]),(.truncated [14,7]),(.truncated [14,8]),(.truncated [14,10]),(.truncated [14,11]),(.truncated [14,12]),(.truncated [14,13]),(.truncated [14,14]),(.truncated [14,15]),(.truncated [12,16]),(.truncated [12,17]),(.truncated [13,18]),(.truncated [14,9]),(.truncated [15,0]),(.truncated [15,1]),(.truncated [15,2]),(.truncated [15,3])]

theorem s10_11_tail : runViews 2 (commonPrefix.drop 10) s10_11 = s18_1 := by
  have hs : runViews 2 [15] s10_11 = s11_11 := by decide
  change runViews 2 ([15] ++ (commonPrefix.drop 11)) s10_11 = s18_1
  rw [runViews_append, hs]
  exact s11_11_tail

def s10_12 : List CausalView := [(.truncated [15,4]),(.truncated [15,5]),(.truncated [15,6]),(.truncated [15,7]),(.truncated [15,8]),(.truncated [15,9]),(.truncated [15,10]),(.truncated [15,11]),(.truncated [15,12]),(.truncated [15,13]),(.truncated [15,14]),(.truncated [15,15]),(.truncated [15,16]),(.truncated [15,17]),(.truncated [15,18]),(.truncated [16,0]),(.truncated [16,1]),(.truncated [16,2]),(.truncated [16,3]),(.truncated [16,4]),(.truncated [16,5]),(.truncated [16,6]),(.truncated [16,7]),(.truncated [16,8]),(.truncated [16,9]),(.truncated [16,10]),(.truncated [16,11]),(.truncated [16,12]),(.truncated [16,13]),(.truncated [16,14]),(.truncated [16,15]),(.truncated [12,16]),(.truncated [12,17]),(.truncated [13,0]),(.truncated [13,1]),(.truncated [13,2]),(.truncated [13,3]),(.truncated [13,4]),(.truncated [13,5]),(.truncated [13,6]),(.truncated [13,7]),(.truncated [13,8]),(.truncated [13,9]),(.truncated [13,10]),(.truncated [13,11]),(.truncated [13,12]),(.truncated [13,13]),(.truncated [13,14]),(.truncated [13,15]),(.truncated [13,16]),(.truncated [13,17]),(.truncated [13,18]),(.truncated [14,0]),(.truncated [14,1]),(.truncated [14,2]),(.truncated [14,3]),(.truncated [14,4]),(.truncated [14,5]),(.truncated [14,6]),(.truncated [14,7]),(.truncated [14,8]),(.truncated [14,9]),(.truncated [14,10]),(.truncated [14,11]),(.truncated [14,12]),(.truncated [14,13]),(.truncated [14,14]),(.truncated [14,15])]

theorem s10_12_tail : runViews 2 (commonPrefix.drop 10) s10_12 = s18_2 := by
  have hs : runViews 2 [15] s10_12 = s11_12 := by decide
  change runViews 2 ([15] ++ (commonPrefix.drop 11)) s10_12 = s18_2
  rw [runViews_append, hs]
  exact s11_12_tail

def s9_0 : List CausalView := []

theorem s9_0_tail : runViews 2 (commonPrefix.drop 9) s9_0 = s18_0 := by
  have hs : runViews 2 [2] s9_0 = s10_0 := by decide
  change runViews 2 ([2] ++ (commonPrefix.drop 10)) s9_0 = s18_0
  rw [runViews_append, hs]
  exact s10_0_tail

def s9_1 : List CausalView := [(.truncated [7,14]),(.truncated [7,15]),(.truncated [7,16]),(.truncated [7,17]),(.truncated [5,18]),(.truncated [6,9]),(.truncated [6,0]),(.truncated [6,1]),(.truncated [6,2]),(.truncated [6,3]),(.truncated [6,4]),(.truncated [6,5])]

theorem s9_1_tail : runViews 2 (commonPrefix.drop 9) s9_1 = s18_0 := by
  have hs : runViews 2 [2] s9_1 = s10_1 := by decide
  change runViews 2 ([2] ++ (commonPrefix.drop 10)) s9_1 = s18_0
  rw [runViews_append, hs]
  exact s10_1_tail

def s9_2 : List CausalView := [(.truncated [6,10]),(.truncated [6,11]),(.truncated [6,12]),(.truncated [6,13])]

theorem s9_2_tail : runViews 2 (commonPrefix.drop 9) s9_2 = s18_0 := by
  have hs : runViews 2 [2] s9_2 = s10_2 := by decide
  change runViews 2 ([2] ++ (commonPrefix.drop 10)) s9_2 = s18_0
  rw [runViews_append, hs]
  exact s10_2_tail

def s9_3 : List CausalView := [(.truncated [6,6]),(.truncated [6,7]),(.truncated [6,8]),(.truncated [6,10]),(.truncated [6,11]),(.truncated [6,12]),(.truncated [6,13]),(.truncated [6,14]),(.truncated [6,15]),(.truncated [6,16]),(.truncated [6,17]),(.truncated [5,18]),(.truncated [6,9]),(.truncated [7,0]),(.truncated [7,1])]

theorem s9_3_tail : runViews 2 (commonPrefix.drop 9) s9_3 = s18_1 := by
  have hs : runViews 2 [2] s9_3 = s10_3 := by decide
  change runViews 2 ([2] ++ (commonPrefix.drop 10)) s9_3 = s18_1
  rw [runViews_append, hs]
  exact s10_3_tail

def s9_4 : List CausalView := [(.truncated [7,2]),(.truncated [7,3]),(.truncated [7,4]),(.truncated [7,5]),(.truncated [7,6]),(.truncated [7,7]),(.truncated [7,8]),(.truncated [7,9]),(.truncated [7,10]),(.truncated [7,11]),(.truncated [7,12]),(.truncated [7,13]),(.truncated [7,14]),(.truncated [7,15]),(.truncated [7,16]),(.truncated [7,17])]

theorem s9_4_tail : runViews 2 (commonPrefix.drop 9) s9_4 = s18_2 := by
  have hs : runViews 2 [2] s9_4 = s10_4 := by decide
  change runViews 2 ([2] ++ (commonPrefix.drop 10)) s9_4 = s18_2
  rw [runViews_append, hs]
  exact s10_4_tail

def s9_5 : List CausalView := [(.truncated [5,18]),(.truncated [6,0]),(.truncated [6,1]),(.truncated [6,2]),(.truncated [6,3]),(.truncated [6,4]),(.truncated [6,5]),(.truncated [6,6]),(.truncated [6,7]),(.truncated [6,8]),(.truncated [6,9]),(.truncated [6,10]),(.truncated [6,11]),(.truncated [6,12]),(.truncated [6,13]),(.truncated [6,14]),(.truncated [6,15]),(.truncated [6,16]),(.truncated [6,17])]

theorem s9_5_tail : runViews 2 (commonPrefix.drop 9) s9_5 = s18_0 := by
  have hs : runViews 2 [2] s9_5 = s10_5 := by decide
  change runViews 2 ([2] ++ (commonPrefix.drop 10)) s9_5 = s18_0
  rw [runViews_append, hs]
  exact s10_5_tail

def s9_6 : List CausalView := [(.truncated [5,18]),(.truncated [6,9]),(.truncated [7,0]),(.truncated [7,1]),(.truncated [7,2]),(.truncated [7,3]),(.truncated [7,4]),(.truncated [7,5]),(.truncated [7,6]),(.truncated [7,7]),(.truncated [7,8]),(.truncated [7,9]),(.truncated [7,10]),(.truncated [7,11]),(.truncated [7,12]),(.truncated [7,13]),(.truncated [7,14]),(.truncated [7,15]),(.truncated [7,16]),(.truncated [7,17])]

theorem s9_6_tail : runViews 2 (commonPrefix.drop 9) s9_6 = s18_2 := by
  have hs : runViews 2 [2] s9_6 = s10_6 := by decide
  change runViews 2 ([2] ++ (commonPrefix.drop 10)) s9_6 = s18_2
  rw [runViews_append, hs]
  exact s10_6_tail

def s9_7 : List CausalView := [(.truncated [10,14]),(.truncated [10,15]),(.truncated [10,16]),(.truncated [10,17])]

theorem s9_7_tail : runViews 2 (commonPrefix.drop 9) s9_7 = s18_0 := by
  have hs : runViews 2 [2] s9_7 = s10_0 := by decide
  change runViews 2 ([2] ++ (commonPrefix.drop 10)) s9_7 = s18_0
  rw [runViews_append, hs]
  exact s10_0_tail

def s9_8 : List CausalView := [(.truncated [7,10]),(.truncated [7,11]),(.truncated [7,12]),(.truncated [7,13]),(.truncated [7,14]),(.truncated [7,15]),(.truncated [7,16]),(.truncated [7,17]),(.truncated [10,2]),(.truncated [10,3]),(.truncated [10,4]),(.truncated [10,5]),(.truncated [10,6]),(.truncated [10,7]),(.truncated [10,8]),(.truncated [10,9]),(.truncated [10,10]),(.truncated [10,11]),(.truncated [10,12]),(.truncated [10,13]),(.truncated [10,14]),(.truncated [10,15]),(.truncated [10,16]),(.truncated [10,17])]

theorem s9_8_tail : runViews 2 (commonPrefix.drop 9) s9_8 = s18_0 := by
  have hs : runViews 2 [2] s9_8 = s10_7 := by decide
  change runViews 2 ([2] ++ (commonPrefix.drop 10)) s9_8 = s18_0
  rw [runViews_append, hs]
  exact s10_7_tail

def s9_9 : List CausalView := [(.truncated [9,18]),(.truncated [10,9]),(.truncated [11,0]),(.truncated [11,1]),(.truncated [11,2]),(.truncated [11,3]),(.truncated [11,4]),(.truncated [11,5]),(.truncated [11,6]),(.truncated [11,7]),(.truncated [11,8]),(.truncated [11,9]),(.truncated [11,10]),(.truncated [11,11]),(.truncated [11,12]),(.truncated [11,13])]

theorem s9_9_tail : runViews 2 (commonPrefix.drop 9) s9_9 = s18_0 := by
  have hs : runViews 2 [2] s9_9 = s10_0 := by decide
  change runViews 2 ([2] ++ (commonPrefix.drop 10)) s9_9 = s18_0
  rw [runViews_append, hs]
  exact s10_0_tail

def s9_10 : List CausalView := [(.truncated [10,10]),(.truncated [10,11]),(.truncated [10,12]),(.truncated [10,13])]

theorem s9_10_tail : runViews 2 (commonPrefix.drop 9) s9_10 = s18_0 := by
  have hs : runViews 2 [2] s9_10 = s10_0 := by decide
  change runViews 2 ([2] ++ (commonPrefix.drop 10)) s9_10 = s18_0
  rw [runViews_append, hs]
  exact s10_0_tail

def s9_11 : List CausalView := [(.truncated [11,14]),(.truncated [11,15]),(.truncated [11,16]),(.truncated [11,17]),(.truncated [11,18]),(.truncated [12,9]),(.truncated [12,0]),(.truncated [12,1]),(.truncated [12,2]),(.truncated [12,3]),(.truncated [12,4]),(.truncated [12,5]),(.truncated [10,2]),(.truncated [10,3]),(.truncated [10,4]),(.truncated [10,5]),(.truncated [10,6]),(.truncated [10,7]),(.truncated [10,8]),(.truncated [10,9]),(.truncated [10,10]),(.truncated [10,11]),(.truncated [10,12]),(.truncated [10,13])]

theorem s9_11_tail : runViews 2 (commonPrefix.drop 9) s9_11 = s18_0 := by
  have hs : runViews 2 [2] s9_11 = s10_0 := by decide
  change runViews 2 ([2] ++ (commonPrefix.drop 10)) s9_11 = s18_0
  rw [runViews_append, hs]
  exact s10_0_tail

def s9_12 : List CausalView := [(.truncated [10,14]),(.truncated [10,15]),(.truncated [10,16]),(.truncated [10,17]),(.truncated [9,18]),(.truncated [10,9]),(.truncated [11,0]),(.truncated [11,1]),(.truncated [11,2]),(.truncated [11,3]),(.truncated [11,4]),(.truncated [11,5]),(.truncated [11,6]),(.truncated [11,7]),(.truncated [11,8]),(.truncated [11,9])]

theorem s9_12_tail : runViews 2 (commonPrefix.drop 9) s9_12 = s18_0 := by
  have hs : runViews 2 [2] s9_12 = s10_0 := by decide
  change runViews 2 ([2] ++ (commonPrefix.drop 10)) s9_12 = s18_0
  rw [runViews_append, hs]
  exact s10_0_tail

def s9_13 : List CausalView := [(.truncated [7,6]),(.truncated [7,7]),(.truncated [7,8]),(.truncated [7,9])]

theorem s9_13_tail : runViews 2 (commonPrefix.drop 9) s9_13 = s18_2 := by
  have hs : runViews 2 [2] s9_13 = s10_8 := by decide
  change runViews 2 ([2] ++ (commonPrefix.drop 10)) s9_13 = s18_2
  rw [runViews_append, hs]
  exact s10_8_tail

def s9_14 : List CausalView := [(.truncated [11,10]),(.truncated [11,11]),(.truncated [11,12]),(.truncated [11,13])]

theorem s9_14_tail : runViews 2 (commonPrefix.drop 9) s9_14 = s18_0 := by
  have hs : runViews 2 [2] s9_14 = s10_0 := by decide
  change runViews 2 ([2] ++ (commonPrefix.drop 10)) s9_14 = s18_0
  rw [runViews_append, hs]
  exact s10_0_tail

def s9_15 : List CausalView := [(.truncated [6,6]),(.truncated [6,7]),(.truncated [6,8]),(.truncated [6,10]),(.truncated [6,11]),(.truncated [6,12]),(.truncated [6,13]),(.truncated [6,14]),(.truncated [6,15]),(.truncated [6,16]),(.truncated [6,17]),(.truncated [5,18]),(.truncated [6,9]),(.truncated [7,0]),(.truncated [7,1]),(.truncated [7,2]),(.truncated [7,3]),(.truncated [7,4]),(.truncated [7,5]),(.truncated [7,6]),(.truncated [7,7]),(.truncated [7,8]),(.truncated [7,9]),(.truncated [7,10]),(.truncated [7,11]),(.truncated [7,12]),(.truncated [7,13]),(.truncated [7,14]),(.truncated [7,15]),(.truncated [7,16]),(.truncated [7,17])]

theorem s9_15_tail : runViews 2 (commonPrefix.drop 9) s9_15 = s18_2 := by
  have hs : runViews 2 [2] s9_15 = s10_9 := by decide
  change runViews 2 ([2] ++ (commonPrefix.drop 10)) s9_15 = s18_2
  rw [runViews_append, hs]
  exact s10_9_tail

def s9_16 : List CausalView := [(.truncated [6,0]),(.truncated [6,1]),(.truncated [6,2]),(.truncated [6,3]),(.truncated [6,4]),(.truncated [6,5]),(.truncated [6,6]),(.truncated [6,7]),(.truncated [6,8]),(.truncated [6,10]),(.truncated [6,11]),(.truncated [6,12]),(.truncated [6,13]),(.truncated [6,14]),(.truncated [6,15]),(.truncated [6,16]),(.truncated [6,17]),(.truncated [5,18]),(.truncated [6,9]),(.truncated [7,0]),(.truncated [7,1]),(.truncated [7,2]),(.truncated [7,3]),(.truncated [7,4]),(.truncated [7,5]),(.truncated [7,6]),(.truncated [7,7]),(.truncated [7,8]),(.truncated [7,9]),(.truncated [7,10]),(.truncated [7,11]),(.truncated [7,12]),(.truncated [7,13]),(.truncated [7,14]),(.truncated [7,15]),(.truncated [7,16]),(.truncated [7,17])]

theorem s9_16_tail : runViews 2 (commonPrefix.drop 9) s9_16 = s18_2 := by
  have hs : runViews 2 [2] s9_16 = s10_10 := by decide
  change runViews 2 ([2] ++ (commonPrefix.drop 10)) s9_16 = s18_2
  rw [runViews_append, hs]
  exact s10_10_tail

def s9_17 : List CausalView := [(.truncated [7,10]),(.truncated [7,11]),(.truncated [7,12]),(.truncated [7,13]),(.truncated [7,14]),(.truncated [7,15]),(.truncated [7,16]),(.truncated [7,17]),(.truncated [10,2]),(.truncated [10,3]),(.truncated [10,4]),(.truncated [10,5]),(.truncated [10,6]),(.truncated [10,7]),(.truncated [10,8]),(.truncated [10,10]),(.truncated [10,11]),(.truncated [10,12]),(.truncated [10,13]),(.truncated [10,14]),(.truncated [10,15]),(.truncated [10,16]),(.truncated [10,17]),(.truncated [9,18]),(.truncated [10,9]),(.truncated [11,0]),(.truncated [11,1]),(.truncated [11,2]),(.truncated [11,3]),(.truncated [11,4]),(.truncated [11,5]),(.truncated [11,6]),(.truncated [11,7]),(.truncated [11,8]),(.truncated [11,9]),(.truncated [11,10]),(.truncated [11,11]),(.truncated [11,12]),(.truncated [11,13])]

theorem s9_17_tail : runViews 2 (commonPrefix.drop 9) s9_17 = s18_0 := by
  have hs : runViews 2 [2] s9_17 = s10_7 := by decide
  change runViews 2 ([2] ++ (commonPrefix.drop 10)) s9_17 = s18_0
  rw [runViews_append, hs]
  exact s10_7_tail

def s9_18 : List CausalView := [(.truncated [11,14]),(.truncated [11,15]),(.truncated [11,16]),(.truncated [11,17]),(.truncated [11,18]),(.truncated [12,9]),(.truncated [12,0]),(.truncated [12,1]),(.truncated [12,2]),(.truncated [12,3]),(.truncated [12,4]),(.truncated [12,5]),(.truncated [10,2]),(.truncated [10,3]),(.truncated [10,4]),(.truncated [10,5]),(.truncated [10,6]),(.truncated [10,7]),(.truncated [10,8]),(.truncated [10,10]),(.truncated [10,11]),(.truncated [10,12]),(.truncated [10,13]),(.truncated [10,14]),(.truncated [10,15]),(.truncated [10,16]),(.truncated [10,17]),(.truncated [9,18]),(.truncated [10,9]),(.truncated [11,0]),(.truncated [11,1]),(.truncated [11,2]),(.truncated [11,3]),(.truncated [11,4]),(.truncated [11,5]),(.truncated [11,6]),(.truncated [11,7]),(.truncated [11,8]),(.truncated [11,9])]

theorem s9_18_tail : runViews 2 (commonPrefix.drop 9) s9_18 = s18_0 := by
  have hs : runViews 2 [2] s9_18 = s10_0 := by decide
  change runViews 2 ([2] ++ (commonPrefix.drop 10)) s9_18 = s18_0
  rw [runViews_append, hs]
  exact s10_0_tail

def s9_19 : List CausalView := [(.truncated [7,14]),(.truncated [7,15]),(.truncated [7,16]),(.truncated [7,17]),(.truncated [6,0]),(.truncated [6,1]),(.truncated [6,2]),(.truncated [6,3]),(.truncated [6,4]),(.truncated [6,5]),(.truncated [6,6]),(.truncated [6,7]),(.truncated [6,8]),(.truncated [6,10]),(.truncated [6,11]),(.truncated [6,12]),(.truncated [6,13]),(.truncated [6,14]),(.truncated [6,15]),(.truncated [6,16]),(.truncated [6,17]),(.truncated [5,18]),(.truncated [6,9]),(.truncated [7,0]),(.truncated [7,1])]

theorem s9_19_tail : runViews 2 (commonPrefix.drop 9) s9_19 = s18_1 := by
  have hs : runViews 2 [2] s9_19 = s10_11 := by decide
  change runViews 2 ([2] ++ (commonPrefix.drop 10)) s9_19 = s18_1
  rw [runViews_append, hs]
  exact s10_11_tail

def s9_20 : List CausalView := [(.truncated [7,2]),(.truncated [7,3]),(.truncated [7,4]),(.truncated [7,5]),(.truncated [7,6]),(.truncated [7,7]),(.truncated [7,8]),(.truncated [7,9]),(.truncated [7,10]),(.truncated [7,11]),(.truncated [7,12]),(.truncated [7,13]),(.truncated [7,14]),(.truncated [7,15]),(.truncated [7,16]),(.truncated [7,17]),(.truncated [5,18]),(.truncated [6,0]),(.truncated [6,1]),(.truncated [6,2]),(.truncated [6,3]),(.truncated [6,4]),(.truncated [6,5]),(.truncated [6,6]),(.truncated [6,7]),(.truncated [6,8]),(.truncated [6,9]),(.truncated [6,10]),(.truncated [6,11]),(.truncated [6,12]),(.truncated [6,13]),(.truncated [6,14]),(.truncated [6,15]),(.truncated [6,16]),(.truncated [6,17])]

theorem s9_20_tail : runViews 2 (commonPrefix.drop 9) s9_20 = s18_2 := by
  have hs : runViews 2 [2] s9_20 = s10_12 := by decide
  change runViews 2 ([2] ++ (commonPrefix.drop 10)) s9_20 = s18_2
  rw [runViews_append, hs]
  exact s10_12_tail

def s9_21 : List CausalView := [(.truncated [5,18]),(.truncated [6,9]),(.truncated [7,0]),(.truncated [7,1]),(.truncated [7,2]),(.truncated [7,3]),(.truncated [7,4]),(.truncated [7,5]),(.truncated [7,6]),(.truncated [7,7]),(.truncated [7,8]),(.truncated [7,9]),(.truncated [7,10]),(.truncated [7,11]),(.truncated [7,12]),(.truncated [7,13]),(.truncated [7,14]),(.truncated [7,15]),(.truncated [7,16]),(.truncated [7,17]),(.truncated [10,2]),(.truncated [10,3]),(.truncated [10,4]),(.truncated [10,5]),(.truncated [10,6]),(.truncated [10,7]),(.truncated [10,8]),(.truncated [10,9]),(.truncated [10,10]),(.truncated [10,11]),(.truncated [10,12]),(.truncated [10,13]),(.truncated [10,14]),(.truncated [10,15]),(.truncated [10,16]),(.truncated [10,17])]

theorem s9_21_tail : runViews 2 (commonPrefix.drop 9) s9_21 = s18_2 := by
  have hs : runViews 2 [2] s9_21 = s10_6 := by decide
  change runViews 2 ([2] ++ (commonPrefix.drop 10)) s9_21 = s18_2
  rw [runViews_append, hs]
  exact s10_6_tail

def s9_22 : List CausalView := [(.truncated [9,18]),(.truncated [11,0]),(.truncated [11,1]),(.truncated [11,2]),(.truncated [11,3]),(.truncated [11,4]),(.truncated [11,5]),(.truncated [11,6]),(.truncated [11,7]),(.truncated [11,8]),(.truncated [11,9]),(.truncated [11,10]),(.truncated [11,11]),(.truncated [11,12]),(.truncated [11,13]),(.truncated [11,14]),(.truncated [11,15]),(.truncated [11,16]),(.truncated [11,17]),(.truncated [11,18]),(.truncated [12,9]),(.truncated [12,0]),(.truncated [12,1]),(.truncated [12,2]),(.truncated [12,3]),(.truncated [12,4]),(.truncated [12,5]),(.truncated [10,2]),(.truncated [10,3]),(.truncated [10,4]),(.truncated [10,5]),(.truncated [10,6]),(.truncated [10,7]),(.truncated [10,8]),(.truncated [10,9]),(.truncated [10,10]),(.truncated [10,11]),(.truncated [10,12]),(.truncated [10,13])]

theorem s9_22_tail : runViews 2 (commonPrefix.drop 9) s9_22 = s18_0 := by
  have hs : runViews 2 [2] s9_22 = s10_0 := by decide
  change runViews 2 ([2] ++ (commonPrefix.drop 10)) s9_22 = s18_0
  rw [runViews_append, hs]
  exact s10_0_tail


end Fusion196.VerticalStack.PrebadgeMacroCorrelation.PrefixCache
