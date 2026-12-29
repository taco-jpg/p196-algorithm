import P196.UniformCapLeftTailDynamics.RootEightClosingOriginalEndpointFiniteCover
import P196.UniformCapLeftTailDynamics.RootEightCarryAnnotatedFilteredDAGCoverage

/-! Saved closing query37: a necessary original Q1 source endpoint.
Only recorded DAG transitions are used. The terminal cover retains both
closing endpoints, and the actual result preserves the complete parent.
Original query1043 endpoints6/7 are application evidence, not a theorem
premise or an asserted proof of an original-side finite cover.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open CarryAnnotatedPrefixInverse CarryAnnotatedDAGCoverage
open CarryAnnotatedFilteredDAGCoverage TerminalSixteenExactReversePrefixBounds
open ClosingOpeningSameWordPredecessor ClosingTailNineAnnotatedPrefix
open ClosingTailShortLongCover ClosingTailFiniteCover ClosingSyntheticTenFilteredCover
open ClosingOriginalOneEndpointCompatibility ClosingOriginalEndpointFiniteCover
open ClosingTerminalFilteredCoverage
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace ClosingSavedPairThirtySevenEndpointOne

def pair37Word : List Nat := [12,12,10,15,16,10,2,10,1,0]
def pair37TerminalRows : List EndpointRow := [([4,6,13,9,3,6,4,10,4,9],1,0),([4,6,13,9,3,6,4,10,4,14],1,0),([8,12,7,9,8,6,4,10,4,9],1,0),([8,12,7,9,8,6,4,10,4,14],1,0)]

def savedRows_1216 : List EndpointRow := []

theorem savedEdges_1216 :
    prefixPortTransitions 2 [] 1 0 0 0 3=[] := by
  decide

theorem savedCover_1216 :
    PlainNodeCoverage [2,10,1,0] [] 1 0 0 0 3 savedRows_1216 := by
  apply prefix_cons_cover_of_edges 2 [10,1,0] []
    1 0 0 0 3 []
    (fun row => row∈savedRows_1216) savedEdges_1216
  intro edge hEdge
  cases hEdge

def savedRows_1217 : List EndpointRow := []

theorem savedEdges_1217 :
    prefixPortTransitions 2 [] 1 0 0 1 4=[] := by
  decide

theorem savedCover_1217 :
    PlainNodeCoverage [2,10,1,0] [] 1 0 0 1 4 savedRows_1217 := by
  apply prefix_cons_cover_of_edges 2 [10,1,0] []
    1 0 0 1 4 []
    (fun row => row∈savedRows_1217) savedEdges_1217
  intro edge hEdge
  cases hEdge

def savedRows_1218 : List EndpointRow := (savedRows_1216.map (prependEndpoint 11)) ++ (savedRows_1217.map (prependEndpoint 11))

theorem savedEdges_1218 :
    prefixPortTransitions 10 [] 1 0 1 0 7=[(11,0,0),(11,0,1)] := by
  decide

theorem savedCover_1218 :
    PlainNodeCoverage [10,2,10,1,0] [] 1 0 1 0 7 savedRows_1218 := by
  apply prefix_cons_cover_of_edges 10 [2,10,1,0] []
    1 0 1 0 7 [(11,0,0),(11,0,1)]
    (fun row => row∈savedRows_1218) savedEdges_1218
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_1216 := savedCover_1216 row hRow
    have hLift : prependEndpoint 11 row∈savedRows_1216.map (prependEndpoint 11) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 11 row∈(savedRows_1216.map (prependEndpoint 11)) ++ (savedRows_1217.map (prependEndpoint 11))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_1217 := savedCover_1217 row hRow
    have hLift : prependEndpoint 11 row∈savedRows_1217.map (prependEndpoint 11) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 11 row∈(savedRows_1216.map (prependEndpoint 11)) ++ (savedRows_1217.map (prependEndpoint 11))
    exact List.mem_append.mpr (Or.inr (hLift))

def savedRows_1219 : List EndpointRow := []

theorem savedEdges_1219 :
    prefixPortTransitions 10 [] 1 1 0 0 9=[] := by
  decide

theorem savedCover_1219 :
    PlainNodeCoverage [10,1,0] [] 1 1 0 0 9 savedRows_1219 := by
  apply prefix_cons_cover_of_edges 10 [1,0] []
    1 1 0 0 9 []
    (fun row => row∈savedRows_1219) savedEdges_1219
  intro edge hEdge
  cases hEdge

def savedRows_1220 : List EndpointRow := (savedRows_1219.map (prependEndpoint 14))

theorem savedEdges_1220 :
    prefixPortTransitions 2 [] 1 1 1 0 2=[(14,0,0)] := by
  decide

theorem savedCover_1220 :
    PlainNodeCoverage [2,10,1,0] [] 1 1 1 0 2 savedRows_1220 := by
  apply prefix_cons_cover_of_edges 2 [10,1,0] []
    1 1 1 0 2 [(14,0,0)]
    (fun row => row∈savedRows_1220) savedEdges_1220
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · intro row hRow
    have hChild : row∈savedRows_1219 := savedCover_1219 row hRow
    have hLift : prependEndpoint 14 row∈savedRows_1219.map (prependEndpoint 14) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 14 row∈(savedRows_1219.map (prependEndpoint 14))
    exact hLift

def savedRows_1221 : List EndpointRow := []

theorem savedEdges_1221 :
    prefixPortTransitions 2 [] 1 1 1 1 3=[] := by
  decide

theorem savedCover_1221 :
    PlainNodeCoverage [2,10,1,0] [] 1 1 1 1 3 savedRows_1221 := by
  apply prefix_cons_cover_of_edges 2 [10,1,0] []
    1 1 1 1 3 []
    (fun row => row∈savedRows_1221) savedEdges_1221
  intro edge hEdge
  cases hEdge

def savedRows_1222 : List EndpointRow := (savedRows_1220.map (prependEndpoint 15)) ++ (savedRows_1221.map (prependEndpoint 15))

theorem savedEdges_1222 :
    prefixPortTransitions 10 [] 1 0 1 1 8=[(15,1,0),(15,1,1)] := by
  decide

theorem savedCover_1222 :
    PlainNodeCoverage [10,2,10,1,0] [] 1 0 1 1 8 savedRows_1222 := by
  apply prefix_cons_cover_of_edges 10 [2,10,1,0] []
    1 0 1 1 8 [(15,1,0),(15,1,1)]
    (fun row => row∈savedRows_1222) savedEdges_1222
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_1220 := savedCover_1220 row hRow
    have hLift : prependEndpoint 15 row∈savedRows_1220.map (prependEndpoint 15) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 15 row∈(savedRows_1220.map (prependEndpoint 15)) ++ (savedRows_1221.map (prependEndpoint 15))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_1221 := savedCover_1221 row hRow
    have hLift : prependEndpoint 15 row∈savedRows_1221.map (prependEndpoint 15) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 15 row∈(savedRows_1220.map (prependEndpoint 15)) ++ (savedRows_1221.map (prependEndpoint 15))
    exact List.mem_append.mpr (Or.inr (hLift))

def savedRows_1223 : List EndpointRow := (savedRows_1218.map (prependEndpoint 13)) ++ (savedRows_1222.map (prependEndpoint 13))

theorem savedEdges_1223 :
    prefixPortTransitions 16 [] 0 0 1 0 9=[(13,1,0),(13,1,1)] := by
  decide

theorem savedCover_1223 :
    PlainNodeCoverage [16,10,2,10,1,0] [] 0 0 1 0 9 savedRows_1223 := by
  apply prefix_cons_cover_of_edges 16 [10,2,10,1,0] []
    0 0 1 0 9 [(13,1,0),(13,1,1)]
    (fun row => row∈savedRows_1223) savedEdges_1223
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_1218 := savedCover_1218 row hRow
    have hLift : prependEndpoint 13 row∈savedRows_1218.map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈(savedRows_1218.map (prependEndpoint 13)) ++ (savedRows_1222.map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_1222 := savedCover_1222 row hRow
    have hLift : prependEndpoint 13 row∈savedRows_1222.map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈(savedRows_1218.map (prependEndpoint 13)) ++ (savedRows_1222.map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inr (hLift))

def savedRows_1224 : List EndpointRow := (savedRows_1223.map (prependEndpoint 4))

theorem savedEdges_1224 :
    prefixPortTransitions 15 [] 0 0 0 0 6=[(4,1,0)] := by
  decide

theorem savedCover_1224 :
    PlainNodeCoverage [15,16,10,2,10,1,0] [] 0 0 0 0 6 savedRows_1224 := by
  apply prefix_cons_cover_of_edges 15 [16,10,2,10,1,0] []
    0 0 0 0 6 [(4,1,0)]
    (fun row => row∈savedRows_1224) savedEdges_1224
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · intro row hRow
    have hChild : row∈savedRows_1223 := savedCover_1223 row hRow
    have hLift : prependEndpoint 4 row∈savedRows_1223.map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈(savedRows_1223.map (prependEndpoint 4))
    exact hLift

def savedRows_1225 : List EndpointRow := []

theorem savedEdges_1225 :
    prefixPortTransitions 2 [] 1 0 1 0 3=[] := by
  decide

theorem savedCover_1225 :
    PlainNodeCoverage [2,10,1,0] [] 1 0 1 0 3 savedRows_1225 := by
  apply prefix_cons_cover_of_edges 2 [10,1,0] []
    1 0 1 0 3 []
    (fun row => row∈savedRows_1225) savedEdges_1225
  intro edge hEdge
  cases hEdge

def savedRows_1226 : List EndpointRow := []

theorem savedEdges_1226 :
    prefixPortTransitions 2 [] 1 0 1 1 4=[] := by
  decide

theorem savedCover_1226 :
    PlainNodeCoverage [2,10,1,0] [] 1 0 1 1 4 savedRows_1226 := by
  apply prefix_cons_cover_of_edges 2 [10,1,0] []
    1 0 1 1 4 []
    (fun row => row∈savedRows_1226) savedEdges_1226
  intro edge hEdge
  cases hEdge

def savedRows_1227 : List EndpointRow := (savedRows_1225.map (prependEndpoint 11)) ++ (savedRows_1226.map (prependEndpoint 11))

theorem savedEdges_1227 :
    prefixPortTransitions 10 [] 0 0 1 0 7=[(11,1,0),(11,1,1)] := by
  decide

theorem savedCover_1227 :
    PlainNodeCoverage [10,2,10,1,0] [] 0 0 1 0 7 savedRows_1227 := by
  apply prefix_cons_cover_of_edges 10 [2,10,1,0] []
    0 0 1 0 7 [(11,1,0),(11,1,1)]
    (fun row => row∈savedRows_1227) savedEdges_1227
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_1225 := savedCover_1225 row hRow
    have hLift : prependEndpoint 11 row∈savedRows_1225.map (prependEndpoint 11) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 11 row∈(savedRows_1225.map (prependEndpoint 11)) ++ (savedRows_1226.map (prependEndpoint 11))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_1226 := savedCover_1226 row hRow
    have hLift : prependEndpoint 11 row∈savedRows_1226.map (prependEndpoint 11) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 11 row∈(savedRows_1225.map (prependEndpoint 11)) ++ (savedRows_1226.map (prependEndpoint 11))
    exact List.mem_append.mpr (Or.inr (hLift))

def savedRows_272 : List EndpointRow := []

theorem savedEdges_272 :
    prefixPortTransitions 0 [] 0 0 1 0 1=[] := by
  decide

theorem savedCover_272 :
    PlainNodeCoverage [0] [] 0 0 1 0 1 savedRows_272 := by
  apply prefix_cons_cover_of_edges 0 [] []
    0 0 1 0 1 []
    (fun row => row∈savedRows_272) savedEdges_272
  intro edge hEdge
  cases hEdge

def savedRows_273 : List EndpointRow := []

theorem savedEdges_273 :
    prefixPortTransitions 0 [] 0 0 1 1 2=[] := by
  decide

theorem savedCover_273 :
    PlainNodeCoverage [0] [] 0 0 1 1 2 savedRows_273 := by
  apply prefix_cons_cover_of_edges 0 [] []
    0 0 1 1 2 []
    (fun row => row∈savedRows_273) savedEdges_273
  intro edge hEdge
  cases hEdge

def savedRows_274 : List EndpointRow := (savedRows_272.map (prependEndpoint 0)) ++ (savedRows_273.map (prependEndpoint 0))

theorem savedEdges_274 :
    prefixPortTransitions 1 [] 0 0 0 0 0=[(0,1,0),(0,1,1)] := by
  decide

theorem savedCover_274 :
    PlainNodeCoverage [1,0] [] 0 0 0 0 0 savedRows_274 := by
  apply prefix_cons_cover_of_edges 1 [0] []
    0 0 0 0 0 [(0,1,0),(0,1,1)]
    (fun row => row∈savedRows_274) savedEdges_274
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_272 := savedCover_272 row hRow
    have hLift : prependEndpoint 0 row∈savedRows_272.map (prependEndpoint 0) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 0 row∈(savedRows_272.map (prependEndpoint 0)) ++ (savedRows_273.map (prependEndpoint 0))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_273 := savedCover_273 row hRow
    have hLift : prependEndpoint 0 row∈savedRows_273.map (prependEndpoint 0) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 0 row∈(savedRows_272.map (prependEndpoint 0)) ++ (savedRows_273.map (prependEndpoint 0))
    exact List.mem_append.mpr (Or.inr (hLift))

def savedRows_151 : List EndpointRow := [([],1,0)]

theorem savedCover_151 :
    PlainNodeCoverage [] [] 0 1 1 0 9 savedRows_151 := by
  apply plain_node_nil [] 0 1 1 0 9 savedRows_151
  change ([],1,0)∈[([],1,0)]
  exact List.mem_cons.mpr (Or.inl rfl)

def savedRows_152 : List EndpointRow := (savedRows_151.map (prependEndpoint 4))

theorem savedEdges_152 :
    prefixPortTransitions 0 [] 0 1 0 0 0=[(4,1,0)] := by
  decide

theorem savedCover_152 :
    PlainNodeCoverage [0] [] 0 1 0 0 0 savedRows_152 := by
  apply prefix_cons_cover_of_edges 0 [] []
    0 1 0 0 0 [(4,1,0)]
    (fun row => row∈savedRows_152) savedEdges_152
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · intro row hRow
    have hChild : row∈savedRows_151 := savedCover_151 row hRow
    have hLift : prependEndpoint 4 row∈savedRows_151.map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈(savedRows_151.map (prependEndpoint 4))
    exact hLift

def savedRows_153 : List EndpointRow := []

theorem savedEdges_153 :
    prefixPortTransitions 0 [] 0 1 0 1 1=[] := by
  decide

theorem savedCover_153 :
    PlainNodeCoverage [0] [] 0 1 0 1 1 savedRows_153 := by
  apply prefix_cons_cover_of_edges 0 [] []
    0 1 0 1 1 []
    (fun row => row∈savedRows_153) savedEdges_153
  intro edge hEdge
  cases hEdge

def savedRows_275 : List EndpointRow := (savedRows_152.map (prependEndpoint 5)) ++ (savedRows_153.map (prependEndpoint 5))

theorem savedEdges_275 :
    prefixPortTransitions 1 [] 0 0 0 1 1=[(5,0,0),(5,0,1)] := by
  decide

theorem savedCover_275 :
    PlainNodeCoverage [1,0] [] 0 0 0 1 1 savedRows_275 := by
  apply prefix_cons_cover_of_edges 1 [0] []
    0 0 0 1 1 [(5,0,0),(5,0,1)]
    (fun row => row∈savedRows_275) savedEdges_275
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_152 := savedCover_152 row hRow
    have hLift : prependEndpoint 5 row∈savedRows_152.map (prependEndpoint 5) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 5 row∈(savedRows_152.map (prependEndpoint 5)) ++ (savedRows_153.map (prependEndpoint 5))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_153 := savedCover_153 row hRow
    have hLift : prependEndpoint 5 row∈savedRows_153.map (prependEndpoint 5) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 5 row∈(savedRows_152.map (prependEndpoint 5)) ++ (savedRows_153.map (prependEndpoint 5))
    exact List.mem_append.mpr (Or.inr (hLift))

def savedRows_1228 : List EndpointRow := (savedRows_274.map (prependEndpoint 0)) ++ (savedRows_275.map (prependEndpoint 0))

theorem savedEdges_1228 :
    prefixPortTransitions 10 [] 0 1 0 0 9=[(0,0,0),(0,0,1)] := by
  decide

theorem savedCover_1228 :
    PlainNodeCoverage [10,1,0] [] 0 1 0 0 9 savedRows_1228 := by
  apply prefix_cons_cover_of_edges 10 [1,0] []
    0 1 0 0 9 [(0,0,0),(0,0,1)]
    (fun row => row∈savedRows_1228) savedEdges_1228
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_274 := savedCover_274 row hRow
    have hLift : prependEndpoint 0 row∈savedRows_274.map (prependEndpoint 0) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 0 row∈(savedRows_274.map (prependEndpoint 0)) ++ (savedRows_275.map (prependEndpoint 0))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_275 := savedCover_275 row hRow
    have hLift : prependEndpoint 0 row∈savedRows_275.map (prependEndpoint 0) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 0 row∈(savedRows_274.map (prependEndpoint 0)) ++ (savedRows_275.map (prependEndpoint 0))
    exact List.mem_append.mpr (Or.inr (hLift))

def savedRows_1229 : List EndpointRow := (savedRows_1228.map (prependEndpoint 4)) ++ (savedRows_1219.map (prependEndpoint 9))

theorem savedEdges_1229 :
    prefixPortTransitions 2 [] 1 1 0 0 2=[(4,0,0),(9,0,0)] := by
  decide

theorem savedCover_1229 :
    PlainNodeCoverage [2,10,1,0] [] 1 1 0 0 2 savedRows_1229 := by
  apply prefix_cons_cover_of_edges 2 [10,1,0] []
    1 1 0 0 2 [(4,0,0),(9,0,0)]
    (fun row => row∈savedRows_1229) savedEdges_1229
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_1228 := savedCover_1228 row hRow
    have hLift : prependEndpoint 4 row∈savedRows_1228.map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈(savedRows_1228.map (prependEndpoint 4)) ++ (savedRows_1219.map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_1219 := savedCover_1219 row hRow
    have hLift : prependEndpoint 9 row∈savedRows_1219.map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈(savedRows_1228.map (prependEndpoint 4)) ++ (savedRows_1219.map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inr (hLift))

def savedRows_1230 : List EndpointRow := []

theorem savedEdges_1230 :
    prefixPortTransitions 2 [] 1 1 0 1 3=[] := by
  decide

theorem savedCover_1230 :
    PlainNodeCoverage [2,10,1,0] [] 1 1 0 1 3 savedRows_1230 := by
  apply prefix_cons_cover_of_edges 2 [10,1,0] []
    1 1 0 1 3 []
    (fun row => row∈savedRows_1230) savedEdges_1230
  intro edge hEdge
  cases hEdge

def savedRows_1231 : List EndpointRow := (savedRows_1229.map (prependEndpoint 16)) ++ (savedRows_1230.map (prependEndpoint 16))

theorem savedEdges_1231 :
    prefixPortTransitions 10 [] 0 0 1 1 8=[(16,0,0),(16,0,1)] := by
  decide

theorem savedCover_1231 :
    PlainNodeCoverage [10,2,10,1,0] [] 0 0 1 1 8 savedRows_1231 := by
  apply prefix_cons_cover_of_edges 10 [2,10,1,0] []
    0 0 1 1 8 [(16,0,0),(16,0,1)]
    (fun row => row∈savedRows_1231) savedEdges_1231
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_1229 := savedCover_1229 row hRow
    have hLift : prependEndpoint 16 row∈savedRows_1229.map (prependEndpoint 16) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 16 row∈(savedRows_1229.map (prependEndpoint 16)) ++ (savedRows_1230.map (prependEndpoint 16))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_1230 := savedCover_1230 row hRow
    have hLift : prependEndpoint 16 row∈savedRows_1230.map (prependEndpoint 16) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 16 row∈(savedRows_1229.map (prependEndpoint 16)) ++ (savedRows_1230.map (prependEndpoint 16))
    exact List.mem_append.mpr (Or.inr (hLift))

def savedRows_1232 : List EndpointRow := (savedRows_1227.map (prependEndpoint 3)) ++ (savedRows_1231.map (prependEndpoint 3))

theorem savedEdges_1232 :
    prefixPortTransitions 16 [] 0 1 0 0 8=[(3,1,0),(3,1,1)] := by
  decide

theorem savedCover_1232 :
    PlainNodeCoverage [16,10,2,10,1,0] [] 0 1 0 0 8 savedRows_1232 := by
  apply prefix_cons_cover_of_edges 16 [10,2,10,1,0] []
    0 1 0 0 8 [(3,1,0),(3,1,1)]
    (fun row => row∈savedRows_1232) savedEdges_1232
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_1227 := savedCover_1227 row hRow
    have hLift : prependEndpoint 3 row∈savedRows_1227.map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈(savedRows_1227.map (prependEndpoint 3)) ++ (savedRows_1231.map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_1231 := savedCover_1231 row hRow
    have hLift : prependEndpoint 3 row∈savedRows_1231.map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈(savedRows_1227.map (prependEndpoint 3)) ++ (savedRows_1231.map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inr (hLift))

def savedRows_1233 : List EndpointRow := []

theorem savedEdges_1233 :
    prefixPortTransitions 2 [] 0 0 1 0 3=[] := by
  decide

theorem savedCover_1233 :
    PlainNodeCoverage [2,10,1,0] [] 0 0 1 0 3 savedRows_1233 := by
  apply prefix_cons_cover_of_edges 2 [10,1,0] []
    0 0 1 0 3 []
    (fun row => row∈savedRows_1233) savedEdges_1233
  intro edge hEdge
  cases hEdge

def savedRows_1234 : List EndpointRow := []

theorem savedEdges_1234 :
    prefixPortTransitions 2 [] 0 0 1 1 4=[] := by
  decide

theorem savedCover_1234 :
    PlainNodeCoverage [2,10,1,0] [] 0 0 1 1 4 savedRows_1234 := by
  apply prefix_cons_cover_of_edges 2 [10,1,0] []
    0 0 1 1 4 []
    (fun row => row∈savedRows_1234) savedEdges_1234
  intro edge hEdge
  cases hEdge

def savedRows_1235 : List EndpointRow := (savedRows_1233.map (prependEndpoint 1)) ++ (savedRows_1234.map (prependEndpoint 1))

theorem savedEdges_1235 :
    prefixPortTransitions 10 [] 0 1 0 0 6=[(1,1,0),(1,1,1)] := by
  decide

theorem savedCover_1235 :
    PlainNodeCoverage [10,2,10,1,0] [] 0 1 0 0 6 savedRows_1235 := by
  apply prefix_cons_cover_of_edges 10 [2,10,1,0] []
    0 1 0 0 6 [(1,1,0),(1,1,1)]
    (fun row => row∈savedRows_1235) savedEdges_1235
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_1233 := savedCover_1233 row hRow
    have hLift : prependEndpoint 1 row∈savedRows_1233.map (prependEndpoint 1) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 1 row∈(savedRows_1233.map (prependEndpoint 1)) ++ (savedRows_1234.map (prependEndpoint 1))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_1234 := savedCover_1234 row hRow
    have hLift : prependEndpoint 1 row∈savedRows_1234.map (prependEndpoint 1) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 1 row∈(savedRows_1233.map (prependEndpoint 1)) ++ (savedRows_1234.map (prependEndpoint 1))
    exact List.mem_append.mpr (Or.inr (hLift))

def savedRows_276 : List EndpointRow := []

theorem savedEdges_276 :
    prefixPortTransitions 0 [] 0 0 0 0 1=[] := by
  decide

theorem savedCover_276 :
    PlainNodeCoverage [0] [] 0 0 0 0 1 savedRows_276 := by
  apply prefix_cons_cover_of_edges 0 [] []
    0 0 0 0 1 []
    (fun row => row∈savedRows_276) savedEdges_276
  intro edge hEdge
  cases hEdge

def savedRows_277 : List EndpointRow := []

theorem savedEdges_277 :
    prefixPortTransitions 0 [] 0 0 0 1 2=[] := by
  decide

theorem savedCover_277 :
    PlainNodeCoverage [0] [] 0 0 0 1 2 savedRows_277 := by
  apply prefix_cons_cover_of_edges 0 [] []
    0 0 0 1 2 []
    (fun row => row∈savedRows_277) savedEdges_277
  intro edge hEdge
  cases hEdge

def savedRows_278 : List EndpointRow := (savedRows_276.map (prependEndpoint 0)) ++ (savedRows_277.map (prependEndpoint 0))

theorem savedEdges_278 :
    prefixPortTransitions 1 [] 1 0 0 0 0=[(0,0,0),(0,0,1)] := by
  decide

theorem savedCover_278 :
    PlainNodeCoverage [1,0] [] 1 0 0 0 0 savedRows_278 := by
  apply prefix_cons_cover_of_edges 1 [0] []
    1 0 0 0 0 [(0,0,0),(0,0,1)]
    (fun row => row∈savedRows_278) savedEdges_278
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_276 := savedCover_276 row hRow
    have hLift : prependEndpoint 0 row∈savedRows_276.map (prependEndpoint 0) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 0 row∈(savedRows_276.map (prependEndpoint 0)) ++ (savedRows_277.map (prependEndpoint 0))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_277 := savedCover_277 row hRow
    have hLift : prependEndpoint 0 row∈savedRows_277.map (prependEndpoint 0) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 0 row∈(savedRows_276.map (prependEndpoint 0)) ++ (savedRows_277.map (prependEndpoint 0))
    exact List.mem_append.mpr (Or.inr (hLift))

def savedRows_155 : List EndpointRow := [([],1,0)]

theorem savedCover_155 :
    PlainNodeCoverage [] [] 1 1 1 0 9 savedRows_155 := by
  apply plain_node_nil [] 1 1 1 0 9 savedRows_155
  change ([],1,0)∈[([],1,0)]
  exact List.mem_cons.mpr (Or.inl rfl)

def savedRows_156 : List EndpointRow := (savedRows_151.map (prependEndpoint 9)) ++ (savedRows_155.map (prependEndpoint 14))

theorem savedEdges_156 :
    prefixPortTransitions 0 [] 0 1 1 0 0=[(9,1,0),(14,1,0)] := by
  decide

theorem savedCover_156 :
    PlainNodeCoverage [0] [] 0 1 1 0 0 savedRows_156 := by
  apply prefix_cons_cover_of_edges 0 [] []
    0 1 1 0 0 [(9,1,0),(14,1,0)]
    (fun row => row∈savedRows_156) savedEdges_156
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_151 := savedCover_151 row hRow
    have hLift : prependEndpoint 9 row∈savedRows_151.map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈(savedRows_151.map (prependEndpoint 9)) ++ (savedRows_155.map (prependEndpoint 14))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_155 := savedCover_155 row hRow
    have hLift : prependEndpoint 14 row∈savedRows_155.map (prependEndpoint 14) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 14 row∈(savedRows_151.map (prependEndpoint 9)) ++ (savedRows_155.map (prependEndpoint 14))
    exact List.mem_append.mpr (Or.inr (hLift))

def savedRows_157 : List EndpointRow := []

theorem savedEdges_157 :
    prefixPortTransitions 0 [] 0 1 1 1 1=[] := by
  decide

theorem savedCover_157 :
    PlainNodeCoverage [0] [] 0 1 1 1 1 savedRows_157 := by
  apply prefix_cons_cover_of_edges 0 [] []
    0 1 1 1 1 []
    (fun row => row∈savedRows_157) savedEdges_157
  intro edge hEdge
  cases hEdge

def savedRows_279 : List EndpointRow := (savedRows_156.map (prependEndpoint 4)) ++ (savedRows_157.map (prependEndpoint 4))

theorem savedEdges_279 :
    prefixPortTransitions 1 [] 1 0 0 1 1=[(4,1,0),(4,1,1)] := by
  decide

theorem savedCover_279 :
    PlainNodeCoverage [1,0] [] 1 0 0 1 1 savedRows_279 := by
  apply prefix_cons_cover_of_edges 1 [0] []
    1 0 0 1 1 [(4,1,0),(4,1,1)]
    (fun row => row∈savedRows_279) savedEdges_279
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_156 := savedCover_156 row hRow
    have hLift : prependEndpoint 4 row∈savedRows_156.map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈(savedRows_156.map (prependEndpoint 4)) ++ (savedRows_157.map (prependEndpoint 4))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_157 := savedCover_157 row hRow
    have hLift : prependEndpoint 4 row∈savedRows_157.map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈(savedRows_156.map (prependEndpoint 4)) ++ (savedRows_157.map (prependEndpoint 4))
    exact List.mem_append.mpr (Or.inr (hLift))

def savedRows_1236 : List EndpointRow := (savedRows_278.map (prependEndpoint 10)) ++ (savedRows_279.map (prependEndpoint 10))

theorem savedEdges_1236 :
    prefixPortTransitions 10 [] 0 1 1 0 9=[(10,0,0),(10,0,1)] := by
  decide

theorem savedCover_1236 :
    PlainNodeCoverage [10,1,0] [] 0 1 1 0 9 savedRows_1236 := by
  apply prefix_cons_cover_of_edges 10 [1,0] []
    0 1 1 0 9 [(10,0,0),(10,0,1)]
    (fun row => row∈savedRows_1236) savedEdges_1236
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_278 := savedCover_278 row hRow
    have hLift : prependEndpoint 10 row∈savedRows_278.map (prependEndpoint 10) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 10 row∈(savedRows_278.map (prependEndpoint 10)) ++ (savedRows_279.map (prependEndpoint 10))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_279 := savedCover_279 row hRow
    have hLift : prependEndpoint 10 row∈savedRows_279.map (prependEndpoint 10) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 10 row∈(savedRows_278.map (prependEndpoint 10)) ++ (savedRows_279.map (prependEndpoint 10))
    exact List.mem_append.mpr (Or.inr (hLift))

def savedRows_1237 : List EndpointRow := (savedRows_1236.map (prependEndpoint 4))

theorem savedEdges_1237 :
    prefixPortTransitions 2 [] 0 1 0 0 2=[(4,1,0)] := by
  decide

theorem savedCover_1237 :
    PlainNodeCoverage [2,10,1,0] [] 0 1 0 0 2 savedRows_1237 := by
  apply prefix_cons_cover_of_edges 2 [10,1,0] []
    0 1 0 0 2 [(4,1,0)]
    (fun row => row∈savedRows_1237) savedEdges_1237
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · intro row hRow
    have hChild : row∈savedRows_1236 := savedCover_1236 row hRow
    have hLift : prependEndpoint 4 row∈savedRows_1236.map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈(savedRows_1236.map (prependEndpoint 4))
    exact hLift

def savedRows_1238 : List EndpointRow := []

theorem savedEdges_1238 :
    prefixPortTransitions 2 [] 0 1 0 1 3=[] := by
  decide

theorem savedCover_1238 :
    PlainNodeCoverage [2,10,1,0] [] 0 1 0 1 3 savedRows_1238 := by
  apply prefix_cons_cover_of_edges 2 [10,1,0] []
    0 1 0 1 3 []
    (fun row => row∈savedRows_1238) savedEdges_1238
  intro edge hEdge
  cases hEdge

def savedRows_1239 : List EndpointRow := (savedRows_1237.map (prependEndpoint 6)) ++ (savedRows_1238.map (prependEndpoint 6))

theorem savedEdges_1239 :
    prefixPortTransitions 10 [] 0 1 0 1 7=[(6,0,0),(6,0,1)] := by
  decide

theorem savedCover_1239 :
    PlainNodeCoverage [10,2,10,1,0] [] 0 1 0 1 7 savedRows_1239 := by
  apply prefix_cons_cover_of_edges 10 [2,10,1,0] []
    0 1 0 1 7 [(6,0,0),(6,0,1)]
    (fun row => row∈savedRows_1239) savedEdges_1239
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_1237 := savedCover_1237 row hRow
    have hLift : prependEndpoint 6 row∈savedRows_1237.map (prependEndpoint 6) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 6 row∈(savedRows_1237.map (prependEndpoint 6)) ++ (savedRows_1238.map (prependEndpoint 6))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_1238 := savedCover_1238 row hRow
    have hLift : prependEndpoint 6 row∈savedRows_1238.map (prependEndpoint 6) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 6 row∈(savedRows_1237.map (prependEndpoint 6)) ++ (savedRows_1238.map (prependEndpoint 6))
    exact List.mem_append.mpr (Or.inr (hLift))

def savedRows_1240 : List EndpointRow := (savedRows_1235.map (prependEndpoint 8)) ++ (savedRows_1239.map (prependEndpoint 8))

theorem savedEdges_1240 :
    prefixPortTransitions 16 [] 0 1 0 1 9=[(8,0,0),(8,0,1)] := by
  decide

theorem savedCover_1240 :
    PlainNodeCoverage [16,10,2,10,1,0] [] 0 1 0 1 9 savedRows_1240 := by
  apply prefix_cons_cover_of_edges 16 [10,2,10,1,0] []
    0 1 0 1 9 [(8,0,0),(8,0,1)]
    (fun row => row∈savedRows_1240) savedEdges_1240
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_1235 := savedCover_1235 row hRow
    have hLift : prependEndpoint 8 row∈savedRows_1235.map (prependEndpoint 8) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 8 row∈(savedRows_1235.map (prependEndpoint 8)) ++ (savedRows_1239.map (prependEndpoint 8))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_1239 := savedCover_1239 row hRow
    have hLift : prependEndpoint 8 row∈savedRows_1239.map (prependEndpoint 8) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 8 row∈(savedRows_1235.map (prependEndpoint 8)) ++ (savedRows_1239.map (prependEndpoint 8))
    exact List.mem_append.mpr (Or.inr (hLift))

def savedRows_1241 : List EndpointRow := (savedRows_1232.map (prependEndpoint 9)) ++ (savedRows_1240.map (prependEndpoint 9))

theorem savedEdges_1241 :
    prefixPortTransitions 15 [] 0 0 0 1 7=[(9,0,0),(9,0,1)] := by
  decide

theorem savedCover_1241 :
    PlainNodeCoverage [15,16,10,2,10,1,0] [] 0 0 0 1 7 savedRows_1241 := by
  apply prefix_cons_cover_of_edges 15 [16,10,2,10,1,0] []
    0 0 0 1 7 [(9,0,0),(9,0,1)]
    (fun row => row∈savedRows_1241) savedEdges_1241
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_1232 := savedCover_1232 row hRow
    have hLift : prependEndpoint 9 row∈savedRows_1232.map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈(savedRows_1232.map (prependEndpoint 9)) ++ (savedRows_1240.map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_1240 := savedCover_1240 row hRow
    have hLift : prependEndpoint 9 row∈savedRows_1240.map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈(savedRows_1232.map (prependEndpoint 9)) ++ (savedRows_1240.map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inr (hLift))

def savedRows_1242 : List EndpointRow := (savedRows_1224.map (prependEndpoint 3)) ++ (savedRows_1241.map (prependEndpoint 3))

theorem savedEdges_1242 :
    prefixPortTransitions 10 [] 0 0 0 0 4=[(3,0,0),(3,0,1)] := by
  decide

theorem savedCover_1242 :
    PlainNodeCoverage [10,15,16,10,2,10,1,0] [] 0 0 0 0 4 savedRows_1242 := by
  apply prefix_cons_cover_of_edges 10 [15,16,10,2,10,1,0] []
    0 0 0 0 4 [(3,0,0),(3,0,1)]
    (fun row => row∈savedRows_1242) savedEdges_1242
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_1224 := savedCover_1224 row hRow
    have hLift : prependEndpoint 3 row∈savedRows_1224.map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈(savedRows_1224.map (prependEndpoint 3)) ++ (savedRows_1241.map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_1241 := savedCover_1241 row hRow
    have hLift : prependEndpoint 3 row∈savedRows_1241.map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈(savedRows_1224.map (prependEndpoint 3)) ++ (savedRows_1241.map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inr (hLift))

def savedRows_1243 : List EndpointRow := []

theorem savedEdges_1243 :
    prefixPortTransitions 15 [] 0 1 1 0 5=[] := by
  decide

theorem savedCover_1243 :
    PlainNodeCoverage [15,16,10,2,10,1,0] [] 0 1 1 0 5 savedRows_1243 := by
  apply prefix_cons_cover_of_edges 15 [16,10,2,10,1,0] []
    0 1 1 0 5 []
    (fun row => row∈savedRows_1243) savedEdges_1243
  intro edge hEdge
  cases hEdge

def savedRows_1244 : List EndpointRow := []

theorem savedEdges_1244 :
    prefixPortTransitions 15 [] 0 1 1 1 6=[] := by
  decide

theorem savedCover_1244 :
    PlainNodeCoverage [15,16,10,2,10,1,0] [] 0 1 1 1 6 savedRows_1244 := by
  apply prefix_cons_cover_of_edges 15 [16,10,2,10,1,0] []
    0 1 1 1 6 []
    (fun row => row∈savedRows_1244) savedEdges_1244
  intro edge hEdge
  cases hEdge

def savedRows_1245 : List EndpointRow := (savedRows_1243.map (prependEndpoint 7)) ++ (savedRows_1244.map (prependEndpoint 7))

theorem savedEdges_1245 :
    prefixPortTransitions 10 [] 0 0 0 1 5=[(7,1,0),(7,1,1)] := by
  decide

theorem savedCover_1245 :
    PlainNodeCoverage [10,15,16,10,2,10,1,0] [] 0 0 0 1 5 savedRows_1245 := by
  apply prefix_cons_cover_of_edges 10 [15,16,10,2,10,1,0] []
    0 0 0 1 5 [(7,1,0),(7,1,1)]
    (fun row => row∈savedRows_1245) savedEdges_1245
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_1243 := savedCover_1243 row hRow
    have hLift : prependEndpoint 7 row∈savedRows_1243.map (prependEndpoint 7) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 7 row∈(savedRows_1243.map (prependEndpoint 7)) ++ (savedRows_1244.map (prependEndpoint 7))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_1244 := savedCover_1244 row hRow
    have hLift : prependEndpoint 7 row∈savedRows_1244.map (prependEndpoint 7) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 7 row∈(savedRows_1243.map (prependEndpoint 7)) ++ (savedRows_1244.map (prependEndpoint 7))
    exact List.mem_append.mpr (Or.inr (hLift))

def savedRows_1246 : List EndpointRow := (savedRows_1242.map (prependEndpoint 2)) ++ (savedRows_1245.map (prependEndpoint 2))

theorem savedEdges_1246 :
    prefixPortTransitions 12 [] 0 0 0 0 8=[(2,0,0),(2,0,1)] := by
  decide

theorem savedCover_1246 :
    PlainNodeCoverage [12,10,15,16,10,2,10,1,0] [] 0 0 0 0 8 savedRows_1246 := by
  apply prefix_cons_cover_of_edges 12 [10,15,16,10,2,10,1,0] []
    0 0 0 0 8 [(2,0,0),(2,0,1)]
    (fun row => row∈savedRows_1246) savedEdges_1246
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_1242 := savedCover_1242 row hRow
    have hLift : prependEndpoint 2 row∈savedRows_1242.map (prependEndpoint 2) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 2 row∈(savedRows_1242.map (prependEndpoint 2)) ++ (savedRows_1245.map (prependEndpoint 2))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_1245 := savedCover_1245 row hRow
    have hLift : prependEndpoint 2 row∈savedRows_1245.map (prependEndpoint 2) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 2 row∈(savedRows_1242.map (prependEndpoint 2)) ++ (savedRows_1245.map (prependEndpoint 2))
    exact List.mem_append.mpr (Or.inr (hLift))

def savedRows_1247 : List EndpointRow := (savedRows_1227.map (prependEndpoint 3)) ++ (savedRows_1231.map (prependEndpoint 3))

theorem savedEdges_1247 :
    prefixPortTransitions 16 [] 0 0 0 0 9=[(3,1,0),(3,1,1)] := by
  decide

theorem savedCover_1247 :
    PlainNodeCoverage [16,10,2,10,1,0] [] 0 0 0 0 9 savedRows_1247 := by
  apply prefix_cons_cover_of_edges 16 [10,2,10,1,0] []
    0 0 0 0 9 [(3,1,0),(3,1,1)]
    (fun row => row∈savedRows_1247) savedEdges_1247
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_1227 := savedCover_1227 row hRow
    have hLift : prependEndpoint 3 row∈savedRows_1227.map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈(savedRows_1227.map (prependEndpoint 3)) ++ (savedRows_1231.map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_1231 := savedCover_1231 row hRow
    have hLift : prependEndpoint 3 row∈savedRows_1231.map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈(savedRows_1227.map (prependEndpoint 3)) ++ (savedRows_1231.map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inr (hLift))

def savedRows_1248 : List EndpointRow := (savedRows_1233.map (prependEndpoint 1)) ++ (savedRows_1234.map (prependEndpoint 1))

theorem savedEdges_1248 :
    prefixPortTransitions 10 [] 0 0 0 0 7=[(1,1,0),(1,1,1)] := by
  decide

theorem savedCover_1248 :
    PlainNodeCoverage [10,2,10,1,0] [] 0 0 0 0 7 savedRows_1248 := by
  apply prefix_cons_cover_of_edges 10 [2,10,1,0] []
    0 0 0 0 7 [(1,1,0),(1,1,1)]
    (fun row => row∈savedRows_1248) savedEdges_1248
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_1233 := savedCover_1233 row hRow
    have hLift : prependEndpoint 1 row∈savedRows_1233.map (prependEndpoint 1) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 1 row∈(savedRows_1233.map (prependEndpoint 1)) ++ (savedRows_1234.map (prependEndpoint 1))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_1234 := savedCover_1234 row hRow
    have hLift : prependEndpoint 1 row∈savedRows_1234.map (prependEndpoint 1) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 1 row∈(savedRows_1233.map (prependEndpoint 1)) ++ (savedRows_1234.map (prependEndpoint 1))
    exact List.mem_append.mpr (Or.inr (hLift))

def savedRows_1249 : List EndpointRow := (savedRows_1237.map (prependEndpoint 6)) ++ (savedRows_1238.map (prependEndpoint 6))

theorem savedEdges_1249 :
    prefixPortTransitions 10 [] 0 0 0 1 8=[(6,0,0),(6,0,1)] := by
  decide

theorem savedCover_1249 :
    PlainNodeCoverage [10,2,10,1,0] [] 0 0 0 1 8 savedRows_1249 := by
  apply prefix_cons_cover_of_edges 10 [2,10,1,0] []
    0 0 0 1 8 [(6,0,0),(6,0,1)]
    (fun row => row∈savedRows_1249) savedEdges_1249
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_1237 := savedCover_1237 row hRow
    have hLift : prependEndpoint 6 row∈savedRows_1237.map (prependEndpoint 6) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 6 row∈(savedRows_1237.map (prependEndpoint 6)) ++ (savedRows_1238.map (prependEndpoint 6))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_1238 := savedCover_1238 row hRow
    have hLift : prependEndpoint 6 row∈savedRows_1238.map (prependEndpoint 6) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 6 row∈(savedRows_1237.map (prependEndpoint 6)) ++ (savedRows_1238.map (prependEndpoint 6))
    exact List.mem_append.mpr (Or.inr (hLift))

def savedRows_1250 : List EndpointRow := (savedRows_1248.map (prependEndpoint 3)) ++ (savedRows_1249.map (prependEndpoint 3))

theorem savedEdges_1250 :
    prefixPortTransitions 16 [] 1 0 0 0 9=[(3,0,0),(3,0,1)] := by
  decide

theorem savedCover_1250 :
    PlainNodeCoverage [16,10,2,10,1,0] [] 1 0 0 0 9 savedRows_1250 := by
  apply prefix_cons_cover_of_edges 16 [10,2,10,1,0] []
    1 0 0 0 9 [(3,0,0),(3,0,1)]
    (fun row => row∈savedRows_1250) savedEdges_1250
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_1248 := savedCover_1248 row hRow
    have hLift : prependEndpoint 3 row∈savedRows_1248.map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈(savedRows_1248.map (prependEndpoint 3)) ++ (savedRows_1249.map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_1249 := savedCover_1249 row hRow
    have hLift : prependEndpoint 3 row∈savedRows_1249.map (prependEndpoint 3) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 3 row∈(savedRows_1248.map (prependEndpoint 3)) ++ (savedRows_1249.map (prependEndpoint 3))
    exact List.mem_append.mpr (Or.inr (hLift))

def savedRows_1251 : List EndpointRow := (savedRows_1247.map (prependEndpoint 4)) ++ (savedRows_1250.map (prependEndpoint 9))

theorem savedEdges_1251 :
    prefixPortTransitions 15 [] 1 0 0 0 6=[(4,0,0),(9,0,0)] := by
  decide

theorem savedCover_1251 :
    PlainNodeCoverage [15,16,10,2,10,1,0] [] 1 0 0 0 6 savedRows_1251 := by
  apply prefix_cons_cover_of_edges 15 [16,10,2,10,1,0] []
    1 0 0 0 6 [(4,0,0),(9,0,0)]
    (fun row => row∈savedRows_1251) savedEdges_1251
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_1247 := savedCover_1247 row hRow
    have hLift : prependEndpoint 4 row∈savedRows_1247.map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈(savedRows_1247.map (prependEndpoint 4)) ++ (savedRows_1250.map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_1250 := savedCover_1250 row hRow
    have hLift : prependEndpoint 9 row∈savedRows_1250.map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈(savedRows_1247.map (prependEndpoint 4)) ++ (savedRows_1250.map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inr (hLift))

def savedRows_1252 : List EndpointRow := (savedRows_1218.map (prependEndpoint 13)) ++ (savedRows_1222.map (prependEndpoint 13))

theorem savedEdges_1252 :
    prefixPortTransitions 16 [] 0 1 1 0 8=[(13,1,0),(13,1,1)] := by
  decide

theorem savedCover_1252 :
    PlainNodeCoverage [16,10,2,10,1,0] [] 0 1 1 0 8 savedRows_1252 := by
  apply prefix_cons_cover_of_edges 16 [10,2,10,1,0] []
    0 1 1 0 8 [(13,1,0),(13,1,1)]
    (fun row => row∈savedRows_1252) savedEdges_1252
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_1218 := savedCover_1218 row hRow
    have hLift : prependEndpoint 13 row∈savedRows_1218.map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈(savedRows_1218.map (prependEndpoint 13)) ++ (savedRows_1222.map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_1222 := savedCover_1222 row hRow
    have hLift : prependEndpoint 13 row∈savedRows_1222.map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈(savedRows_1218.map (prependEndpoint 13)) ++ (savedRows_1222.map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inr (hLift))

def savedRows_1253 : List EndpointRow := []

theorem savedEdges_1253 :
    prefixPortTransitions 2 [] 0 0 0 0 3=[] := by
  decide

theorem savedCover_1253 :
    PlainNodeCoverage [2,10,1,0] [] 0 0 0 0 3 savedRows_1253 := by
  apply prefix_cons_cover_of_edges 2 [10,1,0] []
    0 0 0 0 3 []
    (fun row => row∈savedRows_1253) savedEdges_1253
  intro edge hEdge
  cases hEdge

def savedRows_1254 : List EndpointRow := []

theorem savedEdges_1254 :
    prefixPortTransitions 2 [] 0 0 0 1 4=[] := by
  decide

theorem savedCover_1254 :
    PlainNodeCoverage [2,10,1,0] [] 0 0 0 1 4 savedRows_1254 := by
  apply prefix_cons_cover_of_edges 2 [10,1,0] []
    0 0 0 1 4 []
    (fun row => row∈savedRows_1254) savedEdges_1254
  intro edge hEdge
  cases hEdge

def savedRows_1255 : List EndpointRow := (savedRows_1253.map (prependEndpoint 1)) ++ (savedRows_1254.map (prependEndpoint 1))

theorem savedEdges_1255 :
    prefixPortTransitions 10 [] 1 1 0 0 6=[(1,0,0),(1,0,1)] := by
  decide

theorem savedCover_1255 :
    PlainNodeCoverage [10,2,10,1,0] [] 1 1 0 0 6 savedRows_1255 := by
  apply prefix_cons_cover_of_edges 10 [2,10,1,0] []
    1 1 0 0 6 [(1,0,0),(1,0,1)]
    (fun row => row∈savedRows_1255) savedEdges_1255
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_1253 := savedCover_1253 row hRow
    have hLift : prependEndpoint 1 row∈savedRows_1253.map (prependEndpoint 1) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 1 row∈(savedRows_1253.map (prependEndpoint 1)) ++ (savedRows_1254.map (prependEndpoint 1))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_1254 := savedCover_1254 row hRow
    have hLift : prependEndpoint 1 row∈savedRows_1254.map (prependEndpoint 1) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 1 row∈(savedRows_1253.map (prependEndpoint 1)) ++ (savedRows_1254.map (prependEndpoint 1))
    exact List.mem_append.mpr (Or.inr (hLift))

def savedRows_282 : List EndpointRow := []

theorem savedEdges_282 :
    prefixPortTransitions 0 [] 1 0 0 0 1=[] := by
  decide

theorem savedCover_282 :
    PlainNodeCoverage [0] [] 1 0 0 0 1 savedRows_282 := by
  apply prefix_cons_cover_of_edges 0 [] []
    1 0 0 0 1 []
    (fun row => row∈savedRows_282) savedEdges_282
  intro edge hEdge
  cases hEdge

def savedRows_283 : List EndpointRow := []

theorem savedEdges_283 :
    prefixPortTransitions 0 [] 1 0 0 1 2=[] := by
  decide

theorem savedCover_283 :
    PlainNodeCoverage [0] [] 1 0 0 1 2 savedRows_283 := by
  apply prefix_cons_cover_of_edges 0 [] []
    1 0 0 1 2 []
    (fun row => row∈savedRows_283) savedEdges_283
  intro edge hEdge
  cases hEdge

def savedRows_284 : List EndpointRow := (savedRows_282.map (prependEndpoint 10)) ++ (savedRows_283.map (prependEndpoint 10))

theorem savedEdges_284 :
    prefixPortTransitions 1 [] 1 0 1 0 0=[(10,0,0),(10,0,1)] := by
  decide

theorem savedCover_284 :
    PlainNodeCoverage [1,0] [] 1 0 1 0 0 savedRows_284 := by
  apply prefix_cons_cover_of_edges 1 [0] []
    1 0 1 0 0 [(10,0,0),(10,0,1)]
    (fun row => row∈savedRows_284) savedEdges_284
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_282 := savedCover_282 row hRow
    have hLift : prependEndpoint 10 row∈savedRows_282.map (prependEndpoint 10) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 10 row∈(savedRows_282.map (prependEndpoint 10)) ++ (savedRows_283.map (prependEndpoint 10))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_283 := savedCover_283 row hRow
    have hLift : prependEndpoint 10 row∈savedRows_283.map (prependEndpoint 10) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 10 row∈(savedRows_282.map (prependEndpoint 10)) ++ (savedRows_283.map (prependEndpoint 10))
    exact List.mem_append.mpr (Or.inr (hLift))

def savedRows_147 : List EndpointRow := [([],0,0)]

theorem savedCover_147 :
    PlainNodeCoverage [] [] 1 1 0 0 9 savedRows_147 := by
  apply plain_node_nil [] 1 1 0 0 9 savedRows_147
  change ([],0,0)∈[([],0,0)]
  exact List.mem_cons.mpr (Or.inl rfl)

def savedRows_159 : List EndpointRow := (savedRows_147.map (prependEndpoint 14))

theorem savedEdges_159 :
    prefixPortTransitions 0 [] 1 1 1 0 0=[(14,0,0)] := by
  decide

theorem savedCover_159 :
    PlainNodeCoverage [0] [] 1 1 1 0 0 savedRows_159 := by
  apply prefix_cons_cover_of_edges 0 [] []
    1 1 1 0 0 [(14,0,0)]
    (fun row => row∈savedRows_159) savedEdges_159
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · intro row hRow
    have hChild : row∈savedRows_147 := savedCover_147 row hRow
    have hLift : prependEndpoint 14 row∈savedRows_147.map (prependEndpoint 14) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 14 row∈(savedRows_147.map (prependEndpoint 14))
    exact hLift

def savedRows_160 : List EndpointRow := []

theorem savedEdges_160 :
    prefixPortTransitions 0 [] 1 1 1 1 1=[] := by
  decide

theorem savedCover_160 :
    PlainNodeCoverage [0] [] 1 1 1 1 1 savedRows_160 := by
  apply prefix_cons_cover_of_edges 0 [] []
    1 1 1 1 1 []
    (fun row => row∈savedRows_160) savedEdges_160
  intro edge hEdge
  cases hEdge

def savedRows_285 : List EndpointRow := (savedRows_159.map (prependEndpoint 14)) ++ (savedRows_160.map (prependEndpoint 14))

theorem savedEdges_285 :
    prefixPortTransitions 1 [] 1 0 1 1 1=[(14,1,0),(14,1,1)] := by
  decide

theorem savedCover_285 :
    PlainNodeCoverage [1,0] [] 1 0 1 1 1 savedRows_285 := by
  apply prefix_cons_cover_of_edges 1 [0] []
    1 0 1 1 1 [(14,1,0),(14,1,1)]
    (fun row => row∈savedRows_285) savedEdges_285
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_159 := savedCover_159 row hRow
    have hLift : prependEndpoint 14 row∈savedRows_159.map (prependEndpoint 14) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 14 row∈(savedRows_159.map (prependEndpoint 14)) ++ (savedRows_160.map (prependEndpoint 14))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_160 := savedCover_160 row hRow
    have hLift : prependEndpoint 14 row∈savedRows_160.map (prependEndpoint 14) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 14 row∈(savedRows_159.map (prependEndpoint 14)) ++ (savedRows_160.map (prependEndpoint 14))
    exact List.mem_append.mpr (Or.inr (hLift))

def savedRows_1256 : List EndpointRow := (savedRows_284.map (prependEndpoint 9)) ++ (savedRows_285.map (prependEndpoint 9))

theorem savedEdges_1256 :
    prefixPortTransitions 10 [] 1 1 1 0 9=[(9,1,0),(9,1,1)] := by
  decide

theorem savedCover_1256 :
    PlainNodeCoverage [10,1,0] [] 1 1 1 0 9 savedRows_1256 := by
  apply prefix_cons_cover_of_edges 10 [1,0] []
    1 1 1 0 9 [(9,1,0),(9,1,1)]
    (fun row => row∈savedRows_1256) savedEdges_1256
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_284 := savedCover_284 row hRow
    have hLift : prependEndpoint 9 row∈savedRows_284.map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈(savedRows_284.map (prependEndpoint 9)) ++ (savedRows_285.map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_285 := savedCover_285 row hRow
    have hLift : prependEndpoint 9 row∈savedRows_285.map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈(savedRows_284.map (prependEndpoint 9)) ++ (savedRows_285.map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inr (hLift))

def savedRows_1257 : List EndpointRow := (savedRows_1236.map (prependEndpoint 9)) ++ (savedRows_1256.map (prependEndpoint 14))

theorem savedEdges_1257 :
    prefixPortTransitions 2 [] 0 1 1 0 2=[(9,1,0),(14,1,0)] := by
  decide

theorem savedCover_1257 :
    PlainNodeCoverage [2,10,1,0] [] 0 1 1 0 2 savedRows_1257 := by
  apply prefix_cons_cover_of_edges 2 [10,1,0] []
    0 1 1 0 2 [(9,1,0),(14,1,0)]
    (fun row => row∈savedRows_1257) savedEdges_1257
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_1236 := savedCover_1236 row hRow
    have hLift : prependEndpoint 9 row∈savedRows_1236.map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈(savedRows_1236.map (prependEndpoint 9)) ++ (savedRows_1256.map (prependEndpoint 14))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_1256 := savedCover_1256 row hRow
    have hLift : prependEndpoint 14 row∈savedRows_1256.map (prependEndpoint 14) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 14 row∈(savedRows_1236.map (prependEndpoint 9)) ++ (savedRows_1256.map (prependEndpoint 14))
    exact List.mem_append.mpr (Or.inr (hLift))

def savedRows_1258 : List EndpointRow := []

theorem savedEdges_1258 :
    prefixPortTransitions 2 [] 0 1 1 1 3=[] := by
  decide

theorem savedCover_1258 :
    PlainNodeCoverage [2,10,1,0] [] 0 1 1 1 3 savedRows_1258 := by
  apply prefix_cons_cover_of_edges 2 [10,1,0] []
    0 1 1 1 3 []
    (fun row => row∈savedRows_1258) savedEdges_1258
  intro edge hEdge
  cases hEdge

def savedRows_1259 : List EndpointRow := (savedRows_1257.map (prependEndpoint 5)) ++ (savedRows_1258.map (prependEndpoint 5))

theorem savedEdges_1259 :
    prefixPortTransitions 10 [] 1 1 0 1 7=[(5,1,0),(5,1,1)] := by
  decide

theorem savedCover_1259 :
    PlainNodeCoverage [10,2,10,1,0] [] 1 1 0 1 7 savedRows_1259 := by
  apply prefix_cons_cover_of_edges 10 [2,10,1,0] []
    1 1 0 1 7 [(5,1,0),(5,1,1)]
    (fun row => row∈savedRows_1259) savedEdges_1259
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_1257 := savedCover_1257 row hRow
    have hLift : prependEndpoint 5 row∈savedRows_1257.map (prependEndpoint 5) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 5 row∈(savedRows_1257.map (prependEndpoint 5)) ++ (savedRows_1258.map (prependEndpoint 5))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_1258 := savedCover_1258 row hRow
    have hLift : prependEndpoint 5 row∈savedRows_1258.map (prependEndpoint 5) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 5 row∈(savedRows_1257.map (prependEndpoint 5)) ++ (savedRows_1258.map (prependEndpoint 5))
    exact List.mem_append.mpr (Or.inr (hLift))

def savedRows_1260 : List EndpointRow := (savedRows_1255.map (prependEndpoint 18)) ++ (savedRows_1259.map (prependEndpoint 18))

theorem savedEdges_1260 :
    prefixPortTransitions 16 [] 0 1 1 1 9=[(18,0,0),(18,0,1)] := by
  decide

theorem savedCover_1260 :
    PlainNodeCoverage [16,10,2,10,1,0] [] 0 1 1 1 9 savedRows_1260 := by
  apply prefix_cons_cover_of_edges 16 [10,2,10,1,0] []
    0 1 1 1 9 [(18,0,0),(18,0,1)]
    (fun row => row∈savedRows_1260) savedEdges_1260
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_1255 := savedCover_1255 row hRow
    have hLift : prependEndpoint 18 row∈savedRows_1255.map (prependEndpoint 18) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 18 row∈(savedRows_1255.map (prependEndpoint 18)) ++ (savedRows_1259.map (prependEndpoint 18))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_1259 := savedCover_1259 row hRow
    have hLift : prependEndpoint 18 row∈savedRows_1259.map (prependEndpoint 18) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 18 row∈(savedRows_1255.map (prependEndpoint 18)) ++ (savedRows_1259.map (prependEndpoint 18))
    exact List.mem_append.mpr (Or.inr (hLift))

def savedRows_1261 : List EndpointRow := (savedRows_1252.map (prependEndpoint 8)) ++ (savedRows_1260.map (prependEndpoint 8))

theorem savedEdges_1261 :
    prefixPortTransitions 15 [] 1 0 0 1 7=[(8,1,0),(8,1,1)] := by
  decide

theorem savedCover_1261 :
    PlainNodeCoverage [15,16,10,2,10,1,0] [] 1 0 0 1 7 savedRows_1261 := by
  apply prefix_cons_cover_of_edges 15 [16,10,2,10,1,0] []
    1 0 0 1 7 [(8,1,0),(8,1,1)]
    (fun row => row∈savedRows_1261) savedEdges_1261
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_1252 := savedCover_1252 row hRow
    have hLift : prependEndpoint 8 row∈savedRows_1252.map (prependEndpoint 8) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 8 row∈(savedRows_1252.map (prependEndpoint 8)) ++ (savedRows_1260.map (prependEndpoint 8))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_1260 := savedCover_1260 row hRow
    have hLift : prependEndpoint 8 row∈savedRows_1260.map (prependEndpoint 8) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 8 row∈(savedRows_1252.map (prependEndpoint 8)) ++ (savedRows_1260.map (prependEndpoint 8))
    exact List.mem_append.mpr (Or.inr (hLift))

def savedRows_1262 : List EndpointRow := (savedRows_1251.map (prependEndpoint 13)) ++ (savedRows_1261.map (prependEndpoint 13))

theorem savedEdges_1262 :
    prefixPortTransitions 10 [] 0 1 1 0 3=[(13,0,0),(13,0,1)] := by
  decide

theorem savedCover_1262 :
    PlainNodeCoverage [10,15,16,10,2,10,1,0] [] 0 1 1 0 3 savedRows_1262 := by
  apply prefix_cons_cover_of_edges 10 [15,16,10,2,10,1,0] []
    0 1 1 0 3 [(13,0,0),(13,0,1)]
    (fun row => row∈savedRows_1262) savedEdges_1262
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_1251 := savedCover_1251 row hRow
    have hLift : prependEndpoint 13 row∈savedRows_1251.map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈(savedRows_1251.map (prependEndpoint 13)) ++ (savedRows_1261.map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_1261 := savedCover_1261 row hRow
    have hLift : prependEndpoint 13 row∈savedRows_1261.map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈(savedRows_1251.map (prependEndpoint 13)) ++ (savedRows_1261.map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inr (hLift))

def savedRows_1263 : List EndpointRow := []

theorem savedEdges_1263 :
    prefixPortTransitions 15 [] 1 1 1 0 5=[] := by
  decide

theorem savedCover_1263 :
    PlainNodeCoverage [15,16,10,2,10,1,0] [] 1 1 1 0 5 savedRows_1263 := by
  apply prefix_cons_cover_of_edges 15 [16,10,2,10,1,0] []
    1 1 1 0 5 []
    (fun row => row∈savedRows_1263) savedEdges_1263
  intro edge hEdge
  cases hEdge

def savedRows_1264 : List EndpointRow := (savedRows_1253.map (prependEndpoint 1)) ++ (savedRows_1254.map (prependEndpoint 1))

theorem savedEdges_1264 :
    prefixPortTransitions 10 [] 1 0 0 0 7=[(1,0,0),(1,0,1)] := by
  decide

theorem savedCover_1264 :
    PlainNodeCoverage [10,2,10,1,0] [] 1 0 0 0 7 savedRows_1264 := by
  apply prefix_cons_cover_of_edges 10 [2,10,1,0] []
    1 0 0 0 7 [(1,0,0),(1,0,1)]
    (fun row => row∈savedRows_1264) savedEdges_1264
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_1253 := savedCover_1253 row hRow
    have hLift : prependEndpoint 1 row∈savedRows_1253.map (prependEndpoint 1) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 1 row∈(savedRows_1253.map (prependEndpoint 1)) ++ (savedRows_1254.map (prependEndpoint 1))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_1254 := savedCover_1254 row hRow
    have hLift : prependEndpoint 1 row∈savedRows_1254.map (prependEndpoint 1) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 1 row∈(savedRows_1253.map (prependEndpoint 1)) ++ (savedRows_1254.map (prependEndpoint 1))
    exact List.mem_append.mpr (Or.inr (hLift))

def savedRows_1265 : List EndpointRow := (savedRows_1257.map (prependEndpoint 5)) ++ (savedRows_1258.map (prependEndpoint 5))

theorem savedEdges_1265 :
    prefixPortTransitions 10 [] 1 0 0 1 8=[(5,1,0),(5,1,1)] := by
  decide

theorem savedCover_1265 :
    PlainNodeCoverage [10,2,10,1,0] [] 1 0 0 1 8 savedRows_1265 := by
  apply prefix_cons_cover_of_edges 10 [2,10,1,0] []
    1 0 0 1 8 [(5,1,0),(5,1,1)]
    (fun row => row∈savedRows_1265) savedEdges_1265
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_1257 := savedCover_1257 row hRow
    have hLift : prependEndpoint 5 row∈savedRows_1257.map (prependEndpoint 5) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 5 row∈(savedRows_1257.map (prependEndpoint 5)) ++ (savedRows_1258.map (prependEndpoint 5))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_1258 := savedCover_1258 row hRow
    have hLift : prependEndpoint 5 row∈savedRows_1258.map (prependEndpoint 5) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 5 row∈(savedRows_1257.map (prependEndpoint 5)) ++ (savedRows_1258.map (prependEndpoint 5))
    exact List.mem_append.mpr (Or.inr (hLift))

def savedRows_1266 : List EndpointRow := (savedRows_1264.map (prependEndpoint 13)) ++ (savedRows_1265.map (prependEndpoint 13))

theorem savedEdges_1266 :
    prefixPortTransitions 16 [] 1 1 1 0 8=[(13,0,0),(13,0,1)] := by
  decide

theorem savedCover_1266 :
    PlainNodeCoverage [16,10,2,10,1,0] [] 1 1 1 0 8 savedRows_1266 := by
  apply prefix_cons_cover_of_edges 16 [10,2,10,1,0] []
    1 1 1 0 8 [(13,0,0),(13,0,1)]
    (fun row => row∈savedRows_1266) savedEdges_1266
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_1264 := savedCover_1264 row hRow
    have hLift : prependEndpoint 13 row∈savedRows_1264.map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈(savedRows_1264.map (prependEndpoint 13)) ++ (savedRows_1265.map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_1265 := savedCover_1265 row hRow
    have hLift : prependEndpoint 13 row∈savedRows_1265.map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈(savedRows_1264.map (prependEndpoint 13)) ++ (savedRows_1265.map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inr (hLift))

def savedRows_1267 : List EndpointRow := (savedRows_1216.map (prependEndpoint 11)) ++ (savedRows_1217.map (prependEndpoint 11))

theorem savedEdges_1267 :
    prefixPortTransitions 10 [] 1 1 1 0 6=[(11,0,0),(11,0,1)] := by
  decide

theorem savedCover_1267 :
    PlainNodeCoverage [10,2,10,1,0] [] 1 1 1 0 6 savedRows_1267 := by
  apply prefix_cons_cover_of_edges 10 [2,10,1,0] []
    1 1 1 0 6 [(11,0,0),(11,0,1)]
    (fun row => row∈savedRows_1267) savedEdges_1267
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_1216 := savedCover_1216 row hRow
    have hLift : prependEndpoint 11 row∈savedRows_1216.map (prependEndpoint 11) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 11 row∈(savedRows_1216.map (prependEndpoint 11)) ++ (savedRows_1217.map (prependEndpoint 11))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_1217 := savedCover_1217 row hRow
    have hLift : prependEndpoint 11 row∈savedRows_1217.map (prependEndpoint 11) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 11 row∈(savedRows_1216.map (prependEndpoint 11)) ++ (savedRows_1217.map (prependEndpoint 11))
    exact List.mem_append.mpr (Or.inr (hLift))

def savedRows_1268 : List EndpointRow := (savedRows_1220.map (prependEndpoint 15)) ++ (savedRows_1221.map (prependEndpoint 15))

theorem savedEdges_1268 :
    prefixPortTransitions 10 [] 1 1 1 1 7=[(15,1,0),(15,1,1)] := by
  decide

theorem savedCover_1268 :
    PlainNodeCoverage [10,2,10,1,0] [] 1 1 1 1 7 savedRows_1268 := by
  apply prefix_cons_cover_of_edges 10 [2,10,1,0] []
    1 1 1 1 7 [(15,1,0),(15,1,1)]
    (fun row => row∈savedRows_1268) savedEdges_1268
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_1220 := savedCover_1220 row hRow
    have hLift : prependEndpoint 15 row∈savedRows_1220.map (prependEndpoint 15) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 15 row∈(savedRows_1220.map (prependEndpoint 15)) ++ (savedRows_1221.map (prependEndpoint 15))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_1221 := savedCover_1221 row hRow
    have hLift : prependEndpoint 15 row∈savedRows_1221.map (prependEndpoint 15) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 15 row∈(savedRows_1220.map (prependEndpoint 15)) ++ (savedRows_1221.map (prependEndpoint 15))
    exact List.mem_append.mpr (Or.inr (hLift))

def savedRows_1269 : List EndpointRow := (savedRows_1267.map (prependEndpoint 17)) ++ (savedRows_1268.map (prependEndpoint 17))

theorem savedEdges_1269 :
    prefixPortTransitions 16 [] 1 1 1 1 9=[(17,1,0),(17,1,1)] := by
  decide

theorem savedCover_1269 :
    PlainNodeCoverage [16,10,2,10,1,0] [] 1 1 1 1 9 savedRows_1269 := by
  apply prefix_cons_cover_of_edges 16 [10,2,10,1,0] []
    1 1 1 1 9 [(17,1,0),(17,1,1)]
    (fun row => row∈savedRows_1269) savedEdges_1269
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_1267 := savedCover_1267 row hRow
    have hLift : prependEndpoint 17 row∈savedRows_1267.map (prependEndpoint 17) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 17 row∈(savedRows_1267.map (prependEndpoint 17)) ++ (savedRows_1268.map (prependEndpoint 17))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_1268 := savedCover_1268 row hRow
    have hLift : prependEndpoint 17 row∈savedRows_1268.map (prependEndpoint 17) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 17 row∈(savedRows_1267.map (prependEndpoint 17)) ++ (savedRows_1268.map (prependEndpoint 17))
    exact List.mem_append.mpr (Or.inr (hLift))

def savedRows_1270 : List EndpointRow := (savedRows_1266.map (prependEndpoint 18)) ++ (savedRows_1269.map (prependEndpoint 18))

theorem savedEdges_1270 :
    prefixPortTransitions 15 [] 1 1 1 1 6=[(18,1,0),(18,1,1)] := by
  decide

theorem savedCover_1270 :
    PlainNodeCoverage [15,16,10,2,10,1,0] [] 1 1 1 1 6 savedRows_1270 := by
  apply prefix_cons_cover_of_edges 15 [16,10,2,10,1,0] []
    1 1 1 1 6 [(18,1,0),(18,1,1)]
    (fun row => row∈savedRows_1270) savedEdges_1270
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_1266 := savedCover_1266 row hRow
    have hLift : prependEndpoint 18 row∈savedRows_1266.map (prependEndpoint 18) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 18 row∈(savedRows_1266.map (prependEndpoint 18)) ++ (savedRows_1269.map (prependEndpoint 18))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_1269 := savedCover_1269 row hRow
    have hLift : prependEndpoint 18 row∈savedRows_1269.map (prependEndpoint 18) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 18 row∈(savedRows_1266.map (prependEndpoint 18)) ++ (savedRows_1269.map (prependEndpoint 18))
    exact List.mem_append.mpr (Or.inr (hLift))

def savedRows_1271 : List EndpointRow := (savedRows_1263.map (prependEndpoint 17)) ++ (savedRows_1270.map (prependEndpoint 17))

theorem savedEdges_1271 :
    prefixPortTransitions 10 [] 0 1 1 1 4=[(17,1,0),(17,1,1)] := by
  decide

theorem savedCover_1271 :
    PlainNodeCoverage [10,15,16,10,2,10,1,0] [] 0 1 1 1 4 savedRows_1271 := by
  apply prefix_cons_cover_of_edges 10 [15,16,10,2,10,1,0] []
    0 1 1 1 4 [(17,1,0),(17,1,1)]
    (fun row => row∈savedRows_1271) savedEdges_1271
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_1263 := savedCover_1263 row hRow
    have hLift : prependEndpoint 17 row∈savedRows_1263.map (prependEndpoint 17) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 17 row∈(savedRows_1263.map (prependEndpoint 17)) ++ (savedRows_1270.map (prependEndpoint 17))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_1270 := savedCover_1270 row hRow
    have hLift : prependEndpoint 17 row∈savedRows_1270.map (prependEndpoint 17) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 17 row∈(savedRows_1263.map (prependEndpoint 17)) ++ (savedRows_1270.map (prependEndpoint 17))
    exact List.mem_append.mpr (Or.inr (hLift))

def savedRows_1272 : List EndpointRow := (savedRows_1262.map (prependEndpoint 6)) ++ (savedRows_1271.map (prependEndpoint 6))

theorem savedEdges_1272 :
    prefixPortTransitions 12 [] 0 0 0 1 9=[(6,1,0),(6,1,1)] := by
  decide

theorem savedCover_1272 :
    PlainNodeCoverage [12,10,15,16,10,2,10,1,0] [] 0 0 0 1 9 savedRows_1272 := by
  apply prefix_cons_cover_of_edges 12 [10,15,16,10,2,10,1,0] []
    0 0 0 1 9 [(6,1,0),(6,1,1)]
    (fun row => row∈savedRows_1272) savedEdges_1272
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_1262 := savedCover_1262 row hRow
    have hLift : prependEndpoint 6 row∈savedRows_1262.map (prependEndpoint 6) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 6 row∈(savedRows_1262.map (prependEndpoint 6)) ++ (savedRows_1271.map (prependEndpoint 6))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_1271 := savedCover_1271 row hRow
    have hLift : prependEndpoint 6 row∈savedRows_1271.map (prependEndpoint 6) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 6 row∈(savedRows_1262.map (prependEndpoint 6)) ++ (savedRows_1271.map (prependEndpoint 6))
    exact List.mem_append.mpr (Or.inr (hLift))

def savedRows_1273 : List EndpointRow := (savedRows_1246.map (prependEndpoint 4)) ++ (savedRows_1272.map (prependEndpoint 4))

theorem savedEdges_1273 :
    prefixPortTransitions 12 [] 0 1 0 0 3=[(4,0,0),(4,0,1)] := by
  decide

theorem savedCover_1273 :
    PlainNodeCoverage [12,12,10,15,16,10,2,10,1,0] [] 0 1 0 0 3 savedRows_1273 := by
  apply prefix_cons_cover_of_edges 12 [12,10,15,16,10,2,10,1,0] []
    0 1 0 0 3 [(4,0,0),(4,0,1)]
    (fun row => row∈savedRows_1273) savedEdges_1273
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_1246 := savedCover_1246 row hRow
    have hLift : prependEndpoint 4 row∈savedRows_1246.map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈(savedRows_1246.map (prependEndpoint 4)) ++ (savedRows_1272.map (prependEndpoint 4))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_1272 := savedCover_1272 row hRow
    have hLift : prependEndpoint 4 row∈savedRows_1272.map (prependEndpoint 4) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 4 row∈(savedRows_1246.map (prependEndpoint 4)) ++ (savedRows_1272.map (prependEndpoint 4))
    exact List.mem_append.mpr (Or.inr (hLift))

def savedRows_1274 : List EndpointRow := (savedRows_1264.map (prependEndpoint 13)) ++ (savedRows_1265.map (prependEndpoint 13))

theorem savedEdges_1274 :
    prefixPortTransitions 16 [] 1 0 1 0 9=[(13,0,0),(13,0,1)] := by
  decide

theorem savedCover_1274 :
    PlainNodeCoverage [16,10,2,10,1,0] [] 1 0 1 0 9 savedRows_1274 := by
  apply prefix_cons_cover_of_edges 16 [10,2,10,1,0] []
    1 0 1 0 9 [(13,0,0),(13,0,1)]
    (fun row => row∈savedRows_1274) savedEdges_1274
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_1264 := savedCover_1264 row hRow
    have hLift : prependEndpoint 13 row∈savedRows_1264.map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈(savedRows_1264.map (prependEndpoint 13)) ++ (savedRows_1265.map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_1265 := savedCover_1265 row hRow
    have hLift : prependEndpoint 13 row∈savedRows_1265.map (prependEndpoint 13) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 13 row∈(savedRows_1264.map (prependEndpoint 13)) ++ (savedRows_1265.map (prependEndpoint 13))
    exact List.mem_append.mpr (Or.inr (hLift))

def savedRows_1275 : List EndpointRow := (savedRows_1223.map (prependEndpoint 9)) ++ (savedRows_1274.map (prependEndpoint 14))

theorem savedEdges_1275 :
    prefixPortTransitions 15 [] 0 0 1 0 6=[(9,1,0),(14,1,0)] := by
  decide

theorem savedCover_1275 :
    PlainNodeCoverage [15,16,10,2,10,1,0] [] 0 0 1 0 6 savedRows_1275 := by
  apply prefix_cons_cover_of_edges 15 [16,10,2,10,1,0] []
    0 0 1 0 6 [(9,1,0),(14,1,0)]
    (fun row => row∈savedRows_1275) savedEdges_1275
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_1223 := savedCover_1223 row hRow
    have hLift : prependEndpoint 9 row∈savedRows_1223.map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈(savedRows_1223.map (prependEndpoint 9)) ++ (savedRows_1274.map (prependEndpoint 14))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_1274 := savedCover_1274 row hRow
    have hLift : prependEndpoint 14 row∈savedRows_1274.map (prependEndpoint 14) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 14 row∈(savedRows_1223.map (prependEndpoint 9)) ++ (savedRows_1274.map (prependEndpoint 14))
    exact List.mem_append.mpr (Or.inr (hLift))

def savedRows_1276 : List EndpointRow := []

theorem savedEdges_1276 :
    prefixPortTransitions 15 [] 0 0 1 1 7=[] := by
  decide

theorem savedCover_1276 :
    PlainNodeCoverage [15,16,10,2,10,1,0] [] 0 0 1 1 7 savedRows_1276 := by
  apply prefix_cons_cover_of_edges 15 [16,10,2,10,1,0] []
    0 0 1 1 7 []
    (fun row => row∈savedRows_1276) savedEdges_1276
  intro edge hEdge
  cases hEdge

def savedRows_1277 : List EndpointRow := (savedRows_1275.map (prependEndpoint 2)) ++ (savedRows_1276.map (prependEndpoint 2))

theorem savedEdges_1277 :
    prefixPortTransitions 10 [] 1 0 0 0 4=[(2,1,0),(2,1,1)] := by
  decide

theorem savedCover_1277 :
    PlainNodeCoverage [10,15,16,10,2,10,1,0] [] 1 0 0 0 4 savedRows_1277 := by
  apply prefix_cons_cover_of_edges 10 [15,16,10,2,10,1,0] []
    1 0 0 0 4 [(2,1,0),(2,1,1)]
    (fun row => row∈savedRows_1277) savedEdges_1277
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_1275 := savedCover_1275 row hRow
    have hLift : prependEndpoint 2 row∈savedRows_1275.map (prependEndpoint 2) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 2 row∈(savedRows_1275.map (prependEndpoint 2)) ++ (savedRows_1276.map (prependEndpoint 2))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_1276 := savedCover_1276 row hRow
    have hLift : prependEndpoint 2 row∈savedRows_1276.map (prependEndpoint 2) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 2 row∈(savedRows_1275.map (prependEndpoint 2)) ++ (savedRows_1276.map (prependEndpoint 2))
    exact List.mem_append.mpr (Or.inr (hLift))

def savedRows_1278 : List EndpointRow := []

theorem savedEdges_1278 :
    prefixPortTransitions 15 [] 0 1 0 0 5=[] := by
  decide

theorem savedCover_1278 :
    PlainNodeCoverage [15,16,10,2,10,1,0] [] 0 1 0 0 5 savedRows_1278 := by
  apply prefix_cons_cover_of_edges 15 [16,10,2,10,1,0] []
    0 1 0 0 5 []
    (fun row => row∈savedRows_1278) savedEdges_1278
  intro edge hEdge
  cases hEdge

def savedRows_1279 : List EndpointRow := (savedRows_1232.map (prependEndpoint 9)) ++ (savedRows_1240.map (prependEndpoint 9))

theorem savedEdges_1279 :
    prefixPortTransitions 15 [] 0 1 0 1 6=[(9,0,0),(9,0,1)] := by
  decide

theorem savedCover_1279 :
    PlainNodeCoverage [15,16,10,2,10,1,0] [] 0 1 0 1 6 savedRows_1279 := by
  apply prefix_cons_cover_of_edges 15 [16,10,2,10,1,0] []
    0 1 0 1 6 [(9,0,0),(9,0,1)]
    (fun row => row∈savedRows_1279) savedEdges_1279
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_1232 := savedCover_1232 row hRow
    have hLift : prependEndpoint 9 row∈savedRows_1232.map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈(savedRows_1232.map (prependEndpoint 9)) ++ (savedRows_1240.map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_1240 := savedCover_1240 row hRow
    have hLift : prependEndpoint 9 row∈savedRows_1240.map (prependEndpoint 9) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 9 row∈(savedRows_1232.map (prependEndpoint 9)) ++ (savedRows_1240.map (prependEndpoint 9))
    exact List.mem_append.mpr (Or.inr (hLift))

def savedRows_1280 : List EndpointRow := (savedRows_1278.map (prependEndpoint 7)) ++ (savedRows_1279.map (prependEndpoint 7))

theorem savedEdges_1280 :
    prefixPortTransitions 10 [] 1 0 0 1 5=[(7,0,0),(7,0,1)] := by
  decide

theorem savedCover_1280 :
    PlainNodeCoverage [10,15,16,10,2,10,1,0] [] 1 0 0 1 5 savedRows_1280 := by
  apply prefix_cons_cover_of_edges 10 [15,16,10,2,10,1,0] []
    1 0 0 1 5 [(7,0,0),(7,0,1)]
    (fun row => row∈savedRows_1280) savedEdges_1280
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_1278 := savedCover_1278 row hRow
    have hLift : prependEndpoint 7 row∈savedRows_1278.map (prependEndpoint 7) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 7 row∈(savedRows_1278.map (prependEndpoint 7)) ++ (savedRows_1279.map (prependEndpoint 7))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_1279 := savedCover_1279 row hRow
    have hLift : prependEndpoint 7 row∈savedRows_1279.map (prependEndpoint 7) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 7 row∈(savedRows_1278.map (prependEndpoint 7)) ++ (savedRows_1279.map (prependEndpoint 7))
    exact List.mem_append.mpr (Or.inr (hLift))

def savedRows_1281 : List EndpointRow := (savedRows_1277.map (prependEndpoint 12)) ++ (savedRows_1280.map (prependEndpoint 12))

theorem savedEdges_1281 :
    prefixPortTransitions 12 [] 0 1 1 0 7=[(12,0,0),(12,0,1)] := by
  decide

theorem savedCover_1281 :
    PlainNodeCoverage [12,10,15,16,10,2,10,1,0] [] 0 1 1 0 7 savedRows_1281 := by
  apply prefix_cons_cover_of_edges 12 [10,15,16,10,2,10,1,0] []
    0 1 1 0 7 [(12,0,0),(12,0,1)]
    (fun row => row∈savedRows_1281) savedEdges_1281
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_1277 := savedCover_1277 row hRow
    have hLift : prependEndpoint 12 row∈savedRows_1277.map (prependEndpoint 12) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 12 row∈(savedRows_1277.map (prependEndpoint 12)) ++ (savedRows_1280.map (prependEndpoint 12))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_1280 := savedCover_1280 row hRow
    have hLift : prependEndpoint 12 row∈savedRows_1280.map (prependEndpoint 12) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 12 row∈(savedRows_1277.map (prependEndpoint 12)) ++ (savedRows_1280.map (prependEndpoint 12))
    exact List.mem_append.mpr (Or.inr (hLift))

def savedRows_1282 : List EndpointRow := (savedRows_1250.map (prependEndpoint 14))

theorem savedEdges_1282 :
    prefixPortTransitions 15 [] 1 0 1 0 6=[(14,0,0)] := by
  decide

theorem savedCover_1282 :
    PlainNodeCoverage [15,16,10,2,10,1,0] [] 1 0 1 0 6 savedRows_1282 := by
  apply prefix_cons_cover_of_edges 15 [16,10,2,10,1,0] []
    1 0 1 0 6 [(14,0,0)]
    (fun row => row∈savedRows_1282) savedEdges_1282
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl
  · intro row hRow
    have hChild : row∈savedRows_1250 := savedCover_1250 row hRow
    have hLift : prependEndpoint 14 row∈savedRows_1250.map (prependEndpoint 14) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 14 row∈(savedRows_1250.map (prependEndpoint 14))
    exact hLift

def savedRows_1283 : List EndpointRow := (savedRows_1266.map (prependEndpoint 18)) ++ (savedRows_1269.map (prependEndpoint 18))

theorem savedEdges_1283 :
    prefixPortTransitions 15 [] 1 0 1 1 7=[(18,1,0),(18,1,1)] := by
  decide

theorem savedCover_1283 :
    PlainNodeCoverage [15,16,10,2,10,1,0] [] 1 0 1 1 7 savedRows_1283 := by
  apply prefix_cons_cover_of_edges 15 [16,10,2,10,1,0] []
    1 0 1 1 7 [(18,1,0),(18,1,1)]
    (fun row => row∈savedRows_1283) savedEdges_1283
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_1266 := savedCover_1266 row hRow
    have hLift : prependEndpoint 18 row∈savedRows_1266.map (prependEndpoint 18) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 18 row∈(savedRows_1266.map (prependEndpoint 18)) ++ (savedRows_1269.map (prependEndpoint 18))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_1269 := savedCover_1269 row hRow
    have hLift : prependEndpoint 18 row∈savedRows_1269.map (prependEndpoint 18) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 18 row∈(savedRows_1266.map (prependEndpoint 18)) ++ (savedRows_1269.map (prependEndpoint 18))
    exact List.mem_append.mpr (Or.inr (hLift))

def savedRows_1284 : List EndpointRow := (savedRows_1282.map (prependEndpoint 12)) ++ (savedRows_1283.map (prependEndpoint 12))

theorem savedEdges_1284 :
    prefixPortTransitions 10 [] 1 1 1 0 3=[(12,1,0),(12,1,1)] := by
  decide

theorem savedCover_1284 :
    PlainNodeCoverage [10,15,16,10,2,10,1,0] [] 1 1 1 0 3 savedRows_1284 := by
  apply prefix_cons_cover_of_edges 10 [15,16,10,2,10,1,0] []
    1 1 1 0 3 [(12,1,0),(12,1,1)]
    (fun row => row∈savedRows_1284) savedEdges_1284
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_1282 := savedCover_1282 row hRow
    have hLift : prependEndpoint 12 row∈savedRows_1282.map (prependEndpoint 12) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 12 row∈(savedRows_1282.map (prependEndpoint 12)) ++ (savedRows_1283.map (prependEndpoint 12))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_1283 := savedCover_1283 row hRow
    have hLift : prependEndpoint 12 row∈savedRows_1283.map (prependEndpoint 12) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 12 row∈(savedRows_1282.map (prependEndpoint 12)) ++ (savedRows_1283.map (prependEndpoint 12))
    exact List.mem_append.mpr (Or.inr (hLift))

def savedRows_1285 : List EndpointRow := []

theorem savedEdges_1285 :
    prefixPortTransitions 15 [] 1 1 0 0 5=[] := by
  decide

theorem savedCover_1285 :
    PlainNodeCoverage [15,16,10,2,10,1,0] [] 1 1 0 0 5 savedRows_1285 := by
  apply prefix_cons_cover_of_edges 15 [16,10,2,10,1,0] []
    1 1 0 0 5 []
    (fun row => row∈savedRows_1285) savedEdges_1285
  intro edge hEdge
  cases hEdge

def savedRows_1286 : List EndpointRow := (savedRows_1252.map (prependEndpoint 8)) ++ (savedRows_1260.map (prependEndpoint 8))

theorem savedEdges_1286 :
    prefixPortTransitions 15 [] 1 1 0 1 6=[(8,1,0),(8,1,1)] := by
  decide

theorem savedCover_1286 :
    PlainNodeCoverage [15,16,10,2,10,1,0] [] 1 1 0 1 6 savedRows_1286 := by
  apply prefix_cons_cover_of_edges 15 [16,10,2,10,1,0] []
    1 1 0 1 6 [(8,1,0),(8,1,1)]
    (fun row => row∈savedRows_1286) savedEdges_1286
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_1252 := savedCover_1252 row hRow
    have hLift : prependEndpoint 8 row∈savedRows_1252.map (prependEndpoint 8) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 8 row∈(savedRows_1252.map (prependEndpoint 8)) ++ (savedRows_1260.map (prependEndpoint 8))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_1260 := savedCover_1260 row hRow
    have hLift : prependEndpoint 8 row∈savedRows_1260.map (prependEndpoint 8) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 8 row∈(savedRows_1252.map (prependEndpoint 8)) ++ (savedRows_1260.map (prependEndpoint 8))
    exact List.mem_append.mpr (Or.inr (hLift))

def savedRows_1287 : List EndpointRow := (savedRows_1285.map (prependEndpoint 17)) ++ (savedRows_1286.map (prependEndpoint 17))

theorem savedEdges_1287 :
    prefixPortTransitions 10 [] 1 1 1 1 4=[(17,0,0),(17,0,1)] := by
  decide

theorem savedCover_1287 :
    PlainNodeCoverage [10,15,16,10,2,10,1,0] [] 1 1 1 1 4 savedRows_1287 := by
  apply prefix_cons_cover_of_edges 10 [15,16,10,2,10,1,0] []
    1 1 1 1 4 [(17,0,0),(17,0,1)]
    (fun row => row∈savedRows_1287) savedEdges_1287
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_1285 := savedCover_1285 row hRow
    have hLift : prependEndpoint 17 row∈savedRows_1285.map (prependEndpoint 17) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 17 row∈(savedRows_1285.map (prependEndpoint 17)) ++ (savedRows_1286.map (prependEndpoint 17))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_1286 := savedCover_1286 row hRow
    have hLift : prependEndpoint 17 row∈savedRows_1286.map (prependEndpoint 17) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 17 row∈(savedRows_1285.map (prependEndpoint 17)) ++ (savedRows_1286.map (prependEndpoint 17))
    exact List.mem_append.mpr (Or.inr (hLift))

def savedRows_1288 : List EndpointRow := (savedRows_1284.map (prependEndpoint 16)) ++ (savedRows_1287.map (prependEndpoint 16))

theorem savedEdges_1288 :
    prefixPortTransitions 12 [] 0 1 1 1 8=[(16,1,0),(16,1,1)] := by
  decide

theorem savedCover_1288 :
    PlainNodeCoverage [12,10,15,16,10,2,10,1,0] [] 0 1 1 1 8 savedRows_1288 := by
  apply prefix_cons_cover_of_edges 12 [10,15,16,10,2,10,1,0] []
    0 1 1 1 8 [(16,1,0),(16,1,1)]
    (fun row => row∈savedRows_1288) savedEdges_1288
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_1284 := savedCover_1284 row hRow
    have hLift : prependEndpoint 16 row∈savedRows_1284.map (prependEndpoint 16) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 16 row∈(savedRows_1284.map (prependEndpoint 16)) ++ (savedRows_1287.map (prependEndpoint 16))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_1287 := savedCover_1287 row hRow
    have hLift : prependEndpoint 16 row∈savedRows_1287.map (prependEndpoint 16) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 16 row∈(savedRows_1284.map (prependEndpoint 16)) ++ (savedRows_1287.map (prependEndpoint 16))
    exact List.mem_append.mpr (Or.inr (hLift))

def savedRows_1289 : List EndpointRow := (savedRows_1281.map (prependEndpoint 8)) ++ (savedRows_1288.map (prependEndpoint 8))

theorem savedEdges_1289 :
    prefixPortTransitions 12 [] 0 1 0 1 4=[(8,1,0),(8,1,1)] := by
  decide

theorem savedCover_1289 :
    PlainNodeCoverage [12,12,10,15,16,10,2,10,1,0] [] 0 1 0 1 4 savedRows_1289 := by
  apply prefix_cons_cover_of_edges 12 [12,10,15,16,10,2,10,1,0] []
    0 1 0 1 4 [(8,1,0),(8,1,1)]
    (fun row => row∈savedRows_1289) savedEdges_1289
  intro edge hEdge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
  rcases hEdge with rfl | rfl
  · intro row hRow
    have hChild : row∈savedRows_1281 := savedCover_1281 row hRow
    have hLift : prependEndpoint 8 row∈savedRows_1281.map (prependEndpoint 8) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 8 row∈(savedRows_1281.map (prependEndpoint 8)) ++ (savedRows_1288.map (prependEndpoint 8))
    exact List.mem_append.mpr (Or.inl hLift)
  · intro row hRow
    have hChild : row∈savedRows_1288 := savedCover_1288 row hRow
    have hLift : prependEndpoint 8 row∈savedRows_1288.map (prependEndpoint 8) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint 8 row∈(savedRows_1281.map (prependEndpoint 8)) ++ (savedRows_1288.map (prependEndpoint 8))
    exact List.mem_append.mpr (Or.inr (hLift))

def pair37RawRows : List EndpointRow :=
  savedRows_1273++savedRows_1289

theorem pair37_saved_terminal_filter :
    pair37RawRows.filter
      (fun row => terminal16ExactPrefixPossible row.1 1 row.2.1)=pair37TerminalRows := by
  decide

theorem pair37_terminal_cover :
    ClosingTerminalCover pair37Word [] pair37TerminalRows := by
  intro row hMember
  have hFiltered : row∈(ClosingOneRows pair37Word []).filter
      (fun e => terminal16ExactPrefixPossible e.1 1 e.2.1) := hMember
  obtain ⟨hRaw,hCheck⟩ := List.mem_filter.mp hFiltered
  have hUnion : row∈prefixPreimagesWithPorts pair37Word [] 0 1 0 0 3++
      prefixPreimagesWithPorts pair37Word [] 0 1 0 1 4 := hRaw
  have hPlain : row∈pair37RawRows := by
    change row∈savedRows_1273++savedRows_1289
    rcases List.mem_append.mp hUnion with hZero | hOne
    · exact List.mem_append.mpr (Or.inl (savedCover_1273 row hZero))
    · exact List.mem_append.mpr (Or.inr (savedCover_1289 row hOne))
  have hKeep : row∈pair37RawRows.filter
      (fun e => terminal16ExactPrefixPossible e.1 1 e.2.1) :=
    List.mem_filter.mpr ⟨hPlain,hCheck⟩
  rw [pair37_saved_terminal_filter] at hKeep
  exact hKeep

theorem pair37_terminal_row_boundary
    (row : EndpointRow) (hRow : row∈pair37TerminalRows) :
    row.2.1=1 ∧ row.2.2=0 ∧ closingRowPad row+closingRowInlet row=10 := by
  simp only [pair37TerminalRows,List.mem_cons,List.not_mem_nil,or_false] at hRow
  rcases hRow with rfl | rfl | rfl | rfl <;> decide

theorem pair37_compatible_original_source_one
    (original row : EndpointRow)
    (hRow : row∈pair37TerminalRows)
    (hCompatible : closingOriginalEndpointPossible original row=true) :
    original.2.1=1 := by
  obtain ⟨_,hImage,hSum⟩ := pair37_terminal_row_boundary row hRow
  have hDecision : decide (ClosingOriginalEndpointCompatible original row)=true :=
    hCompatible
  have hProp : ClosingOriginalEndpointCompatible original row :=
    of_decide_eq_true hDecision
  exact hProp.2 (by omega)

theorem pair37_actual_source_endpoint_one
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hTake : (Q 1).take 10=pair37Word) :
    ClosingOpeningWholeState Q B n ∧
      exitCarry ((Q 1).drop 10).reverse 0=1 := by
  obtain ⟨hParent,_,_,_,_,row,_,hMember,_,_,hCompatible,_⟩ :=
    closing_ten_original_finite_witness Q B pair37Word n pair37TerminalRows
      hWhole (by decide) hTake pair37_terminal_cover
  have hOne := pair37_compatible_original_source_one
    (OriginalOneEndpoint Q 10) row hMember hCompatible
  exact ⟨hParent,hOne⟩

theorem pair37_actual_source_zero_impossible
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hTake : (Q 1).take 10=pair37Word)
    (hSource : exitCarry ((Q 1).drop 10).reverse 0=0) :
    False := by
  have hOne := (pair37_actual_source_endpoint_one Q B n hWhole hTake).2
  have hImpossible : (0 : Nat)=1 := hSource.symm.trans hOne
  cases hImpossible

theorem pair37_actual_original_zero_row_impossible
    (Q : Nat → List Nat) (B : List Nat) (n s : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hTake : (Q 1).take 10=pair37Word)
    (hOriginal : OriginalOneEndpoint Q 10=(pair37Word,0,s)) :
    False := by
  have hSource : exitCarry ((Q 1).drop 10).reverse 0=0 :=
    congrArg (fun row : EndpointRow => row.2.1) hOriginal
  exact pair37_actual_source_zero_impossible Q B n hWhole hTake hSource

end ClosingSavedPairThirtySevenEndpointOne
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1216
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1216
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1217
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1217
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1218
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1218
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1219
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1219
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1220
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1220
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1221
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1221
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1222
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1222
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1223
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1223
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1224
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1224
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1225
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1225
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1226
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1226
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1227
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1227
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_272
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_272
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_273
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_273
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_274
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_274
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_151
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_152
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_152
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_153
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_153
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_275
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_275
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1228
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1228
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1229
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1229
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1230
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1230
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1231
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1231
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1232
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1232
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1233
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1233
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1234
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1234
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1235
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1235
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_276
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_276
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_277
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_277
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_278
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_278
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_155
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_156
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_156
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_157
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_157
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_279
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_279
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1236
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1236
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1237
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1237
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1238
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1238
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1239
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1239
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1240
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1240
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1241
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1241
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1242
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1242
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1243
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1243
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1244
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1244
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1245
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1245
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1246
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1246
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1247
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1247
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1248
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1248
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1249
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1249
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1250
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1250
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1251
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1251
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1252
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1252
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1253
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1253
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1254
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1254
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1255
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1255
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_282
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_282
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_283
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_283
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_284
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_284
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_147
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_159
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_159
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_160
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_160
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_285
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_285
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1256
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1256
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1257
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1257
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1258
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1258
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1259
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1259
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1260
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1260
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1261
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1261
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1262
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1262
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1263
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1263
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1264
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1264
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1265
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1265
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1266
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1266
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1267
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1267
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1268
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1268
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1269
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1269
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1270
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1270
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1271
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1271
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1272
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1272
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1273
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1273
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1274
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1274
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1275
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1275
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1276
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1276
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1277
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1277
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1278
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1278
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1279
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1279
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1280
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1280
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1281
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1281
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1282
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1282
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1283
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1283
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1284
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1284
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1285
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1285
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1286
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1286
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1287
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1287
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1288
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1288
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1289
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedCover_1289
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.pair37_saved_terminal_filter
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.pair37_terminal_cover
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.pair37_terminal_row_boundary
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.pair37_compatible_original_source_one
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.pair37_actual_source_endpoint_one
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.pair37_actual_source_zero_impossible
#print axioms UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.pair37_actual_original_zero_row_impossible
