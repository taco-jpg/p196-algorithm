import P196.UniformCapLeftTailDynamics.RootEightCarryAnnotatedFilteredDAGCoverage
import P196.UniformCapLeftTailDynamics.RootEightClosingSavedEndpointRestrictionLocal02
import P196.UniformCapLeftTailDynamics.RootEightPhaseElevenQuery2931Coverage
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirteenB537Cells

/-! Complete original saved-node coverage, preserving all root branches, edge order, endpoint pairs and raw alternatives. No inverse is evaluated by a certificate. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open CarryAnnotatedPrefixInverse CarryAnnotatedDAGCoverage
open CarryAnnotatedFilteredDAGCoverage TerminalSixteenExactReversePrefixBounds
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseElevenQuery2930EmptyCoverage

def saved_rows_5394 : List EndpointRow := []

def saved_rows_5395 : List EndpointRow := []

def saved_rows_5396 : List EndpointRow := []

theorem saved_node_5396 :
    PlainNodeCoverage [0,10,16,8,8,13,10,14] [] 1 0 0 1 0 saved_rows_5396 := by
  have hChildren : ∀ e, e∈[(4,1,0),(4,1,1)] →
      PrefixTransitionCover [10,16,8,8,13,10,14] [] 1 0
        (fun result => result∈saved_rows_5396) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5394 := UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5394 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_5395 := UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5395 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 0 [10,16,8,8,13,10,14] [] 1 0 0 1 0
    [(4,1,0),(4,1,1)] (fun result => result∈saved_rows_5396)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_152 hChildren result hResult

def saved_rows_5393 : List EndpointRow := []

theorem saved_node_5393 :
    PlainNodeCoverage [14,0,10,16,8,8,13,10,14] [] 1 0 1 0 4 saved_rows_5393 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [0,10,16,8,8,13,10,14] [] 1 0
        (fun result => result∈saved_rows_5393) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 14 [0,10,16,8,8,13,10,14] [] 1 0 1 0 4
    [] (fun result => result∈saved_rows_5393)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0250 hChildren result hResult

def saved_rows_5397 : List EndpointRow := []

theorem saved_node_5397 :
    PlainNodeCoverage [14,0,10,16,8,8,13,10,14] [] 1 0 1 1 5 saved_rows_5397 := by
  have hChildren : ∀ e, e∈[(14,0,1)] →
      PrefixTransitionCover [0,10,16,8,8,13,10,14] [] 1 0
        (fun result => result∈saved_rows_5397) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl
    intro child hChild
    have hMember : child∈saved_rows_5396 := saved_node_5396 child hChild
    exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 14 [0,10,16,8,8,13,10,14] [] 1 0 1 1 5
    [(14,0,1)] (fun result => result∈saved_rows_5397)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0252 hChildren result hResult

def saved_rows_5399 : List EndpointRow := []

theorem saved_node_5399 :
    PlainNodeCoverage [14,0,10,16,8,8,13,10,14] [] 1 1 0 0 3 saved_rows_5399 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [0,10,16,8,8,13,10,14] [] 1 1
        (fun result => result∈saved_rows_5399) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 14 [0,10,16,8,8,13,10,14] [] 1 1 0 0 3
    [] (fun result => result∈saved_rows_5399)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_100 hChildren result hResult

def saved_rows_5400 : List EndpointRow := []

theorem saved_node_5400 :
    PlainNodeCoverage [14,0,10,16,8,8,13,10,14] [] 1 1 0 1 4 saved_rows_5400 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [0,10,16,8,8,13,10,14] [] 1 1
        (fun result => result∈saved_rows_5400) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 14 [0,10,16,8,8,13,10,14] [] 1 1 0 1 4
    [] (fun result => result∈saved_rows_5400)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_101 hChildren result hResult

def saved_rows_5398 : List EndpointRow := []

theorem saved_node_5398 :
    PlainNodeCoverage [6,14,0,10,16,8,8,13,10,14] [] 1 0 1 0 2 saved_rows_5398 := by
  have hChildren : ∀ e, e∈[(11,1,0),(11,1,1)] →
      PrefixTransitionCover [14,0,10,16,8,8,13,10,14] [] 1 0
        (fun result => result∈saved_rows_5398) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5393 := saved_node_5393 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_5397 := saved_node_5397 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 6 [14,0,10,16,8,8,13,10,14] [] 1 0 1 0 2
    [(11,1,0),(11,1,1)] (fun result => result∈saved_rows_5398)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_153 hChildren result hResult

def saved_rows_5401 : List EndpointRow := []

theorem saved_node_5401 :
    PlainNodeCoverage [6,14,0,10,16,8,8,13,10,14] [] 1 0 1 1 3 saved_rows_5401 := by
  have hChildren : ∀ e, e∈[(16,0,0),(16,0,1)] →
      PrefixTransitionCover [14,0,10,16,8,8,13,10,14] [] 1 0
        (fun result => result∈saved_rows_5401) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5399 := saved_node_5399 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_5400 := saved_node_5400 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 6 [14,0,10,16,8,8,13,10,14] [] 1 0 1 1 3
    [(16,0,0),(16,0,1)] (fun result => result∈saved_rows_5401)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_154 hChildren result hResult

def savedTarget : List Nat := [6,14,0,10,16,8,8,13,10,14]

def savedRawRows : List EndpointRow := []

theorem saved_raw_coverage :
    ∀ result, result∈invWithPorts savedTarget [] 1 1 2 → result∈savedRawRows := by
  exact inv_with_ports_cover savedTarget [] 1 1 2 (fun result => result∈savedRawRows)
    (by intro result hResult; exact saved_node_5398 result hResult)
    (by intro result hResult; exact saved_node_5401 result hResult)

theorem saved_query2930_impossible (result : EndpointRow)
    (hResult : result∈invWithPorts savedTarget [] 1 1 2) : False := by
  exact List.not_mem_nil (saved_raw_coverage result hResult)


#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2930EmptyCoverage.saved_node_5396
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2930EmptyCoverage.saved_node_5393
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2930EmptyCoverage.saved_node_5397
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2930EmptyCoverage.saved_node_5399
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2930EmptyCoverage.saved_node_5400
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2930EmptyCoverage.saved_node_5398
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2930EmptyCoverage.saved_node_5401
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2930EmptyCoverage.saved_raw_coverage
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2930EmptyCoverage.saved_query2930_impossible
end PhaseElevenQuery2930EmptyCoverage
end UniformCapLeftTailDynamics
