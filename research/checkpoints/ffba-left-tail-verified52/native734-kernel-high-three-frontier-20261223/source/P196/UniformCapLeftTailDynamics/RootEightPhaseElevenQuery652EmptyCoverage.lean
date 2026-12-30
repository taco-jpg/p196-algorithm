import P196.UniformCapLeftTailDynamics.RootEightCarryAnnotatedFilteredDAGCoverage
import P196.UniformCapLeftTailDynamics.RootEightClosingSavedEndpointRestrictionLocal03
import P196.UniformCapLeftTailDynamics.RootEightClosingSavedPairThirtySevenEndpointOne
import P196.UniformCapLeftTailDynamics.RootEightPhaseElevenQuery1768Cells
import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenQuery2174Cells02
import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenQuery2174Cells03
import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenQuery2475Cells01
import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenQuery2475Cells03
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirteenB663Cells

/-! Complete original saved-node coverage, preserving all root branches, edge order, endpoint pairs and raw alternatives. No inverse is evaluated by a certificate. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open CarryAnnotatedPrefixInverse CarryAnnotatedDAGCoverage
open CarryAnnotatedFilteredDAGCoverage TerminalSixteenExactReversePrefixBounds
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseElevenQuery652EmptyCoverage

def saved_rows_4869 : List EndpointRow := []

theorem saved_node_4869 :
    PlainNodeCoverage [4] [] 0 1 0 0 9 saved_rows_4869 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [] [] 0 1
        (fun result => result∈saved_rows_4869) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 4 [] [] 0 1 0 0 9
    [] (fun result => result∈saved_rows_4869)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_060 hChildren result hResult

def saved_rows_4870 : List EndpointRow := []

theorem saved_node_4870 :
    PlainNodeCoverage [4] [] 1 1 0 0 9 saved_rows_4870 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [] [] 1 1
        (fun result => result∈saved_rows_4870) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 4 [] [] 1 1 0 0 9
    [] (fun result => result∈saved_rows_4870)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_061 hChildren result hResult

def saved_rows_4878 : List EndpointRow := []

theorem saved_node_4878 :
    PlainNodeCoverage [4] [] 0 1 1 0 9 saved_rows_4878 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [] [] 0 1
        (fun result => result∈saved_rows_4878) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 4 [] [] 0 1 1 0 9
    [] (fun result => result∈saved_rows_4878)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_062 hChildren result hResult

def saved_rows_4894 : List EndpointRow := []

theorem saved_node_4894 :
    PlainNodeCoverage [4] [] 1 1 1 0 9 saved_rows_4894 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [] [] 1 1
        (fun result => result∈saved_rows_4894) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 4 [] [] 1 1 1 0 9
    [] (fun result => result∈saved_rows_4894)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_063 hChildren result hResult

def saved_rows_6470 : List EndpointRow := []

theorem saved_node_6470 :
    PlainNodeCoverage [3,4] [] 0 0 0 0 4 saved_rows_6470 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [4] [] 0 0
        (fun result => result∈saved_rows_6470) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [4] [] 0 0 0 0 4
    [] (fun result => result∈saved_rows_6470)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0346 hChildren result hResult

def saved_rows_6471 : List EndpointRow := []

theorem saved_node_6471 :
    PlainNodeCoverage [3,4] [] 0 0 0 1 5 saved_rows_6471 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [4] [] 0 0
        (fun result => result∈saved_rows_6471) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [4] [] 0 0 0 1 5
    [] (fun result => result∈saved_rows_6471)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0350 hChildren result hResult

def saved_rows_6473 : List EndpointRow := []

theorem saved_node_6473 :
    PlainNodeCoverage [3,4] [] 0 1 1 0 3 saved_rows_6473 := by
  have hChildren : ∀ e, e∈[(9,1,0),(14,1,0)] →
      PrefixTransitionCover [4] [] 0 1
        (fun result => result∈saved_rows_6473) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_4878 := saved_node_4878 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_4894 := saved_node_4894 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [4] [] 0 1 1 0 3
    [(9,1,0),(14,1,0)] (fun result => result∈saved_rows_6473)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0362 hChildren result hResult

def saved_rows_6474 : List EndpointRow := []

theorem saved_node_6474 :
    PlainNodeCoverage [3,4] [] 0 1 1 1 4 saved_rows_6474 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [4] [] 0 1
        (fun result => result∈saved_rows_6474) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [4] [] 0 1 1 1 4
    [] (fun result => result∈saved_rows_6474)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0365 hChildren result hResult

def saved_rows_6484 : List EndpointRow := []

theorem saved_node_6484 :
    PlainNodeCoverage [3,4] [] 1 0 1 0 4 saved_rows_6484 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [4] [] 1 0
        (fun result => result∈saved_rows_6484) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [4] [] 1 0 1 0 4
    [] (fun result => result∈saved_rows_6484)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0375 hChildren result hResult

def saved_rows_6485 : List EndpointRow := []

theorem saved_node_6485 :
    PlainNodeCoverage [3,4] [] 1 0 1 1 5 saved_rows_6485 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [4] [] 1 0
        (fun result => result∈saved_rows_6485) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [4] [] 1 0 1 1 5
    [] (fun result => result∈saved_rows_6485)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0379 hChildren result hResult

def saved_rows_6487 : List EndpointRow := []

theorem saved_node_6487 :
    PlainNodeCoverage [3,4] [] 1 1 0 0 3 saved_rows_6487 := by
  have hChildren : ∀ e, e∈[(4,0,0),(9,0,0)] →
      PrefixTransitionCover [4] [] 1 1
        (fun result => result∈saved_rows_6487) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_4869 := saved_node_4869 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_4870 := saved_node_4870 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [4] [] 1 1 0 0 3
    [(4,0,0),(9,0,0)] (fun result => result∈saved_rows_6487)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0381 hChildren result hResult

def saved_rows_6488 : List EndpointRow := []

theorem saved_node_6488 :
    PlainNodeCoverage [3,4] [] 1 1 0 1 4 saved_rows_6488 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [4] [] 1 1
        (fun result => result∈saved_rows_6488) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [4] [] 1 1 0 1 4
    [] (fun result => result∈saved_rows_6488)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_002 hChildren result hResult

def saved_rows_6491 : List EndpointRow := []

theorem saved_node_6491 :
    PlainNodeCoverage [3,4] [] 0 0 1 0 4 saved_rows_6491 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [4] [] 0 0
        (fun result => result∈saved_rows_6491) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [4] [] 0 0 1 0 4
    [] (fun result => result∈saved_rows_6491)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0352 hChildren result hResult

def saved_rows_6492 : List EndpointRow := []

theorem saved_node_6492 :
    PlainNodeCoverage [3,4] [] 0 0 1 1 5 saved_rows_6492 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [4] [] 0 0
        (fun result => result∈saved_rows_6492) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [4] [] 0 0 1 1 5
    [] (fun result => result∈saved_rows_6492)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0355 hChildren result hResult

def saved_rows_6494 : List EndpointRow := []

theorem saved_node_6494 :
    PlainNodeCoverage [3,4] [] 0 1 0 0 3 saved_rows_6494 := by
  have hChildren : ∀ e, e∈[(4,1,0)] →
      PrefixTransitionCover [4] [] 0 1
        (fun result => result∈saved_rows_6494) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl
    intro child hChild
    have hMember : child∈saved_rows_4878 := saved_node_4878 child hChild
    exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [4] [] 0 1 0 0 3
    [(4,1,0)] (fun result => result∈saved_rows_6494)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0357 hChildren result hResult

def saved_rows_6495 : List EndpointRow := []

theorem saved_node_6495 :
    PlainNodeCoverage [3,4] [] 0 1 0 1 4 saved_rows_6495 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [4] [] 0 1
        (fun result => result∈saved_rows_6495) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [4] [] 0 1 0 1 4
    [] (fun result => result∈saved_rows_6495)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0360 hChildren result hResult

def saved_rows_6506 : List EndpointRow := []

theorem saved_node_6506 :
    PlainNodeCoverage [3,4] [] 1 0 0 0 4 saved_rows_6506 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [4] [] 1 0
        (fun result => result∈saved_rows_6506) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [4] [] 1 0 0 0 4
    [] (fun result => result∈saved_rows_6506)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0368 hChildren result hResult

def saved_rows_6507 : List EndpointRow := []

theorem saved_node_6507 :
    PlainNodeCoverage [3,4] [] 1 0 0 1 5 saved_rows_6507 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [4] [] 1 0
        (fun result => result∈saved_rows_6507) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [4] [] 1 0 0 1 5
    [] (fun result => result∈saved_rows_6507)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0372 hChildren result hResult

def saved_rows_6509 : List EndpointRow := []

theorem saved_node_6509 :
    PlainNodeCoverage [3,4] [] 1 1 1 0 3 saved_rows_6509 := by
  have hChildren : ∀ e, e∈[(14,0,0)] →
      PrefixTransitionCover [4] [] 1 1
        (fun result => result∈saved_rows_6509) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl
    intro child hChild
    have hMember : child∈saved_rows_4870 := saved_node_4870 child hChild
    exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [4] [] 1 1 1 0 3
    [(14,0,0)] (fun result => result∈saved_rows_6509)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_000 hChildren result hResult

def saved_rows_6510 : List EndpointRow := []

theorem saved_node_6510 :
    PlainNodeCoverage [3,4] [] 1 1 1 1 4 saved_rows_6510 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [4] [] 1 1
        (fun result => result∈saved_rows_6510) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [4] [] 1 1 1 1 4
    [] (fun result => result∈saved_rows_6510)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_001 hChildren result hResult

def saved_rows_6472 : List EndpointRow := []

theorem saved_node_6472 :
    PlainNodeCoverage [9,3,4] [] 0 0 0 0 5 saved_rows_6472 := by
  have hChildren : ∀ e, e∈[(2,0,0),(2,0,1)] →
      PrefixTransitionCover [3,4] [] 0 0
        (fun result => result∈saved_rows_6472) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_6470 := saved_node_6470 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_6471 := saved_node_6471 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 9 [3,4] [] 0 0 0 0 5
    [(2,0,0),(2,0,1)] (fun result => result∈saved_rows_6472)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_006 hChildren result hResult

def saved_rows_6475 : List EndpointRow := []

theorem saved_node_6475 :
    PlainNodeCoverage [9,3,4] [] 0 0 0 1 6 saved_rows_6475 := by
  have hChildren : ∀ e, e∈[(6,1,0),(6,1,1)] →
      PrefixTransitionCover [3,4] [] 0 0
        (fun result => result∈saved_rows_6475) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_6473 := saved_node_6473 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_6474 := saved_node_6474 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 9 [3,4] [] 0 0 0 1 6
    [(6,1,0),(6,1,1)] (fun result => result∈saved_rows_6475)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_007 hChildren result hResult

def saved_rows_6486 : List EndpointRow := []

theorem saved_node_6486 :
    PlainNodeCoverage [9,3,4] [] 1 0 1 0 5 saved_rows_6486 := by
  have hChildren : ∀ e, e∈[(11,1,0),(11,1,1)] →
      PrefixTransitionCover [3,4] [] 1 0
        (fun result => result∈saved_rows_6486) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_6484 := saved_node_6484 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_6485 := saved_node_6485 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 9 [3,4] [] 1 0 1 0 5
    [(11,1,0),(11,1,1)] (fun result => result∈saved_rows_6486)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_014 hChildren result hResult

def saved_rows_6489 : List EndpointRow := []

theorem saved_node_6489 :
    PlainNodeCoverage [9,3,4] [] 1 0 1 1 6 saved_rows_6489 := by
  have hChildren : ∀ e, e∈[(16,0,0),(16,0,1)] →
      PrefixTransitionCover [3,4] [] 1 0
        (fun result => result∈saved_rows_6489) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_6487 := saved_node_6487 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_6488 := saved_node_6488 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 9 [3,4] [] 1 0 1 1 6
    [(16,0,0),(16,0,1)] (fun result => result∈saved_rows_6489)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_015 hChildren result hResult

def saved_rows_6493 : List EndpointRow := []

theorem saved_node_6493 :
    PlainNodeCoverage [9,3,4] [] 1 0 0 0 5 saved_rows_6493 := by
  have hChildren : ∀ e, e∈[(1,1,0),(1,1,1)] →
      PrefixTransitionCover [3,4] [] 1 0
        (fun result => result∈saved_rows_6493) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_6491 := saved_node_6491 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_6492 := saved_node_6492 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 9 [3,4] [] 1 0 0 0 5
    [(1,1,0),(1,1,1)] (fun result => result∈saved_rows_6493)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_016 hChildren result hResult

def saved_rows_6496 : List EndpointRow := []

theorem saved_node_6496 :
    PlainNodeCoverage [9,3,4] [] 1 0 0 1 6 saved_rows_6496 := by
  have hChildren : ∀ e, e∈[(6,0,0),(6,0,1)] →
      PrefixTransitionCover [3,4] [] 1 0
        (fun result => result∈saved_rows_6496) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_6494 := saved_node_6494 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_6495 := saved_node_6495 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 9 [3,4] [] 1 0 0 1 6
    [(6,0,0),(6,0,1)] (fun result => result∈saved_rows_6496)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_017 hChildren result hResult

def saved_rows_6508 : List EndpointRow := []

theorem saved_node_6508 :
    PlainNodeCoverage [9,3,4] [] 0 0 1 0 5 saved_rows_6508 := by
  have hChildren : ∀ e, e∈[(12,0,0),(12,0,1)] →
      PrefixTransitionCover [3,4] [] 0 0
        (fun result => result∈saved_rows_6508) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_6506 := saved_node_6506 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_6507 := saved_node_6507 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 9 [3,4] [] 0 0 1 0 5
    [(12,0,0),(12,0,1)] (fun result => result∈saved_rows_6508)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_023 hChildren result hResult

def saved_rows_6511 : List EndpointRow := []

theorem saved_node_6511 :
    PlainNodeCoverage [9,3,4] [] 0 0 1 1 6 saved_rows_6511 := by
  have hChildren : ∀ e, e∈[(16,1,0),(16,1,1)] →
      PrefixTransitionCover [3,4] [] 0 0
        (fun result => result∈saved_rows_6511) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_6509 := saved_node_6509 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_6510 := saved_node_6510 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 9 [3,4] [] 0 0 1 1 6
    [(16,1,0),(16,1,1)] (fun result => result∈saved_rows_6511)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_024 hChildren result hResult

def saved_rows_6476 : List EndpointRow := []

theorem saved_node_6476 :
    PlainNodeCoverage [15,9,3,4] [] 1 1 0 0 9 saved_rows_6476 := by
  have hChildren : ∀ e, e∈[(2,0,0),(2,0,1)] →
      PrefixTransitionCover [9,3,4] [] 1 1
        (fun result => result∈saved_rows_6476) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_6472 := saved_node_6472 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_6475 := saved_node_6475 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 15 [9,3,4] [] 1 1 0 0 9
    [(2,0,0),(2,0,1)] (fun result => result∈saved_rows_6476)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0281 hChildren result hResult

def saved_rows_6490 : List EndpointRow := []

theorem saved_node_6490 :
    PlainNodeCoverage [15,9,3,4] [] 0 1 1 0 9 saved_rows_6490 := by
  have hChildren : ∀ e, e∈[(12,1,0),(12,1,1)] →
      PrefixTransitionCover [9,3,4] [] 0 1
        (fun result => result∈saved_rows_6490) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_6486 := saved_node_6486 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_6489 := saved_node_6489 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 15 [9,3,4] [] 0 1 1 0 9
    [(12,1,0),(12,1,1)] (fun result => result∈saved_rows_6490)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0271 hChildren result hResult

def saved_rows_6497 : List EndpointRow := []

theorem saved_node_6497 :
    PlainNodeCoverage [15,9,3,4] [] 1 1 1 0 9 saved_rows_6497 := by
  have hChildren : ∀ e, e∈[(12,0,0),(12,0,1)] →
      PrefixTransitionCover [9,3,4] [] 1 1
        (fun result => result∈saved_rows_6497) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_6493 := saved_node_6493 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_6496 := saved_node_6496 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 15 [9,3,4] [] 1 1 1 0 9
    [(12,0,0),(12,0,1)] (fun result => result∈saved_rows_6497)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0284 hChildren result hResult

def saved_rows_6512 : List EndpointRow := []

theorem saved_node_6512 :
    PlainNodeCoverage [15,9,3,4] [] 0 1 0 0 9 saved_rows_6512 := by
  have hChildren : ∀ e, e∈[(2,1,0),(2,1,1)] →
      PrefixTransitionCover [9,3,4] [] 0 1
        (fun result => result∈saved_rows_6512) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_6508 := saved_node_6508 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_6511 := saved_node_6511 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 15 [9,3,4] [] 0 1 0 0 9
    [(2,1,0),(2,1,1)] (fun result => result∈saved_rows_6512)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0269 hChildren result hResult

def saved_rows_6467 : List EndpointRow := []

theorem saved_node_6467 :
    PlainNodeCoverage [5,15,9,3,4] [] 1 0 0 0 6 saved_rows_6467 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [15,9,3,4] [] 1 0
        (fun result => result∈saved_rows_6467) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,9,3,4] [] 1 0 0 0 6
    [] (fun result => result∈saved_rows_6467)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_003 hChildren result hResult

def saved_rows_6468 : List EndpointRow := []

theorem saved_node_6468 :
    PlainNodeCoverage [5,15,9,3,4] [] 1 0 0 1 7 saved_rows_6468 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [15,9,3,4] [] 1 0
        (fun result => result∈saved_rows_6468) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,9,3,4] [] 1 0 0 1 7
    [] (fun result => result∈saved_rows_6468)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_004 hChildren result hResult

def saved_rows_6477 : List EndpointRow := []

theorem saved_node_6477 :
    PlainNodeCoverage [5,15,9,3,4] [] 1 1 1 0 5 saved_rows_6477 := by
  have hChildren : ∀ e, e∈[(14,0,0)] →
      PrefixTransitionCover [15,9,3,4] [] 1 1
        (fun result => result∈saved_rows_6477) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl
    intro child hChild
    have hMember : child∈saved_rows_6476 := saved_node_6476 child hChild
    exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,9,3,4] [] 1 1 1 0 5
    [(14,0,0)] (fun result => result∈saved_rows_6477)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_008 hChildren result hResult

def saved_rows_6478 : List EndpointRow := []

theorem saved_node_6478 :
    PlainNodeCoverage [5,15,9,3,4] [] 1 1 1 1 6 saved_rows_6478 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [15,9,3,4] [] 1 1
        (fun result => result∈saved_rows_6478) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,9,3,4] [] 1 1 1 1 6
    [] (fun result => result∈saved_rows_6478)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_009 hChildren result hResult

def saved_rows_6481 : List EndpointRow := []

theorem saved_node_6481 :
    PlainNodeCoverage [5,15,9,3,4] [] 0 0 0 0 6 saved_rows_6481 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [15,9,3,4] [] 0 0
        (fun result => result∈saved_rows_6481) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,9,3,4] [] 0 0 0 0 6
    [] (fun result => result∈saved_rows_6481)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_011 hChildren result hResult

def saved_rows_6482 : List EndpointRow := []

theorem saved_node_6482 :
    PlainNodeCoverage [5,15,9,3,4] [] 0 0 0 1 7 saved_rows_6482 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [15,9,3,4] [] 0 0
        (fun result => result∈saved_rows_6482) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,9,3,4] [] 0 0 0 1 7
    [] (fun result => result∈saved_rows_6482)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_012 hChildren result hResult

def saved_rows_6498 : List EndpointRow := []

theorem saved_node_6498 :
    PlainNodeCoverage [5,15,9,3,4] [] 0 1 1 0 5 saved_rows_6498 := by
  have hChildren : ∀ e, e∈[(9,1,0),(14,1,0)] →
      PrefixTransitionCover [15,9,3,4] [] 0 1
        (fun result => result∈saved_rows_6498) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_6490 := saved_node_6490 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_6497 := saved_node_6497 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,9,3,4] [] 0 1 1 0 5
    [(9,1,0),(14,1,0)] (fun result => result∈saved_rows_6498)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_018 hChildren result hResult

def saved_rows_6499 : List EndpointRow := []

theorem saved_node_6499 :
    PlainNodeCoverage [5,15,9,3,4] [] 0 1 1 1 6 saved_rows_6499 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [15,9,3,4] [] 0 1
        (fun result => result∈saved_rows_6499) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,9,3,4] [] 0 1 1 1 6
    [] (fun result => result∈saved_rows_6499)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_019 hChildren result hResult

def saved_rows_6503 : List EndpointRow := []

theorem saved_node_6503 :
    PlainNodeCoverage [5,15,9,3,4] [] 1 0 1 0 6 saved_rows_6503 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [15,9,3,4] [] 1 0
        (fun result => result∈saved_rows_6503) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,9,3,4] [] 1 0 1 0 6
    [] (fun result => result∈saved_rows_6503)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_021 hChildren result hResult

def saved_rows_6504 : List EndpointRow := []

theorem saved_node_6504 :
    PlainNodeCoverage [5,15,9,3,4] [] 1 0 1 1 7 saved_rows_6504 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [15,9,3,4] [] 1 0
        (fun result => result∈saved_rows_6504) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,9,3,4] [] 1 0 1 1 7
    [] (fun result => result∈saved_rows_6504)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_022 hChildren result hResult

def saved_rows_6513 : List EndpointRow := []

theorem saved_node_6513 :
    PlainNodeCoverage [5,15,9,3,4] [] 1 1 0 0 5 saved_rows_6513 := by
  have hChildren : ∀ e, e∈[(4,0,0),(9,0,0)] →
      PrefixTransitionCover [15,9,3,4] [] 1 1
        (fun result => result∈saved_rows_6513) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_6512 := saved_node_6512 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_6476 := saved_node_6476 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,9,3,4] [] 1 1 0 0 5
    [(4,0,0),(9,0,0)] (fun result => result∈saved_rows_6513)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_025 hChildren result hResult

def saved_rows_6514 : List EndpointRow := []

theorem saved_node_6514 :
    PlainNodeCoverage [5,15,9,3,4] [] 1 1 0 1 6 saved_rows_6514 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [15,9,3,4] [] 1 1
        (fun result => result∈saved_rows_6514) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,9,3,4] [] 1 1 0 1 6
    [] (fun result => result∈saved_rows_6514)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_026 hChildren result hResult

def saved_rows_6517 : List EndpointRow := []

theorem saved_node_6517 :
    PlainNodeCoverage [5,15,9,3,4] [] 0 0 1 0 6 saved_rows_6517 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [15,9,3,4] [] 0 0
        (fun result => result∈saved_rows_6517) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,9,3,4] [] 0 0 1 0 6
    [] (fun result => result∈saved_rows_6517)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_027 hChildren result hResult

def saved_rows_6518 : List EndpointRow := []

theorem saved_node_6518 :
    PlainNodeCoverage [5,15,9,3,4] [] 0 0 1 1 7 saved_rows_6518 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [15,9,3,4] [] 0 0
        (fun result => result∈saved_rows_6518) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,9,3,4] [] 0 0 1 1 7
    [] (fun result => result∈saved_rows_6518)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_028 hChildren result hResult

def saved_rows_6520 : List EndpointRow := []

theorem saved_node_6520 :
    PlainNodeCoverage [5,15,9,3,4] [] 0 1 0 0 5 saved_rows_6520 := by
  have hChildren : ∀ e, e∈[(4,1,0)] →
      PrefixTransitionCover [15,9,3,4] [] 0 1
        (fun result => result∈saved_rows_6520) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl
    intro child hChild
    have hMember : child∈saved_rows_6490 := saved_node_6490 child hChild
    exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,9,3,4] [] 0 1 0 0 5
    [(4,1,0)] (fun result => result∈saved_rows_6520)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_029 hChildren result hResult

def saved_rows_6521 : List EndpointRow := []

theorem saved_node_6521 :
    PlainNodeCoverage [5,15,9,3,4] [] 0 1 0 1 6 saved_rows_6521 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [15,9,3,4] [] 0 1
        (fun result => result∈saved_rows_6521) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,9,3,4] [] 0 1 0 1 6
    [] (fun result => result∈saved_rows_6521)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_030 hChildren result hResult

def saved_rows_6469 : List EndpointRow := []

theorem saved_node_6469 :
    PlainNodeCoverage [13,5,15,9,3,4] [] 0 0 1 0 7 saved_rows_6469 := by
  have hChildren : ∀ e, e∈[(13,0,0),(13,0,1)] →
      PrefixTransitionCover [5,15,9,3,4] [] 0 0
        (fun result => result∈saved_rows_6469) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_6467 := saved_node_6467 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_6468 := saved_node_6468 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,9,3,4] [] 0 0 1 0 7
    [(13,0,0),(13,0,1)] (fun result => result∈saved_rows_6469)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_005 hChildren result hResult

def saved_rows_6479 : List EndpointRow := []

theorem saved_node_6479 :
    PlainNodeCoverage [13,5,15,9,3,4] [] 0 0 1 1 8 saved_rows_6479 := by
  have hChildren : ∀ e, e∈[(17,1,0),(17,1,1)] →
      PrefixTransitionCover [5,15,9,3,4] [] 0 0
        (fun result => result∈saved_rows_6479) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_6477 := saved_node_6477 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_6478 := saved_node_6478 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,9,3,4] [] 0 0 1 1 8
    [(17,1,0),(17,1,1)] (fun result => result∈saved_rows_6479)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_010 hChildren result hResult

def saved_rows_6483 : List EndpointRow := []

theorem saved_node_6483 :
    PlainNodeCoverage [13,5,15,9,3,4] [] 0 1 0 0 6 saved_rows_6483 := by
  have hChildren : ∀ e, e∈[(3,0,0),(3,0,1)] →
      PrefixTransitionCover [5,15,9,3,4] [] 0 1
        (fun result => result∈saved_rows_6483) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_6481 := saved_node_6481 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_6482 := saved_node_6482 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,9,3,4] [] 0 1 0 0 6
    [(3,0,0),(3,0,1)] (fun result => result∈saved_rows_6483)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_013 hChildren result hResult

def saved_rows_6500 : List EndpointRow := []

theorem saved_node_6500 :
    PlainNodeCoverage [13,5,15,9,3,4] [] 0 1 0 1 7 saved_rows_6500 := by
  have hChildren : ∀ e, e∈[(7,1,0),(7,1,1)] →
      PrefixTransitionCover [5,15,9,3,4] [] 0 1
        (fun result => result∈saved_rows_6500) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_6498 := saved_node_6498 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_6499 := saved_node_6499 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,9,3,4] [] 0 1 0 1 7
    [(7,1,0),(7,1,1)] (fun result => result∈saved_rows_6500)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_020 hChildren result hResult

def saved_rows_6505 : List EndpointRow := []

theorem saved_node_6505 :
    PlainNodeCoverage [13,5,15,9,3,4] [] 1 0 1 0 7 saved_rows_6505 := by
  have hChildren : ∀ e, e∈[(12,1,0),(12,1,1)] →
      PrefixTransitionCover [5,15,9,3,4] [] 1 0
        (fun result => result∈saved_rows_6505) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_6503 := saved_node_6503 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_6504 := saved_node_6504 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,9,3,4] [] 1 0 1 0 7
    [(12,1,0),(12,1,1)] (fun result => result∈saved_rows_6505)
    UniformCapLeftTailDynamics.Q7Query2174Cells02.cell_076 hChildren result hResult

def saved_rows_6515 : List EndpointRow := []

theorem saved_node_6515 :
    PlainNodeCoverage [13,5,15,9,3,4] [] 1 0 1 1 8 saved_rows_6515 := by
  have hChildren : ∀ e, e∈[(17,0,0),(17,0,1)] →
      PrefixTransitionCover [5,15,9,3,4] [] 1 0
        (fun result => result∈saved_rows_6515) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_6513 := saved_node_6513 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_6514 := saved_node_6514 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,9,3,4] [] 1 0 1 1 8
    [(17,0,0),(17,0,1)] (fun result => result∈saved_rows_6515)
    UniformCapLeftTailDynamics.Q7Query2174Cells02.cell_089 hChildren result hResult

def saved_rows_6519 : List EndpointRow := []

theorem saved_node_6519 :
    PlainNodeCoverage [13,5,15,9,3,4] [] 1 1 0 0 6 saved_rows_6519 := by
  have hChildren : ∀ e, e∈[(2,1,0),(2,1,1)] →
      PrefixTransitionCover [5,15,9,3,4] [] 1 1
        (fun result => result∈saved_rows_6519) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_6517 := saved_node_6517 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_6518 := saved_node_6518 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,9,3,4] [] 1 1 0 0 6
    [(2,1,0),(2,1,1)] (fun result => result∈saved_rows_6519)
    UniformCapLeftTailDynamics.Q7Query2174Cells02.cell_095 hChildren result hResult

def saved_rows_6522 : List EndpointRow := []

theorem saved_node_6522 :
    PlainNodeCoverage [13,5,15,9,3,4] [] 1 1 0 1 7 saved_rows_6522 := by
  have hChildren : ∀ e, e∈[(7,0,0),(7,0,1)] →
      PrefixTransitionCover [5,15,9,3,4] [] 1 1
        (fun result => result∈saved_rows_6522) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_6520 := saved_node_6520 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_6521 := saved_node_6521 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,9,3,4] [] 1 1 0 1 7
    [(7,0,0),(7,0,1)] (fun result => result∈saved_rows_6522)
    UniformCapLeftTailDynamics.Q7Query2174Cells02.cell_100 hChildren result hResult

def saved_rows_6526 : List EndpointRow := []

theorem saved_node_6526 :
    PlainNodeCoverage [13,5,15,9,3,4] [] 0 0 0 0 7 saved_rows_6526 := by
  have hChildren : ∀ e, e∈[(3,0,0),(3,0,1)] →
      PrefixTransitionCover [5,15,9,3,4] [] 0 0
        (fun result => result∈saved_rows_6526) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_6481 := saved_node_6481 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_6482 := saved_node_6482 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,9,3,4] [] 0 0 0 0 7
    [(3,0,0),(3,0,1)] (fun result => result∈saved_rows_6526)
    UniformCapLeftTailDynamics.Q7Query2174Cells03.cell_196 hChildren result hResult

def saved_rows_6527 : List EndpointRow := []

theorem saved_node_6527 :
    PlainNodeCoverage [13,5,15,9,3,4] [] 0 0 0 1 8 saved_rows_6527 := by
  have hChildren : ∀ e, e∈[(7,1,0),(7,1,1)] →
      PrefixTransitionCover [5,15,9,3,4] [] 0 0
        (fun result => result∈saved_rows_6527) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_6498 := saved_node_6498 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_6499 := saved_node_6499 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,9,3,4] [] 0 0 0 1 8
    [(7,1,0),(7,1,1)] (fun result => result∈saved_rows_6527)
    UniformCapLeftTailDynamics.Q7Query2174Cells03.cell_211 hChildren result hResult

def saved_rows_6529 : List EndpointRow := []

theorem saved_node_6529 :
    PlainNodeCoverage [13,5,15,9,3,4] [] 0 1 1 0 6 saved_rows_6529 := by
  have hChildren : ∀ e, e∈[(13,0,0),(13,0,1)] →
      PrefixTransitionCover [5,15,9,3,4] [] 0 1
        (fun result => result∈saved_rows_6529) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_6467 := saved_node_6467 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_6468 := saved_node_6468 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,9,3,4] [] 0 1 1 0 6
    [(13,0,0),(13,0,1)] (fun result => result∈saved_rows_6529)
    UniformCapLeftTailDynamics.Q7Query2174Cells03.cell_219 hChildren result hResult

def saved_rows_6530 : List EndpointRow := []

theorem saved_node_6530 :
    PlainNodeCoverage [13,5,15,9,3,4] [] 0 1 1 1 7 saved_rows_6530 := by
  have hChildren : ∀ e, e∈[(17,1,0),(17,1,1)] →
      PrefixTransitionCover [5,15,9,3,4] [] 0 1
        (fun result => result∈saved_rows_6530) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_6477 := saved_node_6477 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_6478 := saved_node_6478 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,9,3,4] [] 0 1 1 1 7
    [(17,1,0),(17,1,1)] (fun result => result∈saved_rows_6530)
    UniformCapLeftTailDynamics.Q7Query2174Cells03.cell_226 hChildren result hResult

def saved_rows_6533 : List EndpointRow := []

theorem saved_node_6533 :
    PlainNodeCoverage [13,5,15,9,3,4] [] 1 0 0 0 7 saved_rows_6533 := by
  have hChildren : ∀ e, e∈[(2,1,0),(2,1,1)] →
      PrefixTransitionCover [5,15,9,3,4] [] 1 0
        (fun result => result∈saved_rows_6533) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_6517 := saved_node_6517 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_6518 := saved_node_6518 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,9,3,4] [] 1 0 0 0 7
    [(2,1,0),(2,1,1)] (fun result => result∈saved_rows_6533)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_031 hChildren result hResult

def saved_rows_6534 : List EndpointRow := []

theorem saved_node_6534 :
    PlainNodeCoverage [13,5,15,9,3,4] [] 1 0 0 1 8 saved_rows_6534 := by
  have hChildren : ∀ e, e∈[(7,0,0),(7,0,1)] →
      PrefixTransitionCover [5,15,9,3,4] [] 1 0
        (fun result => result∈saved_rows_6534) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_6520 := saved_node_6520 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_6521 := saved_node_6521 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,9,3,4] [] 1 0 0 1 8
    [(7,0,0),(7,0,1)] (fun result => result∈saved_rows_6534)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_032 hChildren result hResult

def saved_rows_6536 : List EndpointRow := []

theorem saved_node_6536 :
    PlainNodeCoverage [13,5,15,9,3,4] [] 1 1 1 0 6 saved_rows_6536 := by
  have hChildren : ∀ e, e∈[(12,1,0),(12,1,1)] →
      PrefixTransitionCover [5,15,9,3,4] [] 1 1
        (fun result => result∈saved_rows_6536) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_6503 := saved_node_6503 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_6504 := saved_node_6504 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,9,3,4] [] 1 1 1 0 6
    [(12,1,0),(12,1,1)] (fun result => result∈saved_rows_6536)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_033 hChildren result hResult

def saved_rows_6537 : List EndpointRow := []

theorem saved_node_6537 :
    PlainNodeCoverage [13,5,15,9,3,4] [] 1 1 1 1 7 saved_rows_6537 := by
  have hChildren : ∀ e, e∈[(17,0,0),(17,0,1)] →
      PrefixTransitionCover [5,15,9,3,4] [] 1 1
        (fun result => result∈saved_rows_6537) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_6513 := saved_node_6513 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_6514 := saved_node_6514 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,9,3,4] [] 1 1 1 1 7
    [(17,0,0),(17,0,1)] (fun result => result∈saved_rows_6537)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_034 hChildren result hResult

def saved_rows_6480 : List EndpointRow := []

theorem saved_node_6480 :
    PlainNodeCoverage [10,13,5,15,9,3,4] [] 0 0 0 0 3 saved_rows_6480 := by
  have hChildren : ∀ e, e∈[(3,1,0),(3,1,1)] →
      PrefixTransitionCover [13,5,15,9,3,4] [] 0 0
        (fun result => result∈saved_rows_6480) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_6469 := saved_node_6469 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_6479 := saved_node_6479 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [13,5,15,9,3,4] [] 0 0 0 0 3
    [(3,1,0),(3,1,1)] (fun result => result∈saved_rows_6480)
    UniformCapLeftTailDynamics.Q7Query2475Cells01.cell_036 hChildren result hResult

def saved_rows_6501 : List EndpointRow := []

theorem saved_node_6501 :
    PlainNodeCoverage [10,13,5,15,9,3,4] [] 0 0 0 1 4 saved_rows_6501 := by
  have hChildren : ∀ e, e∈[(8,0,0),(8,0,1)] →
      PrefixTransitionCover [13,5,15,9,3,4] [] 0 0
        (fun result => result∈saved_rows_6501) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_6483 := saved_node_6483 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_6500 := saved_node_6500 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [13,5,15,9,3,4] [] 0 0 0 1 4
    [(8,0,0),(8,0,1)] (fun result => result∈saved_rows_6501)
    UniformCapLeftTailDynamics.Q7Query2475Cells01.cell_039 hChildren result hResult

def saved_rows_6516 : List EndpointRow := []

theorem saved_node_6516 :
    PlainNodeCoverage [10,13,5,15,9,3,4] [] 0 1 1 0 2 saved_rows_6516 := by
  have hChildren : ∀ e, e∈[(13,1,0),(13,1,1)] →
      PrefixTransitionCover [13,5,15,9,3,4] [] 0 1
        (fun result => result∈saved_rows_6516) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_6505 := saved_node_6505 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_6515 := saved_node_6515 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [13,5,15,9,3,4] [] 0 1 1 0 2
    [(13,1,0),(13,1,1)] (fun result => result∈saved_rows_6516)
    UniformCapLeftTailDynamics.Q7Query2475Cells01.cell_042 hChildren result hResult

def saved_rows_6523 : List EndpointRow := []

theorem saved_node_6523 :
    PlainNodeCoverage [10,13,5,15,9,3,4] [] 0 1 1 1 3 saved_rows_6523 := by
  have hChildren : ∀ e, e∈[(18,0,0),(18,0,1)] →
      PrefixTransitionCover [13,5,15,9,3,4] [] 0 1
        (fun result => result∈saved_rows_6523) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_6519 := saved_node_6519 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_6522 := saved_node_6522 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [13,5,15,9,3,4] [] 0 1 1 1 3
    [(18,0,0),(18,0,1)] (fun result => result∈saved_rows_6523)
    UniformCapLeftTailDynamics.Q7Query2475Cells01.cell_045 hChildren result hResult

def saved_rows_6528 : List EndpointRow := []

theorem saved_node_6528 :
    PlainNodeCoverage [10,13,5,15,9,3,4] [] 1 0 0 0 3 saved_rows_6528 := by
  have hChildren : ∀ e, e∈[(3,0,0),(3,0,1)] →
      PrefixTransitionCover [13,5,15,9,3,4] [] 1 0
        (fun result => result∈saved_rows_6528) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_6526 := saved_node_6526 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_6527 := saved_node_6527 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [13,5,15,9,3,4] [] 1 0 0 0 3
    [(3,0,0),(3,0,1)] (fun result => result∈saved_rows_6528)
    UniformCapLeftTailDynamics.Q7Query2475Cells01.cell_029 hChildren result hResult

def saved_rows_6531 : List EndpointRow := []

theorem saved_node_6531 :
    PlainNodeCoverage [10,13,5,15,9,3,4] [] 1 0 0 1 4 saved_rows_6531 := by
  have hChildren : ∀ e, e∈[(7,1,0),(7,1,1)] →
      PrefixTransitionCover [13,5,15,9,3,4] [] 1 0
        (fun result => result∈saved_rows_6531) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_6529 := saved_node_6529 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_6530 := saved_node_6530 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [13,5,15,9,3,4] [] 1 0 0 1 4
    [(7,1,0),(7,1,1)] (fun result => result∈saved_rows_6531)
    UniformCapLeftTailDynamics.Q7Query2475Cells01.cell_030 hChildren result hResult

def saved_rows_6535 : List EndpointRow := []

theorem saved_node_6535 :
    PlainNodeCoverage [10,13,5,15,9,3,4] [] 1 1 1 0 2 saved_rows_6535 := by
  have hChildren : ∀ e, e∈[(13,0,0),(13,0,1)] →
      PrefixTransitionCover [13,5,15,9,3,4] [] 1 1
        (fun result => result∈saved_rows_6535) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_6533 := saved_node_6533 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_6534 := saved_node_6534 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [13,5,15,9,3,4] [] 1 1 1 0 2
    [(13,0,0),(13,0,1)] (fun result => result∈saved_rows_6535)
    UniformCapLeftTailDynamics.Q7Query2475Cells01.cell_031 hChildren result hResult

def saved_rows_6538 : List EndpointRow := []

theorem saved_node_6538 :
    PlainNodeCoverage [10,13,5,15,9,3,4] [] 1 1 1 1 3 saved_rows_6538 := by
  have hChildren : ∀ e, e∈[(17,1,0),(17,1,1)] →
      PrefixTransitionCover [13,5,15,9,3,4] [] 1 1
        (fun result => result∈saved_rows_6538) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_6536 := saved_node_6536 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_6537 := saved_node_6537 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [13,5,15,9,3,4] [] 1 1 1 1 3
    [(17,1,0),(17,1,1)] (fun result => result∈saved_rows_6538)
    UniformCapLeftTailDynamics.Q7Query2475Cells01.cell_032 hChildren result hResult

def saved_rows_6502 : List EndpointRow := []

theorem saved_node_6502 :
    PlainNodeCoverage [10,10,13,5,15,9,3,4] [] 1 0 0 0 7 saved_rows_6502 := by
  have hChildren : ∀ e, e∈[(1,0,0),(1,0,1)] →
      PrefixTransitionCover [10,13,5,15,9,3,4] [] 1 0
        (fun result => result∈saved_rows_6502) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_6480 := saved_node_6480 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_6501 := saved_node_6501 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [10,13,5,15,9,3,4] [] 1 0 0 0 7
    [(1,0,0),(1,0,1)] (fun result => result∈saved_rows_6502)
    UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1264 hChildren result hResult

def saved_rows_6524 : List EndpointRow := []

theorem saved_node_6524 :
    PlainNodeCoverage [10,10,13,5,15,9,3,4] [] 1 0 0 1 8 saved_rows_6524 := by
  have hChildren : ∀ e, e∈[(5,1,0),(5,1,1)] →
      PrefixTransitionCover [10,13,5,15,9,3,4] [] 1 0
        (fun result => result∈saved_rows_6524) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_6516 := saved_node_6516 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_6523 := saved_node_6523 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [10,13,5,15,9,3,4] [] 1 0 0 1 8
    [(5,1,0),(5,1,1)] (fun result => result∈saved_rows_6524)
    UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1265 hChildren result hResult

def saved_rows_6532 : List EndpointRow := []

theorem saved_node_6532 :
    PlainNodeCoverage [10,10,13,5,15,9,3,4] [] 1 1 1 0 6 saved_rows_6532 := by
  have hChildren : ∀ e, e∈[(11,0,0),(11,0,1)] →
      PrefixTransitionCover [10,13,5,15,9,3,4] [] 1 1
        (fun result => result∈saved_rows_6532) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_6528 := saved_node_6528 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_6531 := saved_node_6531 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [10,13,5,15,9,3,4] [] 1 1 1 0 6
    [(11,0,0),(11,0,1)] (fun result => result∈saved_rows_6532)
    UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1267 hChildren result hResult

def saved_rows_6539 : List EndpointRow := []

theorem saved_node_6539 :
    PlainNodeCoverage [10,10,13,5,15,9,3,4] [] 1 1 1 1 7 saved_rows_6539 := by
  have hChildren : ∀ e, e∈[(15,1,0),(15,1,1)] →
      PrefixTransitionCover [10,13,5,15,9,3,4] [] 1 1
        (fun result => result∈saved_rows_6539) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_6535 := saved_node_6535 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_6538 := saved_node_6538 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [10,13,5,15,9,3,4] [] 1 1 1 1 7
    [(15,1,0),(15,1,1)] (fun result => result∈saved_rows_6539)
    UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1268 hChildren result hResult

def saved_rows_6525 : List EndpointRow := []

theorem saved_node_6525 :
    PlainNodeCoverage [7,10,10,13,5,15,9,3,4] [] 1 0 1 0 0 saved_rows_6525 := by
  have hChildren : ∀ e, e∈[(13,0,0),(13,0,1)] →
      PrefixTransitionCover [10,10,13,5,15,9,3,4] [] 1 0
        (fun result => result∈saved_rows_6525) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_6502 := saved_node_6502 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_6524 := saved_node_6524 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 7 [10,10,13,5,15,9,3,4] [] 1 0 1 0 0
    [(13,0,0),(13,0,1)] (fun result => result∈saved_rows_6525)
    UniformCapLeftTailDynamics.Q7Query2475Cells03.cell_178 hChildren result hResult

def saved_rows_6540 : List EndpointRow := []

theorem saved_node_6540 :
    PlainNodeCoverage [7,10,10,13,5,15,9,3,4] [] 1 0 1 1 1 saved_rows_6540 := by
  have hChildren : ∀ e, e∈[(17,1,0),(17,1,1)] →
      PrefixTransitionCover [10,10,13,5,15,9,3,4] [] 1 0
        (fun result => result∈saved_rows_6540) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_6532 := saved_node_6532 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_6539 := saved_node_6539 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 7 [10,10,13,5,15,9,3,4] [] 1 0 1 1 1
    [(17,1,0),(17,1,1)] (fun result => result∈saved_rows_6540)
    UniformCapLeftTailDynamics.Q7Query2475Cells03.cell_179 hChildren result hResult

def saved_rows_6541 : List EndpointRow := []

theorem saved_node_6541 :
    PlainNodeCoverage [2,7,10,10,13,5,15,9,3,4] [] 1 0 1 0 2 saved_rows_6541 := by
  have hChildren : ∀ e, e∈[(9,1,0),(9,1,1)] →
      PrefixTransitionCover [7,10,10,13,5,15,9,3,4] [] 1 0
        (fun result => result∈saved_rows_6541) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_6525 := saved_node_6525 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_6540 := saved_node_6540 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 2 [7,10,10,13,5,15,9,3,4] [] 1 0 1 0 2
    [(9,1,0),(9,1,1)] (fun result => result∈saved_rows_6541)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_035 hChildren result hResult

def saved_rows_6542 : List EndpointRow := []

theorem saved_node_6542 :
    PlainNodeCoverage [2,7,10,10,13,5,15,9,3,4] [] 1 0 1 1 3 saved_rows_6542 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [7,10,10,13,5,15,9,3,4] [] 1 0
        (fun result => result∈saved_rows_6542) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 2 [7,10,10,13,5,15,9,3,4] [] 1 0 1 1 3
    [] (fun result => result∈saved_rows_6542)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_036 hChildren result hResult

def savedTarget : List Nat := [2,7,10,10,13,5,15,9,3,4]

def savedRawRows : List EndpointRow := []

theorem saved_raw_coverage :
    ∀ result, result∈invWithPorts savedTarget [] 1 1 2 → result∈savedRawRows := by
  exact inv_with_ports_cover savedTarget [] 1 1 2 (fun result => result∈savedRawRows)
    (by intro result hResult; exact saved_node_6541 result hResult)
    (by intro result hResult; exact saved_node_6542 result hResult)

theorem saved_query652_impossible (result : EndpointRow)
    (hResult : result∈invWithPorts savedTarget [] 1 1 2) : False := by
  exact List.not_mem_nil (saved_raw_coverage result hResult)


#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_4869
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_4870
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_4878
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_4894
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6470
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6471
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6473
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6474
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6484
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6485
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6487
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6488
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6491
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6492
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6494
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6495
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6506
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6507
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6509
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6510
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6472
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6475
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6486
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6489
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6493
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6496
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6508
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6511
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6476
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6490
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6497
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6512
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6467
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6468
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6477
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6478
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6481
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6482
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6498
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6499
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6503
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6504
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6513
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6514
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6517
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6518
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6520
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6521
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6469
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6479
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6483
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6500
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6505
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6515
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6519
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6522
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6526
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6527
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6529
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6530
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6533
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6534
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6536
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6537
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6480
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6501
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6516
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6523
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6528
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6531
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6535
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6538
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6502
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6524
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6532
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6539
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6525
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6540
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6541
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_node_6542
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_raw_coverage
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery652EmptyCoverage.saved_query652_impossible
end PhaseElevenQuery652EmptyCoverage
end UniformCapLeftTailDynamics
