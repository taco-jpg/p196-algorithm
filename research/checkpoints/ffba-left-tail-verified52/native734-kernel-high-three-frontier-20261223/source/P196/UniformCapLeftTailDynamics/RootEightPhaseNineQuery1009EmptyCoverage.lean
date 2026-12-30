import P196.UniformCapLeftTailDynamics.RootEightCarryAnnotatedFilteredDAGCoverage
import P196.UniformCapLeftTailDynamics.RootEightClosingSavedEndpointRestrictionLocal02
import P196.UniformCapLeftTailDynamics.RootEightClosingSavedEndpointRestrictionLocal03
import P196.UniformCapLeftTailDynamics.RootEightClosingSavedEndpointRestrictionLocal05
import P196.UniformCapLeftTailDynamics.RootEightPhaseElevenQuery1768Cells
import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenQuery2174Cells02
import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenQuery2475Cells02

/-! Complete original saved DAG coverage. Node IDs, edge order, endpoint ports, and multiplicity are retained. Closed row-list inclusion, the finite terminal filter, and new one-cell equalities are isolated; no recursive inverse is reduced by a certificate. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open CarryAnnotatedPrefixInverse CarryAnnotatedDAGCoverage
open CarryAnnotatedFilteredDAGCoverage TerminalSixteenExactReversePrefixBounds
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace Q9Query1009EmptyCoverage

def saved_rows_10472 : List EndpointRow := []

theorem saved_node_10472 :
    PlainNodeCoverage [14,14] [] 0 0 1 0 3 saved_rows_10472 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [14] [] 0 0
        (fun result => result∈saved_rows_10472) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 14 [14] [] 0 0 1 0 3
    [] (fun result => result∈saved_rows_10472)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_037 hChildren result hResult

def saved_rows_10473 : List EndpointRow := []

theorem saved_node_10473 :
    PlainNodeCoverage [14,14] [] 0 0 1 1 4 saved_rows_10473 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [14] [] 0 0
        (fun result => result∈saved_rows_10473) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 14 [14] [] 0 0 1 1 4
    [] (fun result => result∈saved_rows_10473)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_038 hChildren result hResult

def saved_rows_10475 : List EndpointRow := []

theorem saved_node_10475 :
    PlainNodeCoverage [14,14] [] 0 1 0 0 2 saved_rows_10475 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [14] [] 0 1
        (fun result => result∈saved_rows_10475) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 14 [14] [] 0 1 0 0 2
    [] (fun result => result∈saved_rows_10475)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_039 hChildren result hResult

def saved_rows_10476 : List EndpointRow := []

theorem saved_node_10476 :
    PlainNodeCoverage [14,14] [] 0 1 0 1 3 saved_rows_10476 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [14] [] 0 1
        (fun result => result∈saved_rows_10476) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 14 [14] [] 0 1 0 1 3
    [] (fun result => result∈saved_rows_10476)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_040 hChildren result hResult

def saved_rows_10479 : List EndpointRow := []

theorem saved_node_10479 :
    PlainNodeCoverage [14,14] [] 1 0 1 0 3 saved_rows_10479 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [14] [] 1 0
        (fun result => result∈saved_rows_10479) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 14 [14] [] 1 0 1 0 3
    [] (fun result => result∈saved_rows_10479)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_041 hChildren result hResult

def saved_rows_10480 : List EndpointRow := []

theorem saved_node_10480 :
    PlainNodeCoverage [14,14] [] 1 0 1 1 4 saved_rows_10480 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [14] [] 1 0
        (fun result => result∈saved_rows_10480) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 14 [14] [] 1 0 1 1 4
    [] (fun result => result∈saved_rows_10480)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_042 hChildren result hResult

def saved_rows_10482 : List EndpointRow := []

theorem saved_node_10482 :
    PlainNodeCoverage [14,14] [] 1 1 0 0 2 saved_rows_10482 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [14] [] 1 1
        (fun result => result∈saved_rows_10482) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 14 [14] [] 1 1 0 0 2
    [] (fun result => result∈saved_rows_10482)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_043 hChildren result hResult

def saved_rows_10483 : List EndpointRow := []

theorem saved_node_10483 :
    PlainNodeCoverage [14,14] [] 1 1 0 1 3 saved_rows_10483 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [14] [] 1 1
        (fun result => result∈saved_rows_10483) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 14 [14] [] 1 1 0 1 3
    [] (fun result => result∈saved_rows_10483)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_044 hChildren result hResult

def saved_rows_10494 : List EndpointRow := []

theorem saved_node_10494 :
    PlainNodeCoverage [14,14] [] 0 0 0 0 3 saved_rows_10494 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [14] [] 0 0
        (fun result => result∈saved_rows_10494) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 14 [14] [] 0 0 0 0 3
    [] (fun result => result∈saved_rows_10494)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_046 hChildren result hResult

def saved_rows_10495 : List EndpointRow := []

theorem saved_node_10495 :
    PlainNodeCoverage [14,14] [] 0 0 0 1 4 saved_rows_10495 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [14] [] 0 0
        (fun result => result∈saved_rows_10495) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 14 [14] [] 0 0 0 1 4
    [] (fun result => result∈saved_rows_10495)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_047 hChildren result hResult

def saved_rows_10497 : List EndpointRow := []

theorem saved_node_10497 :
    PlainNodeCoverage [14,14] [] 0 1 1 0 2 saved_rows_10497 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [14] [] 0 1
        (fun result => result∈saved_rows_10497) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 14 [14] [] 0 1 1 0 2
    [] (fun result => result∈saved_rows_10497)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_048 hChildren result hResult

def saved_rows_10498 : List EndpointRow := []

theorem saved_node_10498 :
    PlainNodeCoverage [14,14] [] 0 1 1 1 3 saved_rows_10498 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [14] [] 0 1
        (fun result => result∈saved_rows_10498) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 14 [14] [] 0 1 1 1 3
    [] (fun result => result∈saved_rows_10498)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_049 hChildren result hResult

def saved_rows_10501 : List EndpointRow := []

theorem saved_node_10501 :
    PlainNodeCoverage [14,14] [] 1 0 0 0 3 saved_rows_10501 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [14] [] 1 0
        (fun result => result∈saved_rows_10501) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 14 [14] [] 1 0 0 0 3
    [] (fun result => result∈saved_rows_10501)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_050 hChildren result hResult

def saved_rows_10502 : List EndpointRow := []

theorem saved_node_10502 :
    PlainNodeCoverage [14,14] [] 1 0 0 1 4 saved_rows_10502 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [14] [] 1 0
        (fun result => result∈saved_rows_10502) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 14 [14] [] 1 0 0 1 4
    [] (fun result => result∈saved_rows_10502)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_051 hChildren result hResult

def saved_rows_10504 : List EndpointRow := []

theorem saved_node_10504 :
    PlainNodeCoverage [14,14] [] 1 1 1 0 2 saved_rows_10504 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [14] [] 1 1
        (fun result => result∈saved_rows_10504) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 14 [14] [] 1 1 1 0 2
    [] (fun result => result∈saved_rows_10504)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_052 hChildren result hResult

def saved_rows_10505 : List EndpointRow := []

theorem saved_node_10505 :
    PlainNodeCoverage [14,14] [] 1 1 1 1 3 saved_rows_10505 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [14] [] 1 1
        (fun result => result∈saved_rows_10505) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 14 [14] [] 1 1 1 1 3
    [] (fun result => result∈saved_rows_10505)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_053 hChildren result hResult

def saved_rows_10474 : List EndpointRow := []

theorem saved_node_10474 :
    PlainNodeCoverage [6,14,14] [] 0 1 0 0 2 saved_rows_10474 := by
  have hChildren : ∀ e, e∈[(1,1,0),(1,1,1)] →
      PrefixTransitionCover [14,14] [] 0 1
        (fun result => result∈saved_rows_10474) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_10472 := saved_node_10472 child hChild
      have hLift : ((saved_rows_10472).map (prependEndpoint 1)).all
          (fun result => decide (result∈saved_rows_10474))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 1 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_10473 := saved_node_10473 child hChild
      have hLift : ((saved_rows_10473).map (prependEndpoint 1)).all
          (fun result => decide (result∈saved_rows_10474))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 1 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 6 [14,14] [] 0 1 0 0 2
    [(1,1,0),(1,1,1)] (fun result => result∈saved_rows_10474)
    UniformCapLeftTailDynamics.Q7Query2475Cells02.cell_104 hChildren result hResult

def saved_rows_10477 : List EndpointRow := []

theorem saved_node_10477 :
    PlainNodeCoverage [6,14,14] [] 0 1 0 1 3 saved_rows_10477 := by
  have hChildren : ∀ e, e∈[(6,0,0),(6,0,1)] →
      PrefixTransitionCover [14,14] [] 0 1
        (fun result => result∈saved_rows_10477) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_10475 := saved_node_10475 child hChild
      have hLift : ((saved_rows_10475).map (prependEndpoint 6)).all
          (fun result => decide (result∈saved_rows_10477))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 6 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_10476 := saved_node_10476 child hChild
      have hLift : ((saved_rows_10476).map (prependEndpoint 6)).all
          (fun result => decide (result∈saved_rows_10477))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 6 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 6 [14,14] [] 0 1 0 1 3
    [(6,0,0),(6,0,1)] (fun result => result∈saved_rows_10477)
    UniformCapLeftTailDynamics.Q7Query2475Cells02.cell_107 hChildren result hResult

def saved_rows_10481 : List EndpointRow := []

theorem saved_node_10481 :
    PlainNodeCoverage [6,14,14] [] 0 1 1 0 2 saved_rows_10481 := by
  have hChildren : ∀ e, e∈[(11,1,0),(11,1,1)] →
      PrefixTransitionCover [14,14] [] 0 1
        (fun result => result∈saved_rows_10481) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_10479 := saved_node_10479 child hChild
      have hLift : ((saved_rows_10479).map (prependEndpoint 11)).all
          (fun result => decide (result∈saved_rows_10481))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 11 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_10480 := saved_node_10480 child hChild
      have hLift : ((saved_rows_10480).map (prependEndpoint 11)).all
          (fun result => decide (result∈saved_rows_10481))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 11 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 6 [14,14] [] 0 1 1 0 2
    [(11,1,0),(11,1,1)] (fun result => result∈saved_rows_10481)
    UniformCapLeftTailDynamics.Q7Query2475Cells02.cell_119 hChildren result hResult

def saved_rows_10484 : List EndpointRow := []

theorem saved_node_10484 :
    PlainNodeCoverage [6,14,14] [] 0 1 1 1 3 saved_rows_10484 := by
  have hChildren : ∀ e, e∈[(16,0,0),(16,0,1)] →
      PrefixTransitionCover [14,14] [] 0 1
        (fun result => result∈saved_rows_10484) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_10482 := saved_node_10482 child hChild
      have hLift : ((saved_rows_10482).map (prependEndpoint 16)).all
          (fun result => decide (result∈saved_rows_10484))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 16 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_10483 := saved_node_10483 child hChild
      have hLift : ((saved_rows_10483).map (prependEndpoint 16)).all
          (fun result => decide (result∈saved_rows_10484))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 16 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 6 [14,14] [] 0 1 1 1 3
    [(16,0,0),(16,0,1)] (fun result => result∈saved_rows_10484)
    UniformCapLeftTailDynamics.Q7Query2475Cells02.cell_120 hChildren result hResult

def saved_rows_10496 : List EndpointRow := []

theorem saved_node_10496 :
    PlainNodeCoverage [6,14,14] [] 1 1 0 0 2 saved_rows_10496 := by
  have hChildren : ∀ e, e∈[(1,0,0),(1,0,1)] →
      PrefixTransitionCover [14,14] [] 1 1
        (fun result => result∈saved_rows_10496) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_10494 := saved_node_10494 child hChild
      have hLift : ((saved_rows_10494).map (prependEndpoint 1)).all
          (fun result => decide (result∈saved_rows_10496))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 1 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_10495 := saved_node_10495 child hChild
      have hLift : ((saved_rows_10495).map (prependEndpoint 1)).all
          (fun result => decide (result∈saved_rows_10496))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 1 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 6 [14,14] [] 1 1 0 0 2
    [(1,0,0),(1,0,1)] (fun result => result∈saved_rows_10496)
    UniformCapLeftTailDynamics.Q7Query2475Cells02.cell_111 hChildren result hResult

def saved_rows_10499 : List EndpointRow := []

theorem saved_node_10499 :
    PlainNodeCoverage [6,14,14] [] 1 1 0 1 3 saved_rows_10499 := by
  have hChildren : ∀ e, e∈[(5,1,0),(5,1,1)] →
      PrefixTransitionCover [14,14] [] 1 1
        (fun result => result∈saved_rows_10499) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_10497 := saved_node_10497 child hChild
      have hLift : ((saved_rows_10497).map (prependEndpoint 5)).all
          (fun result => decide (result∈saved_rows_10499))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 5 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_10498 := saved_node_10498 child hChild
      have hLift : ((saved_rows_10498).map (prependEndpoint 5)).all
          (fun result => decide (result∈saved_rows_10499))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 5 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 6 [14,14] [] 1 1 0 1 3
    [(5,1,0),(5,1,1)] (fun result => result∈saved_rows_10499)
    UniformCapLeftTailDynamics.Q7Query2475Cells02.cell_114 hChildren result hResult

def saved_rows_10503 : List EndpointRow := []

theorem saved_node_10503 :
    PlainNodeCoverage [6,14,14] [] 1 1 1 0 2 saved_rows_10503 := by
  have hChildren : ∀ e, e∈[(11,0,0),(11,0,1)] →
      PrefixTransitionCover [14,14] [] 1 1
        (fun result => result∈saved_rows_10503) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_10501 := saved_node_10501 child hChild
      have hLift : ((saved_rows_10501).map (prependEndpoint 11)).all
          (fun result => decide (result∈saved_rows_10503))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 11 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_10502 := saved_node_10502 child hChild
      have hLift : ((saved_rows_10502).map (prependEndpoint 11)).all
          (fun result => decide (result∈saved_rows_10503))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 11 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 6 [14,14] [] 1 1 1 0 2
    [(11,0,0),(11,0,1)] (fun result => result∈saved_rows_10503)
    UniformCapLeftTailDynamics.Q7Query2475Cells02.cell_124 hChildren result hResult

def saved_rows_10506 : List EndpointRow := []

theorem saved_node_10506 :
    PlainNodeCoverage [6,14,14] [] 1 1 1 1 3 saved_rows_10506 := by
  have hChildren : ∀ e, e∈[(15,1,0),(15,1,1)] →
      PrefixTransitionCover [14,14] [] 1 1
        (fun result => result∈saved_rows_10506) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_10504 := saved_node_10504 child hChild
      have hLift : ((saved_rows_10504).map (prependEndpoint 15)).all
          (fun result => decide (result∈saved_rows_10506))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 15 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_10505 := saved_node_10505 child hChild
      have hLift : ((saved_rows_10505).map (prependEndpoint 15)).all
          (fun result => decide (result∈saved_rows_10506))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 15 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 6 [14,14] [] 1 1 1 1 3
    [(15,1,0),(15,1,1)] (fun result => result∈saved_rows_10506)
    UniformCapLeftTailDynamics.Q7Query2475Cells02.cell_127 hChildren result hResult

def saved_rows_10478 : List EndpointRow := []

theorem saved_node_10478 :
    PlainNodeCoverage [2,6,14,14] [] 0 0 0 1 0 saved_rows_10478 := by
  have hChildren : ∀ e, e∈[(6,0,0),(6,0,1)] →
      PrefixTransitionCover [6,14,14] [] 0 0
        (fun result => result∈saved_rows_10478) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_10474 := saved_node_10474 child hChild
      have hLift : ((saved_rows_10474).map (prependEndpoint 6)).all
          (fun result => decide (result∈saved_rows_10478))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 6 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_10477 := saved_node_10477 child hChild
      have hLift : ((saved_rows_10477).map (prependEndpoint 6)).all
          (fun result => decide (result∈saved_rows_10478))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 6 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 2 [6,14,14] [] 0 0 0 1 0
    [(6,0,0),(6,0,1)] (fun result => result∈saved_rows_10478)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0340 hChildren result hResult

def saved_rows_10485 : List EndpointRow := []

theorem saved_node_10485 :
    PlainNodeCoverage [2,6,14,14] [] 1 0 0 1 0 saved_rows_10485 := by
  have hChildren : ∀ e, e∈[(5,1,0),(5,1,1)] →
      PrefixTransitionCover [6,14,14] [] 1 0
        (fun result => result∈saved_rows_10485) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_10481 := saved_node_10481 child hChild
      have hLift : ((saved_rows_10481).map (prependEndpoint 5)).all
          (fun result => decide (result∈saved_rows_10485))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 5 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_10484 := saved_node_10484 child hChild
      have hLift : ((saved_rows_10484).map (prependEndpoint 5)).all
          (fun result => decide (result∈saved_rows_10485))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 5 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 2 [6,14,14] [] 1 0 0 1 0
    [(5,1,0),(5,1,1)] (fun result => result∈saved_rows_10485)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0342 hChildren result hResult

def saved_rows_10500 : List EndpointRow := []

theorem saved_node_10500 :
    PlainNodeCoverage [2,6,14,14] [] 0 0 1 1 0 saved_rows_10500 := by
  have hChildren : ∀ e, e∈[(16,0,0),(16,0,1)] →
      PrefixTransitionCover [6,14,14] [] 0 0
        (fun result => result∈saved_rows_10500) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_10496 := saved_node_10496 child hChild
      have hLift : ((saved_rows_10496).map (prependEndpoint 16)).all
          (fun result => decide (result∈saved_rows_10500))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 16 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_10499 := saved_node_10499 child hChild
      have hLift : ((saved_rows_10499).map (prependEndpoint 16)).all
          (fun result => decide (result∈saved_rows_10500))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 16 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 2 [6,14,14] [] 0 0 1 1 0
    [(16,0,0),(16,0,1)] (fun result => result∈saved_rows_10500)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0341 hChildren result hResult

def saved_rows_10507 : List EndpointRow := []

theorem saved_node_10507 :
    PlainNodeCoverage [2,6,14,14] [] 1 0 1 1 0 saved_rows_10507 := by
  have hChildren : ∀ e, e∈[(15,1,0),(15,1,1)] →
      PrefixTransitionCover [6,14,14] [] 1 0
        (fun result => result∈saved_rows_10507) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_10503 := saved_node_10503 child hChild
      have hLift : ((saved_rows_10503).map (prependEndpoint 15)).all
          (fun result => decide (result∈saved_rows_10507))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 15 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_10506 := saved_node_10506 child hChild
      have hLift : ((saved_rows_10506).map (prependEndpoint 15)).all
          (fun result => decide (result∈saved_rows_10507))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 15 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 2 [6,14,14] [] 1 0 1 1 0
    [(15,1,0),(15,1,1)] (fun result => result∈saved_rows_10507)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0343 hChildren result hResult

def saved_rows_10486 : List EndpointRow := []

theorem saved_node_10486 :
    PlainNodeCoverage [9,2,6,14,14] [] 1 0 0 1 0 saved_rows_10486 := by
  have hChildren : ∀ e, e∈[(4,0,1),(9,0,1)] →
      PrefixTransitionCover [2,6,14,14] [] 1 0
        (fun result => result∈saved_rows_10486) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_10478 := saved_node_10478 child hChild
      have hLift : ((saved_rows_10478).map (prependEndpoint 4)).all
          (fun result => decide (result∈saved_rows_10486))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 4 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_10485 := saved_node_10485 child hChild
      have hLift : ((saved_rows_10485).map (prependEndpoint 9)).all
          (fun result => decide (result∈saved_rows_10486))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 9 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 9 [2,6,14,14] [] 1 0 0 1 0
    [(4,0,1),(9,0,1)] (fun result => result∈saved_rows_10486)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0553 hChildren result hResult

def saved_rows_10508 : List EndpointRow := []

theorem saved_node_10508 :
    PlainNodeCoverage [9,2,6,14,14] [] 0 0 1 1 0 saved_rows_10508 := by
  have hChildren : ∀ e, e∈[(9,1,1),(14,1,1)] →
      PrefixTransitionCover [2,6,14,14] [] 0 0
        (fun result => result∈saved_rows_10508) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_10500 := saved_node_10500 child hChild
      have hLift : ((saved_rows_10500).map (prependEndpoint 9)).all
          (fun result => decide (result∈saved_rows_10508))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 9 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_10507 := saved_node_10507 child hChild
      have hLift : ((saved_rows_10507).map (prependEndpoint 14)).all
          (fun result => decide (result∈saved_rows_10508))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 14 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 9 [2,6,14,14] [] 0 0 1 1 0
    [(9,1,1),(14,1,1)] (fun result => result∈saved_rows_10508)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0544 hChildren result hResult

def saved_rows_10509 : List EndpointRow := []

theorem saved_node_10509 :
    PlainNodeCoverage [9,2,6,14,14] [] 1 0 1 1 0 saved_rows_10509 := by
  have hChildren : ∀ e, e∈[(14,0,1)] →
      PrefixTransitionCover [2,6,14,14] [] 1 0
        (fun result => result∈saved_rows_10509) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl
    intro child hChild
    have hMember : child∈saved_rows_10485 := saved_node_10485 child hChild
    have hLift : ((saved_rows_10485).map (prependEndpoint 14)).all
        (fun result => decide (result∈saved_rows_10509))=true := by decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 14 child)
      (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 9 [2,6,14,14] [] 1 0 1 1 0
    [(14,0,1)] (fun result => result∈saved_rows_10509)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0556 hChildren result hResult

def saved_rows_10471 : List EndpointRow := []

theorem saved_node_10471 :
    PlainNodeCoverage [17,9,2,6,14,14] [] 1 0 1 0 7 saved_rows_10471 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [9,2,6,14,14] [] 1 0
        (fun result => result∈saved_rows_10471) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 17 [9,2,6,14,14] [] 1 0 1 0 7
    [] (fun result => result∈saved_rows_10471)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0318 hChildren result hResult

def saved_rows_10487 : List EndpointRow := []

theorem saved_node_10487 :
    PlainNodeCoverage [17,9,2,6,14,14] [] 1 0 1 1 8 saved_rows_10487 := by
  have hChildren : ∀ e, e∈[(14,0,1)] →
      PrefixTransitionCover [9,2,6,14,14] [] 1 0
        (fun result => result∈saved_rows_10487) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl
    intro child hChild
    have hMember : child∈saved_rows_10486 := saved_node_10486 child hChild
    have hLift : ((saved_rows_10486).map (prependEndpoint 14)).all
        (fun result => decide (result∈saved_rows_10487))=true := by decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 14 child)
      (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 17 [9,2,6,14,14] [] 1 0 1 1 8
    [(14,0,1)] (fun result => result∈saved_rows_10487)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0319 hChildren result hResult

def saved_rows_10489 : List EndpointRow := []

theorem saved_node_10489 :
    PlainNodeCoverage [17,9,2,6,14,14] [] 1 1 0 0 6 saved_rows_10489 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [9,2,6,14,14] [] 1 1
        (fun result => result∈saved_rows_10489) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 17 [9,2,6,14,14] [] 1 1 0 0 6
    [] (fun result => result∈saved_rows_10489)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0320 hChildren result hResult

def saved_rows_10490 : List EndpointRow := []

theorem saved_node_10490 :
    PlainNodeCoverage [17,9,2,6,14,14] [] 1 1 0 1 7 saved_rows_10490 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [9,2,6,14,14] [] 1 1
        (fun result => result∈saved_rows_10490) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 17 [9,2,6,14,14] [] 1 1 0 1 7
    [] (fun result => result∈saved_rows_10490)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0322 hChildren result hResult

def saved_rows_10493 : List EndpointRow := []

theorem saved_node_10493 :
    PlainNodeCoverage [17,9,2,6,14,14] [] 0 0 1 0 7 saved_rows_10493 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [9,2,6,14,14] [] 0 0
        (fun result => result∈saved_rows_10493) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 17 [9,2,6,14,14] [] 0 0 1 0 7
    [] (fun result => result∈saved_rows_10493)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0308 hChildren result hResult

def saved_rows_10510 : List EndpointRow := []

theorem saved_node_10510 :
    PlainNodeCoverage [17,9,2,6,14,14] [] 0 0 1 1 8 saved_rows_10510 := by
  have hChildren : ∀ e, e∈[(9,1,1),(14,1,1)] →
      PrefixTransitionCover [9,2,6,14,14] [] 0 0
        (fun result => result∈saved_rows_10510) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_10508 := saved_node_10508 child hChild
      have hLift : ((saved_rows_10508).map (prependEndpoint 9)).all
          (fun result => decide (result∈saved_rows_10510))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 9 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_10509 := saved_node_10509 child hChild
      have hLift : ((saved_rows_10509).map (prependEndpoint 14)).all
          (fun result => decide (result∈saved_rows_10510))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 14 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 17 [9,2,6,14,14] [] 0 0 1 1 8
    [(9,1,1),(14,1,1)] (fun result => result∈saved_rows_10510)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0309 hChildren result hResult

def saved_rows_10512 : List EndpointRow := []

theorem saved_node_10512 :
    PlainNodeCoverage [17,9,2,6,14,14] [] 0 1 0 0 6 saved_rows_10512 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [9,2,6,14,14] [] 0 1
        (fun result => result∈saved_rows_10512) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 17 [9,2,6,14,14] [] 0 1 0 0 6
    [] (fun result => result∈saved_rows_10512)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0310 hChildren result hResult

def saved_rows_10513 : List EndpointRow := []

theorem saved_node_10513 :
    PlainNodeCoverage [17,9,2,6,14,14] [] 0 1 0 1 7 saved_rows_10513 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [9,2,6,14,14] [] 0 1
        (fun result => result∈saved_rows_10513) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 17 [9,2,6,14,14] [] 0 1 0 1 7
    [] (fun result => result∈saved_rows_10513)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0312 hChildren result hResult

def saved_rows_10488 : List EndpointRow := []

theorem saved_node_10488 :
    PlainNodeCoverage [13,17,9,2,6,14,14] [] 0 1 1 0 5 saved_rows_10488 := by
  have hChildren : ∀ e, e∈[(13,1,0),(13,1,1)] →
      PrefixTransitionCover [17,9,2,6,14,14] [] 0 1
        (fun result => result∈saved_rows_10488) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_10471 := saved_node_10471 child hChild
      have hLift : ((saved_rows_10471).map (prependEndpoint 13)).all
          (fun result => decide (result∈saved_rows_10488))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 13 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_10487 := saved_node_10487 child hChild
      have hLift : ((saved_rows_10487).map (prependEndpoint 13)).all
          (fun result => decide (result∈saved_rows_10488))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 13 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [17,9,2,6,14,14] [] 0 1 1 0 5
    [(13,1,0),(13,1,1)] (fun result => result∈saved_rows_10488)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0210 hChildren result hResult

def saved_rows_10491 : List EndpointRow := []

theorem saved_node_10491 :
    PlainNodeCoverage [13,17,9,2,6,14,14] [] 0 1 1 1 6 saved_rows_10491 := by
  have hChildren : ∀ e, e∈[(18,0,0),(18,0,1)] →
      PrefixTransitionCover [17,9,2,6,14,14] [] 0 1
        (fun result => result∈saved_rows_10491) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_10489 := saved_node_10489 child hChild
      have hLift : ((saved_rows_10489).map (prependEndpoint 18)).all
          (fun result => decide (result∈saved_rows_10491))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 18 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_10490 := saved_node_10490 child hChild
      have hLift : ((saved_rows_10490).map (prependEndpoint 18)).all
          (fun result => decide (result∈saved_rows_10491))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 18 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [17,9,2,6,14,14] [] 0 1 1 1 6
    [(18,0,0),(18,0,1)] (fun result => result∈saved_rows_10491)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0214 hChildren result hResult

def saved_rows_10511 : List EndpointRow := []

theorem saved_node_10511 :
    PlainNodeCoverage [13,17,9,2,6,14,14] [] 0 1 0 0 5 saved_rows_10511 := by
  have hChildren : ∀ e, e∈[(3,1,0),(3,1,1)] →
      PrefixTransitionCover [17,9,2,6,14,14] [] 0 1
        (fun result => result∈saved_rows_10511) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_10493 := saved_node_10493 child hChild
      have hLift : ((saved_rows_10493).map (prependEndpoint 3)).all
          (fun result => decide (result∈saved_rows_10511))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 3 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_10510 := saved_node_10510 child hChild
      have hLift : ((saved_rows_10510).map (prependEndpoint 3)).all
          (fun result => decide (result∈saved_rows_10511))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 3 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [17,9,2,6,14,14] [] 0 1 0 0 5
    [(3,1,0),(3,1,1)] (fun result => result∈saved_rows_10511)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0204 hChildren result hResult

def saved_rows_10514 : List EndpointRow := []

theorem saved_node_10514 :
    PlainNodeCoverage [13,17,9,2,6,14,14] [] 0 1 0 1 6 saved_rows_10514 := by
  have hChildren : ∀ e, e∈[(8,0,0),(8,0,1)] →
      PrefixTransitionCover [17,9,2,6,14,14] [] 0 1
        (fun result => result∈saved_rows_10514) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_10512 := saved_node_10512 child hChild
      have hLift : ((saved_rows_10512).map (prependEndpoint 8)).all
          (fun result => decide (result∈saved_rows_10514))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 8 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_10513 := saved_node_10513 child hChild
      have hLift : ((saved_rows_10513).map (prependEndpoint 8)).all
          (fun result => decide (result∈saved_rows_10514))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 8 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [17,9,2,6,14,14] [] 0 1 0 1 6
    [(8,0,0),(8,0,1)] (fun result => result∈saved_rows_10514)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0208 hChildren result hResult

def saved_rows_10492 : List EndpointRow := []

theorem saved_node_10492 :
    PlainNodeCoverage [5,13,17,9,2,6,14,14] [] 0 0 0 1 0 saved_rows_10492 := by
  have hChildren : ∀ e, e∈[(7,1,0),(7,1,1)] →
      PrefixTransitionCover [13,17,9,2,6,14,14] [] 0 0
        (fun result => result∈saved_rows_10492) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_10488 := saved_node_10488 child hChild
      have hLift : ((saved_rows_10488).map (prependEndpoint 7)).all
          (fun result => decide (result∈saved_rows_10492))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 7 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_10491 := saved_node_10491 child hChild
      have hLift : ((saved_rows_10491).map (prependEndpoint 7)).all
          (fun result => decide (result∈saved_rows_10492))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 7 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [13,17,9,2,6,14,14] [] 0 0 0 1 0
    [(7,1,0),(7,1,1)] (fun result => result∈saved_rows_10492)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_045 hChildren result hResult

def saved_rows_10515 : List EndpointRow := []

theorem saved_node_10515 :
    PlainNodeCoverage [5,13,17,9,2,6,14,14] [] 1 0 0 1 0 saved_rows_10515 := by
  have hChildren : ∀ e, e∈[(7,0,0),(7,0,1)] →
      PrefixTransitionCover [13,17,9,2,6,14,14] [] 1 0
        (fun result => result∈saved_rows_10515) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_10511 := saved_node_10511 child hChild
      have hLift : ((saved_rows_10511).map (prependEndpoint 7)).all
          (fun result => decide (result∈saved_rows_10515))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 7 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_10514 := saved_node_10514 child hChild
      have hLift : ((saved_rows_10514).map (prependEndpoint 7)).all
          (fun result => decide (result∈saved_rows_10515))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 7 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [13,17,9,2,6,14,14] [] 1 0 0 1 0
    [(7,0,0),(7,0,1)] (fun result => result∈saved_rows_10515)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_054 hChildren result hResult

def saved_rows_10470 : List EndpointRow := []

theorem saved_node_10470 :
    PlainNodeCoverage [13,5,13,17,9,2,6,14,14] [] 1 0 0 0 3 saved_rows_10470 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [5,13,17,9,2,6,14,14] [] 1 0
        (fun result => result∈saved_rows_10470) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,13,17,9,2,6,14,14] [] 1 0 0 0 3
    [] (fun result => result∈saved_rows_10470)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0216 hChildren result hResult

def saved_rows_10516 : List EndpointRow := []

theorem saved_node_10516 :
    PlainNodeCoverage [13,5,13,17,9,2,6,14,14] [] 1 0 0 1 4 saved_rows_10516 := by
  have hChildren : ∀ e, e∈[(4,0,1),(9,0,1)] →
      PrefixTransitionCover [5,13,17,9,2,6,14,14] [] 1 0
        (fun result => result∈saved_rows_10516) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_10492 := saved_node_10492 child hChild
      have hLift : ((saved_rows_10492).map (prependEndpoint 4)).all
          (fun result => decide (result∈saved_rows_10516))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 4 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_10515 := saved_node_10515 child hChild
      have hLift : ((saved_rows_10515).map (prependEndpoint 9)).all
          (fun result => decide (result∈saved_rows_10516))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 9 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,13,17,9,2,6,14,14] [] 1 0 0 1 4
    [(4,0,1),(9,0,1)] (fun result => result∈saved_rows_10516)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0218 hChildren result hResult

def saved_rows_10518 : List EndpointRow := []

theorem saved_node_10518 :
    PlainNodeCoverage [13,5,13,17,9,2,6,14,14] [] 1 1 1 0 2 saved_rows_10518 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [5,13,17,9,2,6,14,14] [] 1 1
        (fun result => result∈saved_rows_10518) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,13,17,9,2,6,14,14] [] 1 1 1 0 2
    [] (fun result => result∈saved_rows_10518)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0227 hChildren result hResult

def saved_rows_10519 : List EndpointRow := []

theorem saved_node_10519 :
    PlainNodeCoverage [13,5,13,17,9,2,6,14,14] [] 1 1 1 1 3 saved_rows_10519 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [5,13,17,9,2,6,14,14] [] 1 1
        (fun result => result∈saved_rows_10519) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,13,17,9,2,6,14,14] [] 1 1 1 1 3
    [] (fun result => result∈saved_rows_10519)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0230 hChildren result hResult

def saved_rows_10517 : List EndpointRow := []

theorem saved_node_10517 :
    PlainNodeCoverage [9,13,5,13,17,9,2,6,14,14] [] 1 0 1 0 6 saved_rows_10517 := by
  have hChildren : ∀ e, e∈[(11,0,0),(11,0,1)] →
      PrefixTransitionCover [13,5,13,17,9,2,6,14,14] [] 1 0
        (fun result => result∈saved_rows_10517) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_10470 := saved_node_10470 child hChild
      have hLift : ((saved_rows_10470).map (prependEndpoint 11)).all
          (fun result => decide (result∈saved_rows_10517))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 11 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_10516 := saved_node_10516 child hChild
      have hLift : ((saved_rows_10516).map (prependEndpoint 11)).all
          (fun result => decide (result∈saved_rows_10517))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 11 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 9 [13,5,13,17,9,2,6,14,14] [] 1 0 1 0 6
    [(11,0,0),(11,0,1)] (fun result => result∈saved_rows_10517)
    UniformCapLeftTailDynamics.Q7Query2174Cells02.cell_125 hChildren result hResult

def saved_rows_10520 : List EndpointRow := []

theorem saved_node_10520 :
    PlainNodeCoverage [9,13,5,13,17,9,2,6,14,14] [] 1 0 1 1 7 saved_rows_10520 := by
  have hChildren : ∀ e, e∈[(15,1,0),(15,1,1)] →
      PrefixTransitionCover [13,5,13,17,9,2,6,14,14] [] 1 0
        (fun result => result∈saved_rows_10520) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_10518 := saved_node_10518 child hChild
      have hLift : ((saved_rows_10518).map (prependEndpoint 15)).all
          (fun result => decide (result∈saved_rows_10520))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 15 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_10519 := saved_node_10519 child hChild
      have hLift : ((saved_rows_10519).map (prependEndpoint 15)).all
          (fun result => decide (result∈saved_rows_10520))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 15 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 9 [13,5,13,17,9,2,6,14,14] [] 1 0 1 1 7
    [(15,1,0),(15,1,1)] (fun result => result∈saved_rows_10520)
    UniformCapLeftTailDynamics.Q7Query2174Cells02.cell_126 hChildren result hResult

def savedTarget : List Nat := [9,13,5,13,17,9,2,6,14,14]

def savedRawRows : List EndpointRow := []

theorem saved_raw_coverage :
    ∀ result, result∈invWithPorts savedTarget [] 1 1 6 → result∈savedRawRows := by
  exact inv_with_ports_cover savedTarget [] 1 1 6 (fun result => result∈savedRawRows)
    (by
      intro result hResult
      exact saved_node_10517 result hResult)
    (by
      intro result hResult
      have hEmpty : result∈([] : List EndpointRow) := saved_node_10520 result hResult
      exact False.elim (List.not_mem_nil hEmpty))

theorem saved_query1009_impossible (result : EndpointRow)
    (hResult : result∈invWithPorts savedTarget [] 1 1 6) : False := by
  exact List.not_mem_nil (saved_raw_coverage result hResult)

theorem saved_query1009_coverage :
    FilteredEndpointCoverage savedTarget [] 1 1 6 8 [] := by
  intro result hResult _
  exact False.elim (saved_query1009_impossible result hResult)


#print axioms UniformCapLeftTailDynamics.Q9Query1009EmptyCoverage.saved_node_10472
#print axioms UniformCapLeftTailDynamics.Q9Query1009EmptyCoverage.saved_node_10473
#print axioms UniformCapLeftTailDynamics.Q9Query1009EmptyCoverage.saved_node_10475
#print axioms UniformCapLeftTailDynamics.Q9Query1009EmptyCoverage.saved_node_10476
#print axioms UniformCapLeftTailDynamics.Q9Query1009EmptyCoverage.saved_node_10479
#print axioms UniformCapLeftTailDynamics.Q9Query1009EmptyCoverage.saved_node_10480
#print axioms UniformCapLeftTailDynamics.Q9Query1009EmptyCoverage.saved_node_10482
#print axioms UniformCapLeftTailDynamics.Q9Query1009EmptyCoverage.saved_node_10483
#print axioms UniformCapLeftTailDynamics.Q9Query1009EmptyCoverage.saved_node_10494
#print axioms UniformCapLeftTailDynamics.Q9Query1009EmptyCoverage.saved_node_10495
#print axioms UniformCapLeftTailDynamics.Q9Query1009EmptyCoverage.saved_node_10497
#print axioms UniformCapLeftTailDynamics.Q9Query1009EmptyCoverage.saved_node_10498
#print axioms UniformCapLeftTailDynamics.Q9Query1009EmptyCoverage.saved_node_10501
#print axioms UniformCapLeftTailDynamics.Q9Query1009EmptyCoverage.saved_node_10502
#print axioms UniformCapLeftTailDynamics.Q9Query1009EmptyCoverage.saved_node_10504
#print axioms UniformCapLeftTailDynamics.Q9Query1009EmptyCoverage.saved_node_10505
#print axioms UniformCapLeftTailDynamics.Q9Query1009EmptyCoverage.saved_node_10474
#print axioms UniformCapLeftTailDynamics.Q9Query1009EmptyCoverage.saved_node_10477
#print axioms UniformCapLeftTailDynamics.Q9Query1009EmptyCoverage.saved_node_10481
#print axioms UniformCapLeftTailDynamics.Q9Query1009EmptyCoverage.saved_node_10484
#print axioms UniformCapLeftTailDynamics.Q9Query1009EmptyCoverage.saved_node_10496
#print axioms UniformCapLeftTailDynamics.Q9Query1009EmptyCoverage.saved_node_10499
#print axioms UniformCapLeftTailDynamics.Q9Query1009EmptyCoverage.saved_node_10503
#print axioms UniformCapLeftTailDynamics.Q9Query1009EmptyCoverage.saved_node_10506
#print axioms UniformCapLeftTailDynamics.Q9Query1009EmptyCoverage.saved_node_10478
#print axioms UniformCapLeftTailDynamics.Q9Query1009EmptyCoverage.saved_node_10485
#print axioms UniformCapLeftTailDynamics.Q9Query1009EmptyCoverage.saved_node_10500
#print axioms UniformCapLeftTailDynamics.Q9Query1009EmptyCoverage.saved_node_10507
#print axioms UniformCapLeftTailDynamics.Q9Query1009EmptyCoverage.saved_node_10486
#print axioms UniformCapLeftTailDynamics.Q9Query1009EmptyCoverage.saved_node_10508
#print axioms UniformCapLeftTailDynamics.Q9Query1009EmptyCoverage.saved_node_10509
#print axioms UniformCapLeftTailDynamics.Q9Query1009EmptyCoverage.saved_node_10471
#print axioms UniformCapLeftTailDynamics.Q9Query1009EmptyCoverage.saved_node_10487
#print axioms UniformCapLeftTailDynamics.Q9Query1009EmptyCoverage.saved_node_10489
#print axioms UniformCapLeftTailDynamics.Q9Query1009EmptyCoverage.saved_node_10490
#print axioms UniformCapLeftTailDynamics.Q9Query1009EmptyCoverage.saved_node_10493
#print axioms UniformCapLeftTailDynamics.Q9Query1009EmptyCoverage.saved_node_10510
#print axioms UniformCapLeftTailDynamics.Q9Query1009EmptyCoverage.saved_node_10512
#print axioms UniformCapLeftTailDynamics.Q9Query1009EmptyCoverage.saved_node_10513
#print axioms UniformCapLeftTailDynamics.Q9Query1009EmptyCoverage.saved_node_10488
#print axioms UniformCapLeftTailDynamics.Q9Query1009EmptyCoverage.saved_node_10491
#print axioms UniformCapLeftTailDynamics.Q9Query1009EmptyCoverage.saved_node_10511
#print axioms UniformCapLeftTailDynamics.Q9Query1009EmptyCoverage.saved_node_10514
#print axioms UniformCapLeftTailDynamics.Q9Query1009EmptyCoverage.saved_node_10492
#print axioms UniformCapLeftTailDynamics.Q9Query1009EmptyCoverage.saved_node_10515
#print axioms UniformCapLeftTailDynamics.Q9Query1009EmptyCoverage.saved_node_10470
#print axioms UniformCapLeftTailDynamics.Q9Query1009EmptyCoverage.saved_node_10516
#print axioms UniformCapLeftTailDynamics.Q9Query1009EmptyCoverage.saved_node_10518
#print axioms UniformCapLeftTailDynamics.Q9Query1009EmptyCoverage.saved_node_10519
#print axioms UniformCapLeftTailDynamics.Q9Query1009EmptyCoverage.saved_node_10517
#print axioms UniformCapLeftTailDynamics.Q9Query1009EmptyCoverage.saved_node_10520
#print axioms UniformCapLeftTailDynamics.Q9Query1009EmptyCoverage.saved_raw_coverage
#print axioms UniformCapLeftTailDynamics.Q9Query1009EmptyCoverage.saved_query1009_impossible
#print axioms UniformCapLeftTailDynamics.Q9Query1009EmptyCoverage.saved_query1009_coverage
end Q9Query1009EmptyCoverage
end UniformCapLeftTailDynamics
