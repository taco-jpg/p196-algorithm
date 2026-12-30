import P196.UniformCapLeftTailDynamics.RootEightCarryAnnotatedFilteredDAGCoverage
import P196.UniformCapLeftTailDynamics.RootEightClosingSavedEndpointRestrictionLocal02
import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenQuery2174Cells02
import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenQuery2475Cells01
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirteenB537Cells
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirteenB663Cells

/-! Complete original saved-node coverage, preserving all root branches, edge order, endpoint pairs and raw alternatives. No inverse is evaluated by a certificate. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open CarryAnnotatedPrefixInverse CarryAnnotatedDAGCoverage
open CarryAnnotatedFilteredDAGCoverage TerminalSixteenExactReversePrefixBounds
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseThirteenQuery537Coverage

def saved_rows_3471 : List EndpointRow := [([],0,1)]

theorem saved_node_3471 :
    PlainNodeCoverage [] [] 0 0 0 1 0 saved_rows_3471 := by
  exact plain_node_nil [] 0 0 0 1 0 saved_rows_3471 (by decide)

def saved_rows_3472 : List EndpointRow := [([],0,1)]

theorem saved_node_3472 :
    PlainNodeCoverage [] [] 1 0 0 1 0 saved_rows_3472 := by
  exact plain_node_nil [] 1 0 0 1 0 saved_rows_3472 (by decide)

def saved_rows_3488 : List EndpointRow := [([],1,1)]

theorem saved_node_3488 :
    PlainNodeCoverage [] [] 0 0 1 1 0 saved_rows_3488 := by
  exact plain_node_nil [] 0 0 1 1 0 saved_rows_3488 (by decide)

def saved_rows_3489 : List EndpointRow := [([],1,1)]

theorem saved_node_3489 :
    PlainNodeCoverage [] [] 1 0 1 1 0 saved_rows_3489 := by
  exact plain_node_nil [] 1 0 1 1 0 saved_rows_3489 (by decide)

def saved_rows_12634 : List EndpointRow := []

theorem saved_node_12634 :
    PlainNodeCoverage [12] [] 1 0 1 0 2 saved_rows_12634 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [] [] 1 0
        (fun result => result∈saved_rows_12634) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 12 [] [] 1 0 1 0 2
    [] (fun result => result∈saved_rows_12634)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0167 hChildren result hResult

def saved_rows_12635 : List EndpointRow := [([14],0,1)]

theorem saved_node_12635 :
    PlainNodeCoverage [12] [] 1 0 1 1 3 saved_rows_12635 := by
  have hChildren : ∀ e, e∈[(14,0,1)] →
      PrefixTransitionCover [] [] 1 0
        (fun result => result∈saved_rows_12635) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl
    intro child hChild
    have hMember : child∈saved_rows_3472 := saved_node_3472 child hChild
    have hLift : ((saved_rows_3472).map (prependEndpoint 14)).all
        (fun result => decide (result∈saved_rows_12635))=true := by decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 14 child)
      (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 12 [] [] 1 0 1 1 3
    [(14,0,1)] (fun result => result∈saved_rows_12635)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0172 hChildren result hResult

def saved_rows_12637 : List EndpointRow := []

theorem saved_node_12637 :
    PlainNodeCoverage [12] [] 1 1 0 0 1 saved_rows_12637 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [] [] 1 1
        (fun result => result∈saved_rows_12637) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 12 [] [] 1 1 0 0 1
    [] (fun result => result∈saved_rows_12637)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_000 hChildren result hResult

def saved_rows_12638 : List EndpointRow := []

theorem saved_node_12638 :
    PlainNodeCoverage [12] [] 1 1 0 1 2 saved_rows_12638 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [] [] 1 1
        (fun result => result∈saved_rows_12638) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 12 [] [] 1 1 0 1 2
    [] (fun result => result∈saved_rows_12638)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_001 hChildren result hResult

def saved_rows_12644 : List EndpointRow := []

theorem saved_node_12644 :
    PlainNodeCoverage [12] [] 0 1 1 0 1 saved_rows_12644 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [] [] 0 1
        (fun result => result∈saved_rows_12644) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 12 [] [] 0 1 1 0 1
    [] (fun result => result∈saved_rows_12644)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_002 hChildren result hResult

def saved_rows_12645 : List EndpointRow := []

theorem saved_node_12645 :
    PlainNodeCoverage [12] [] 0 1 1 1 2 saved_rows_12645 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [] [] 0 1
        (fun result => result∈saved_rows_12645) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 12 [] [] 0 1 1 1 2
    [] (fun result => result∈saved_rows_12645)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_003 hChildren result hResult

def saved_rows_12647 : List EndpointRow := []

theorem saved_node_12647 :
    PlainNodeCoverage [12] [] 0 1 0 0 1 saved_rows_12647 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [] [] 0 1
        (fun result => result∈saved_rows_12647) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 12 [] [] 0 1 0 0 1
    [] (fun result => result∈saved_rows_12647)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_004 hChildren result hResult

def saved_rows_12648 : List EndpointRow := []

theorem saved_node_12648 :
    PlainNodeCoverage [12] [] 0 1 0 1 2 saved_rows_12648 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [] [] 0 1
        (fun result => result∈saved_rows_12648) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 12 [] [] 0 1 0 1 2
    [] (fun result => result∈saved_rows_12648)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_005 hChildren result hResult

def saved_rows_12653 : List EndpointRow := []

theorem saved_node_12653 :
    PlainNodeCoverage [12] [] 0 0 1 0 2 saved_rows_12653 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [] [] 0 0
        (fun result => result∈saved_rows_12653) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 12 [] [] 0 0 1 0 2
    [] (fun result => result∈saved_rows_12653)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0135 hChildren result hResult

def saved_rows_12654 : List EndpointRow := [([9],1,1),([14],1,1)]

theorem saved_node_12654 :
    PlainNodeCoverage [12] [] 0 0 1 1 3 saved_rows_12654 := by
  have hChildren : ∀ e, e∈[(9,1,1),(14,1,1)] →
      PrefixTransitionCover [] [] 0 0
        (fun result => result∈saved_rows_12654) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_3488 := saved_node_3488 child hChild
      have hLift : ((saved_rows_3488).map (prependEndpoint 9)).all
          (fun result => decide (result∈saved_rows_12654))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 9 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_3489 := saved_node_3489 child hChild
      have hLift : ((saved_rows_3489).map (prependEndpoint 14)).all
          (fun result => decide (result∈saved_rows_12654))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 14 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 12 [] [] 0 0 1 1 3
    [(9,1,1),(14,1,1)] (fun result => result∈saved_rows_12654)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0140 hChildren result hResult

def saved_rows_12660 : List EndpointRow := []

theorem saved_node_12660 :
    PlainNodeCoverage [12] [] 0 0 0 0 2 saved_rows_12660 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [] [] 0 0
        (fun result => result∈saved_rows_12660) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 12 [] [] 0 0 0 0 2
    [] (fun result => result∈saved_rows_12660)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0128 hChildren result hResult

def saved_rows_12661 : List EndpointRow := [([4],1,1)]

theorem saved_node_12661 :
    PlainNodeCoverage [12] [] 0 0 0 1 3 saved_rows_12661 := by
  have hChildren : ∀ e, e∈[(4,1,1)] →
      PrefixTransitionCover [] [] 0 0
        (fun result => result∈saved_rows_12661) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl
    intro child hChild
    have hMember : child∈saved_rows_3488 := saved_node_3488 child hChild
    have hLift : ((saved_rows_3488).map (prependEndpoint 4)).all
        (fun result => decide (result∈saved_rows_12661))=true := by decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 4 child)
      (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 12 [] [] 0 0 0 1 3
    [(4,1,1)] (fun result => result∈saved_rows_12661)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0132 hChildren result hResult

def saved_rows_12665 : List EndpointRow := []

theorem saved_node_12665 :
    PlainNodeCoverage [12] [] 1 1 1 0 1 saved_rows_12665 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [] [] 1 1
        (fun result => result∈saved_rows_12665) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 12 [] [] 1 1 1 0 1
    [] (fun result => result∈saved_rows_12665)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_006 hChildren result hResult

def saved_rows_12666 : List EndpointRow := []

theorem saved_node_12666 :
    PlainNodeCoverage [12] [] 1 1 1 1 2 saved_rows_12666 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [] [] 1 1
        (fun result => result∈saved_rows_12666) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 12 [] [] 1 1 1 1 2
    [] (fun result => result∈saved_rows_12666)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_007 hChildren result hResult

def saved_rows_50661 : List EndpointRow := []

theorem saved_node_50661 :
    PlainNodeCoverage [12] [] 1 0 0 0 2 saved_rows_50661 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [] [] 1 0
        (fun result => result∈saved_rows_50661) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 12 [] [] 1 0 0 0 2
    [] (fun result => result∈saved_rows_50661)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0160 hChildren result hResult

def saved_rows_50662 : List EndpointRow := [([4],0,1),([9],0,1)]

theorem saved_node_50662 :
    PlainNodeCoverage [12] [] 1 0 0 1 3 saved_rows_50662 := by
  have hChildren : ∀ e, e∈[(4,0,1),(9,0,1)] →
      PrefixTransitionCover [] [] 1 0
        (fun result => result∈saved_rows_50662) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_3471 := saved_node_3471 child hChild
      have hLift : ((saved_rows_3471).map (prependEndpoint 4)).all
          (fun result => decide (result∈saved_rows_50662))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 4 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_3472 := saved_node_3472 child hChild
      have hLift : ((saved_rows_3472).map (prependEndpoint 9)).all
          (fun result => decide (result∈saved_rows_50662))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 9 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 12 [] [] 1 0 0 1 3
    [(4,0,1),(9,0,1)] (fun result => result∈saved_rows_50662)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0164 hChildren result hResult

def saved_rows_50658 : List EndpointRow := [([1,4],1,1)]

theorem saved_node_50658 :
    PlainNodeCoverage [9,12] [] 0 0 0 0 7 saved_rows_50658 := by
  have hChildren : ∀ e, e∈[(1,0,0),(1,0,1)] →
      PrefixTransitionCover [12] [] 0 0
        (fun result => result∈saved_rows_50658) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_12660 := saved_node_12660 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_12661 := saved_node_12661 child hChild
      have hLift : ((saved_rows_12661).map (prependEndpoint 1)).all
          (fun result => decide (result∈saved_rows_50658))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 1 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 9 [12] [] 0 0 0 0 7
    [(1,0,0),(1,0,1)] (fun result => result∈saved_rows_50658)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_008 hChildren result hResult

def saved_rows_50659 : List EndpointRow := []

theorem saved_node_50659 :
    PlainNodeCoverage [9,12] [] 0 0 0 1 8 saved_rows_50659 := by
  have hChildren : ∀ e, e∈[(5,1,0),(5,1,1)] →
      PrefixTransitionCover [12] [] 0 0
        (fun result => result∈saved_rows_50659) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_12644 := saved_node_12644 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_12645 := saved_node_12645 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 9 [12] [] 0 0 0 1 8
    [(5,1,0),(5,1,1)] (fun result => result∈saved_rows_50659)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_009 hChildren result hResult

def saved_rows_50663 : List EndpointRow := [([11,4],0,1),([11,9],0,1)]

theorem saved_node_50663 :
    PlainNodeCoverage [9,12] [] 0 1 1 0 6 saved_rows_50663 := by
  have hChildren : ∀ e, e∈[(11,0,0),(11,0,1)] →
      PrefixTransitionCover [12] [] 0 1
        (fun result => result∈saved_rows_50663) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50661 := saved_node_50661 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_50662 := saved_node_50662 child hChild
      have hLift : ((saved_rows_50662).map (prependEndpoint 11)).all
          (fun result => decide (result∈saved_rows_50663))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 11 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 9 [12] [] 0 1 1 0 6
    [(11,0,0),(11,0,1)] (fun result => result∈saved_rows_50663)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_011 hChildren result hResult

def saved_rows_50664 : List EndpointRow := []

theorem saved_node_50664 :
    PlainNodeCoverage [9,12] [] 0 1 1 1 7 saved_rows_50664 := by
  have hChildren : ∀ e, e∈[(15,1,0),(15,1,1)] →
      PrefixTransitionCover [12] [] 0 1
        (fun result => result∈saved_rows_50664) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_12665 := saved_node_12665 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_12666 := saved_node_12666 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 9 [12] [] 0 1 1 1 7
    [(15,1,0),(15,1,1)] (fun result => result∈saved_rows_50664)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_012 hChildren result hResult

def saved_rows_50667 : List EndpointRow := [([0,9],1,1),([0,14],1,1)]

theorem saved_node_50667 :
    PlainNodeCoverage [9,12] [] 1 0 0 0 7 saved_rows_50667 := by
  have hChildren : ∀ e, e∈[(0,1,0),(0,1,1)] →
      PrefixTransitionCover [12] [] 1 0
        (fun result => result∈saved_rows_50667) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_12653 := saved_node_12653 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_12654 := saved_node_12654 child hChild
      have hLift : ((saved_rows_12654).map (prependEndpoint 0)).all
          (fun result => decide (result∈saved_rows_50667))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 0 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 9 [12] [] 1 0 0 0 7
    [(0,1,0),(0,1,1)] (fun result => result∈saved_rows_50667)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_015 hChildren result hResult

def saved_rows_50668 : List EndpointRow := []

theorem saved_node_50668 :
    PlainNodeCoverage [9,12] [] 1 0 0 1 8 saved_rows_50668 := by
  have hChildren : ∀ e, e∈[(5,0,0),(5,0,1)] →
      PrefixTransitionCover [12] [] 1 0
        (fun result => result∈saved_rows_50668) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_12647 := saved_node_12647 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_12648 := saved_node_12648 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 9 [12] [] 1 0 0 1 8
    [(5,0,0),(5,0,1)] (fun result => result∈saved_rows_50668)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_016 hChildren result hResult

def saved_rows_50670 : List EndpointRow := [([10,14],0,1)]

theorem saved_node_50670 :
    PlainNodeCoverage [9,12] [] 1 1 1 0 6 saved_rows_50670 := by
  have hChildren : ∀ e, e∈[(10,1,0),(10,1,1)] →
      PrefixTransitionCover [12] [] 1 1
        (fun result => result∈saved_rows_50670) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_12634 := saved_node_12634 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_12635 := saved_node_12635 child hChild
      have hLift : ((saved_rows_12635).map (prependEndpoint 10)).all
          (fun result => decide (result∈saved_rows_50670))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 10 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 9 [12] [] 1 1 1 0 6
    [(10,1,0),(10,1,1)] (fun result => result∈saved_rows_50670)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_018 hChildren result hResult

def saved_rows_50671 : List EndpointRow := []

theorem saved_node_50671 :
    PlainNodeCoverage [9,12] [] 1 1 1 1 7 saved_rows_50671 := by
  have hChildren : ∀ e, e∈[(15,0,0),(15,0,1)] →
      PrefixTransitionCover [12] [] 1 1
        (fun result => result∈saved_rows_50671) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_12637 := saved_node_12637 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_12638 := saved_node_12638 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 9 [12] [] 1 1 1 1 7
    [(15,0,0),(15,0,1)] (fun result => result∈saved_rows_50671)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_019 hChildren result hResult

def saved_rows_50675 : List EndpointRow := [([11,4],0,1),([11,9],0,1)]

theorem saved_node_50675 :
    PlainNodeCoverage [9,12] [] 0 0 1 0 7 saved_rows_50675 := by
  have hChildren : ∀ e, e∈[(11,0,0),(11,0,1)] →
      PrefixTransitionCover [12] [] 0 0
        (fun result => result∈saved_rows_50675) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50661 := saved_node_50661 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_50662 := saved_node_50662 child hChild
      have hLift : ((saved_rows_50662).map (prependEndpoint 11)).all
          (fun result => decide (result∈saved_rows_50675))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 11 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 9 [12] [] 0 0 1 0 7
    [(11,0,0),(11,0,1)] (fun result => result∈saved_rows_50675)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_022 hChildren result hResult

def saved_rows_50676 : List EndpointRow := []

theorem saved_node_50676 :
    PlainNodeCoverage [9,12] [] 0 0 1 1 8 saved_rows_50676 := by
  have hChildren : ∀ e, e∈[(15,1,0),(15,1,1)] →
      PrefixTransitionCover [12] [] 0 0
        (fun result => result∈saved_rows_50676) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_12665 := saved_node_12665 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_12666 := saved_node_12666 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 9 [12] [] 0 0 1 1 8
    [(15,1,0),(15,1,1)] (fun result => result∈saved_rows_50676)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_023 hChildren result hResult

def saved_rows_50678 : List EndpointRow := [([1,4],1,1)]

theorem saved_node_50678 :
    PlainNodeCoverage [9,12] [] 0 1 0 0 6 saved_rows_50678 := by
  have hChildren : ∀ e, e∈[(1,0,0),(1,0,1)] →
      PrefixTransitionCover [12] [] 0 1
        (fun result => result∈saved_rows_50678) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_12660 := saved_node_12660 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_12661 := saved_node_12661 child hChild
      have hLift : ((saved_rows_12661).map (prependEndpoint 1)).all
          (fun result => decide (result∈saved_rows_50678))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 1 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 9 [12] [] 0 1 0 0 6
    [(1,0,0),(1,0,1)] (fun result => result∈saved_rows_50678)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_025 hChildren result hResult

def saved_rows_50679 : List EndpointRow := []

theorem saved_node_50679 :
    PlainNodeCoverage [9,12] [] 0 1 0 1 7 saved_rows_50679 := by
  have hChildren : ∀ e, e∈[(5,1,0),(5,1,1)] →
      PrefixTransitionCover [12] [] 0 1
        (fun result => result∈saved_rows_50679) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_12644 := saved_node_12644 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_12645 := saved_node_12645 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 9 [12] [] 0 1 0 1 7
    [(5,1,0),(5,1,1)] (fun result => result∈saved_rows_50679)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_026 hChildren result hResult

def saved_rows_50682 : List EndpointRow := [([10,14],0,1)]

theorem saved_node_50682 :
    PlainNodeCoverage [9,12] [] 1 0 1 0 7 saved_rows_50682 := by
  have hChildren : ∀ e, e∈[(10,1,0),(10,1,1)] →
      PrefixTransitionCover [12] [] 1 0
        (fun result => result∈saved_rows_50682) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_12634 := saved_node_12634 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_12635 := saved_node_12635 child hChild
      have hLift : ((saved_rows_12635).map (prependEndpoint 10)).all
          (fun result => decide (result∈saved_rows_50682))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 10 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 9 [12] [] 1 0 1 0 7
    [(10,1,0),(10,1,1)] (fun result => result∈saved_rows_50682)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_029 hChildren result hResult

def saved_rows_50683 : List EndpointRow := []

theorem saved_node_50683 :
    PlainNodeCoverage [9,12] [] 1 0 1 1 8 saved_rows_50683 := by
  have hChildren : ∀ e, e∈[(15,0,0),(15,0,1)] →
      PrefixTransitionCover [12] [] 1 0
        (fun result => result∈saved_rows_50683) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_12637 := saved_node_12637 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_12638 := saved_node_12638 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 9 [12] [] 1 0 1 1 8
    [(15,0,0),(15,0,1)] (fun result => result∈saved_rows_50683)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_030 hChildren result hResult

def saved_rows_50685 : List EndpointRow := [([0,9],1,1),([0,14],1,1)]

theorem saved_node_50685 :
    PlainNodeCoverage [9,12] [] 1 1 0 0 6 saved_rows_50685 := by
  have hChildren : ∀ e, e∈[(0,1,0),(0,1,1)] →
      PrefixTransitionCover [12] [] 1 1
        (fun result => result∈saved_rows_50685) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_12653 := saved_node_12653 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_12654 := saved_node_12654 child hChild
      have hLift : ((saved_rows_12654).map (prependEndpoint 0)).all
          (fun result => decide (result∈saved_rows_50685))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 0 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 9 [12] [] 1 1 0 0 6
    [(0,1,0),(0,1,1)] (fun result => result∈saved_rows_50685)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_031 hChildren result hResult

def saved_rows_50686 : List EndpointRow := []

theorem saved_node_50686 :
    PlainNodeCoverage [9,12] [] 1 1 0 1 7 saved_rows_50686 := by
  have hChildren : ∀ e, e∈[(5,0,0),(5,0,1)] →
      PrefixTransitionCover [12] [] 1 1
        (fun result => result∈saved_rows_50686) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_12647 := saved_node_12647 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_12648 := saved_node_12648 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 9 [12] [] 1 1 0 1 7
    [(5,0,0),(5,0,1)] (fun result => result∈saved_rows_50686)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_032 hChildren result hResult

def saved_rows_50660 : List EndpointRow := [([3,1,4],1,1)]

theorem saved_node_50660 :
    PlainNodeCoverage [15,9,12] [] 1 0 0 0 8 saved_rows_50660 := by
  have hChildren : ∀ e, e∈[(3,0,0),(3,0,1)] →
      PrefixTransitionCover [9,12] [] 1 0
        (fun result => result∈saved_rows_50660) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50658 := saved_node_50658 child hChild
      have hLift : ((saved_rows_50658).map (prependEndpoint 3)).all
          (fun result => decide (result∈saved_rows_50660))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 3 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50659 := saved_node_50659 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 15 [9,12] [] 1 0 0 0 8
    [(3,0,0),(3,0,1)] (fun result => result∈saved_rows_50660)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_010 hChildren result hResult

def saved_rows_50665 : List EndpointRow := [([7,11,4],0,1),([7,11,9],0,1)]

theorem saved_node_50665 :
    PlainNodeCoverage [15,9,12] [] 1 0 0 1 9 saved_rows_50665 := by
  have hChildren : ∀ e, e∈[(7,1,0),(7,1,1)] →
      PrefixTransitionCover [9,12] [] 1 0
        (fun result => result∈saved_rows_50665) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50663 := saved_node_50663 child hChild
      have hLift : ((saved_rows_50663).map (prependEndpoint 7)).all
          (fun result => decide (result∈saved_rows_50665))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 7 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50664 := saved_node_50664 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 15 [9,12] [] 1 0 0 1 9
    [(7,1,0),(7,1,1)] (fun result => result∈saved_rows_50665)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_013 hChildren result hResult

def saved_rows_50669 : List EndpointRow := [([13,0,9],1,1),([13,0,14],1,1)]

theorem saved_node_50669 :
    PlainNodeCoverage [15,9,12] [] 1 1 1 0 7 saved_rows_50669 := by
  have hChildren : ∀ e, e∈[(13,0,0),(13,0,1)] →
      PrefixTransitionCover [9,12] [] 1 1
        (fun result => result∈saved_rows_50669) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50667 := saved_node_50667 child hChild
      have hLift : ((saved_rows_50667).map (prependEndpoint 13)).all
          (fun result => decide (result∈saved_rows_50669))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 13 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50668 := saved_node_50668 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 15 [9,12] [] 1 1 1 0 7
    [(13,0,0),(13,0,1)] (fun result => result∈saved_rows_50669)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_017 hChildren result hResult

def saved_rows_50672 : List EndpointRow := [([17,10,14],0,1)]

theorem saved_node_50672 :
    PlainNodeCoverage [15,9,12] [] 1 1 1 1 8 saved_rows_50672 := by
  have hChildren : ∀ e, e∈[(17,1,0),(17,1,1)] →
      PrefixTransitionCover [9,12] [] 1 1
        (fun result => result∈saved_rows_50672) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50670 := saved_node_50670 child hChild
      have hLift : ((saved_rows_50670).map (prependEndpoint 17)).all
          (fun result => decide (result∈saved_rows_50672))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 17 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50671 := saved_node_50671 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 15 [9,12] [] 1 1 1 1 8
    [(17,1,0),(17,1,1)] (fun result => result∈saved_rows_50672)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_020 hChildren result hResult

def saved_rows_50677 : List EndpointRow := [([3,11,4],0,1),([3,11,9],0,1)]

theorem saved_node_50677 :
    PlainNodeCoverage [15,9,12] [] 0 0 0 0 8 saved_rows_50677 := by
  have hChildren : ∀ e, e∈[(3,1,0),(3,1,1)] →
      PrefixTransitionCover [9,12] [] 0 0
        (fun result => result∈saved_rows_50677) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50675 := saved_node_50675 child hChild
      have hLift : ((saved_rows_50675).map (prependEndpoint 3)).all
          (fun result => decide (result∈saved_rows_50677))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 3 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50676 := saved_node_50676 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 15 [9,12] [] 0 0 0 0 8
    [(3,1,0),(3,1,1)] (fun result => result∈saved_rows_50677)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_024 hChildren result hResult

def saved_rows_50680 : List EndpointRow := [([8,1,4],1,1)]

theorem saved_node_50680 :
    PlainNodeCoverage [15,9,12] [] 0 0 0 1 9 saved_rows_50680 := by
  have hChildren : ∀ e, e∈[(8,0,0),(8,0,1)] →
      PrefixTransitionCover [9,12] [] 0 0
        (fun result => result∈saved_rows_50680) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50678 := saved_node_50678 child hChild
      have hLift : ((saved_rows_50678).map (prependEndpoint 8)).all
          (fun result => decide (result∈saved_rows_50680))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 8 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50679 := saved_node_50679 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 15 [9,12] [] 0 0 0 1 9
    [(8,0,0),(8,0,1)] (fun result => result∈saved_rows_50680)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_027 hChildren result hResult

def saved_rows_50684 : List EndpointRow := [([13,10,14],0,1)]

theorem saved_node_50684 :
    PlainNodeCoverage [15,9,12] [] 0 1 1 0 7 saved_rows_50684 := by
  have hChildren : ∀ e, e∈[(13,1,0),(13,1,1)] →
      PrefixTransitionCover [9,12] [] 0 1
        (fun result => result∈saved_rows_50684) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50682 := saved_node_50682 child hChild
      have hLift : ((saved_rows_50682).map (prependEndpoint 13)).all
          (fun result => decide (result∈saved_rows_50684))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 13 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50683 := saved_node_50683 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 15 [9,12] [] 0 1 1 0 7
    [(13,1,0),(13,1,1)] (fun result => result∈saved_rows_50684)
    UniformCapLeftTailDynamics.Q7Query2174Cells02.cell_090 hChildren result hResult

def saved_rows_50687 : List EndpointRow := [([18,0,9],1,1),([18,0,14],1,1)]

theorem saved_node_50687 :
    PlainNodeCoverage [15,9,12] [] 0 1 1 1 8 saved_rows_50687 := by
  have hChildren : ∀ e, e∈[(18,0,0),(18,0,1)] →
      PrefixTransitionCover [9,12] [] 0 1
        (fun result => result∈saved_rows_50687) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50685 := saved_node_50685 child hChild
      have hLift : ((saved_rows_50685).map (prependEndpoint 18)).all
          (fun result => decide (result∈saved_rows_50687))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 18 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50686 := saved_node_50686 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 15 [9,12] [] 0 1 1 1 8
    [(18,0,0),(18,0,1)] (fun result => result∈saved_rows_50687)
    UniformCapLeftTailDynamics.Q7Query2174Cells02.cell_101 hChildren result hResult

def saved_rows_50691 : List EndpointRow := [([13,0,9],1,1),([13,0,14],1,1)]

theorem saved_node_50691 :
    PlainNodeCoverage [15,9,12] [] 1 0 1 0 8 saved_rows_50691 := by
  have hChildren : ∀ e, e∈[(13,0,0),(13,0,1)] →
      PrefixTransitionCover [9,12] [] 1 0
        (fun result => result∈saved_rows_50691) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50667 := saved_node_50667 child hChild
      have hLift : ((saved_rows_50667).map (prependEndpoint 13)).all
          (fun result => decide (result∈saved_rows_50691))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 13 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50668 := saved_node_50668 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 15 [9,12] [] 1 0 1 0 8
    [(13,0,0),(13,0,1)] (fun result => result∈saved_rows_50691)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_035 hChildren result hResult

def saved_rows_50692 : List EndpointRow := [([17,10,14],0,1)]

theorem saved_node_50692 :
    PlainNodeCoverage [15,9,12] [] 1 0 1 1 9 saved_rows_50692 := by
  have hChildren : ∀ e, e∈[(17,1,0),(17,1,1)] →
      PrefixTransitionCover [9,12] [] 1 0
        (fun result => result∈saved_rows_50692) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50670 := saved_node_50670 child hChild
      have hLift : ((saved_rows_50670).map (prependEndpoint 17)).all
          (fun result => decide (result∈saved_rows_50692))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 17 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50671 := saved_node_50671 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 15 [9,12] [] 1 0 1 1 9
    [(17,1,0),(17,1,1)] (fun result => result∈saved_rows_50692)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_036 hChildren result hResult

def saved_rows_50694 : List EndpointRow := [([3,1,4],1,1)]

theorem saved_node_50694 :
    PlainNodeCoverage [15,9,12] [] 1 1 0 0 7 saved_rows_50694 := by
  have hChildren : ∀ e, e∈[(3,0,0),(3,0,1)] →
      PrefixTransitionCover [9,12] [] 1 1
        (fun result => result∈saved_rows_50694) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50658 := saved_node_50658 child hChild
      have hLift : ((saved_rows_50658).map (prependEndpoint 3)).all
          (fun result => decide (result∈saved_rows_50694))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 3 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50659 := saved_node_50659 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 15 [9,12] [] 1 1 0 0 7
    [(3,0,0),(3,0,1)] (fun result => result∈saved_rows_50694)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_038 hChildren result hResult

def saved_rows_50695 : List EndpointRow := [([7,11,4],0,1),([7,11,9],0,1)]

theorem saved_node_50695 :
    PlainNodeCoverage [15,9,12] [] 1 1 0 1 8 saved_rows_50695 := by
  have hChildren : ∀ e, e∈[(7,1,0),(7,1,1)] →
      PrefixTransitionCover [9,12] [] 1 1
        (fun result => result∈saved_rows_50695) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50663 := saved_node_50663 child hChild
      have hLift : ((saved_rows_50663).map (prependEndpoint 7)).all
          (fun result => decide (result∈saved_rows_50695))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 7 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50664 := saved_node_50664 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 15 [9,12] [] 1 1 0 1 8
    [(7,1,0),(7,1,1)] (fun result => result∈saved_rows_50695)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_039 hChildren result hResult

def saved_rows_50698 : List EndpointRow := [([13,10,14],0,1)]

theorem saved_node_50698 :
    PlainNodeCoverage [15,9,12] [] 0 0 1 0 8 saved_rows_50698 := by
  have hChildren : ∀ e, e∈[(13,1,0),(13,1,1)] →
      PrefixTransitionCover [9,12] [] 0 0
        (fun result => result∈saved_rows_50698) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50682 := saved_node_50682 child hChild
      have hLift : ((saved_rows_50682).map (prependEndpoint 13)).all
          (fun result => decide (result∈saved_rows_50698))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 13 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50683 := saved_node_50683 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 15 [9,12] [] 0 0 1 0 8
    [(13,1,0),(13,1,1)] (fun result => result∈saved_rows_50698)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_041 hChildren result hResult

def saved_rows_50699 : List EndpointRow := [([18,0,9],1,1),([18,0,14],1,1)]

theorem saved_node_50699 :
    PlainNodeCoverage [15,9,12] [] 0 0 1 1 9 saved_rows_50699 := by
  have hChildren : ∀ e, e∈[(18,0,0),(18,0,1)] →
      PrefixTransitionCover [9,12] [] 0 0
        (fun result => result∈saved_rows_50699) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50685 := saved_node_50685 child hChild
      have hLift : ((saved_rows_50685).map (prependEndpoint 18)).all
          (fun result => decide (result∈saved_rows_50699))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 18 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50686 := saved_node_50686 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 15 [9,12] [] 0 0 1 1 9
    [(18,0,0),(18,0,1)] (fun result => result∈saved_rows_50699)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_042 hChildren result hResult

def saved_rows_50701 : List EndpointRow := [([3,11,4],0,1),([3,11,9],0,1)]

theorem saved_node_50701 :
    PlainNodeCoverage [15,9,12] [] 0 1 0 0 7 saved_rows_50701 := by
  have hChildren : ∀ e, e∈[(3,1,0),(3,1,1)] →
      PrefixTransitionCover [9,12] [] 0 1
        (fun result => result∈saved_rows_50701) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50675 := saved_node_50675 child hChild
      have hLift : ((saved_rows_50675).map (prependEndpoint 3)).all
          (fun result => decide (result∈saved_rows_50701))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 3 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50676 := saved_node_50676 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 15 [9,12] [] 0 1 0 0 7
    [(3,1,0),(3,1,1)] (fun result => result∈saved_rows_50701)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_044 hChildren result hResult

def saved_rows_50702 : List EndpointRow := [([8,1,4],1,1)]

theorem saved_node_50702 :
    PlainNodeCoverage [15,9,12] [] 0 1 0 1 8 saved_rows_50702 := by
  have hChildren : ∀ e, e∈[(8,0,0),(8,0,1)] →
      PrefixTransitionCover [9,12] [] 0 1
        (fun result => result∈saved_rows_50702) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50678 := saved_node_50678 child hChild
      have hLift : ((saved_rows_50678).map (prependEndpoint 8)).all
          (fun result => decide (result∈saved_rows_50702))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 8 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50679 := saved_node_50679 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 15 [9,12] [] 0 1 0 1 8
    [(8,0,0),(8,0,1)] (fun result => result∈saved_rows_50702)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_045 hChildren result hResult

def saved_rows_50666 : List EndpointRow := [([14,3,1,4],1,1),([14,7,11,4],0,1),([14,7,11,9],0,1)]

theorem saved_node_50666 :
    PlainNodeCoverage [16,15,9,12] [] 0 0 1 0 8 saved_rows_50666 := by
  have hChildren : ∀ e, e∈[(14,0,0),(14,0,1)] →
      PrefixTransitionCover [15,9,12] [] 0 0
        (fun result => result∈saved_rows_50666) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50660 := saved_node_50660 child hChild
      have hLift : ((saved_rows_50660).map (prependEndpoint 14)).all
          (fun result => decide (result∈saved_rows_50666))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 14 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50665 := saved_node_50665 child hChild
      have hLift : ((saved_rows_50665).map (prependEndpoint 14)).all
          (fun result => decide (result∈saved_rows_50666))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 14 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 16 [15,9,12] [] 0 0 1 0 8
    [(14,0,0),(14,0,1)] (fun result => result∈saved_rows_50666)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_014 hChildren result hResult

def saved_rows_50673 : List EndpointRow := [([18,13,0,9],1,1),([18,13,0,14],1,1),([18,17,10,14],0,1)]

theorem saved_node_50673 :
    PlainNodeCoverage [16,15,9,12] [] 0 0 1 1 9 saved_rows_50673 := by
  have hChildren : ∀ e, e∈[(18,1,0),(18,1,1)] →
      PrefixTransitionCover [15,9,12] [] 0 0
        (fun result => result∈saved_rows_50673) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50669 := saved_node_50669 child hChild
      have hLift : ((saved_rows_50669).map (prependEndpoint 18)).all
          (fun result => decide (result∈saved_rows_50673))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 18 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50672 := saved_node_50672 child hChild
      have hLift : ((saved_rows_50672).map (prependEndpoint 18)).all
          (fun result => decide (result∈saved_rows_50673))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 18 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 16 [15,9,12] [] 0 0 1 1 9
    [(18,1,0),(18,1,1)] (fun result => result∈saved_rows_50673)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_021 hChildren result hResult

def saved_rows_50681 : List EndpointRow := [([4,3,11,4],0,1),([4,3,11,9],0,1),([4,8,1,4],1,1)]

theorem saved_node_50681 :
    PlainNodeCoverage [16,15,9,12] [] 0 1 0 0 7 saved_rows_50681 := by
  have hChildren : ∀ e, e∈[(4,0,0),(4,0,1)] →
      PrefixTransitionCover [15,9,12] [] 0 1
        (fun result => result∈saved_rows_50681) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50677 := saved_node_50677 child hChild
      have hLift : ((saved_rows_50677).map (prependEndpoint 4)).all
          (fun result => decide (result∈saved_rows_50681))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 4 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50680 := saved_node_50680 child hChild
      have hLift : ((saved_rows_50680).map (prependEndpoint 4)).all
          (fun result => decide (result∈saved_rows_50681))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 4 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 16 [15,9,12] [] 0 1 0 0 7
    [(4,0,0),(4,0,1)] (fun result => result∈saved_rows_50681)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_028 hChildren result hResult

def saved_rows_50688 : List EndpointRow := [([8,13,10,14],0,1),([8,18,0,9],1,1),([8,18,0,14],1,1)]

theorem saved_node_50688 :
    PlainNodeCoverage [16,15,9,12] [] 0 1 0 1 8 saved_rows_50688 := by
  have hChildren : ∀ e, e∈[(8,1,0),(8,1,1)] →
      PrefixTransitionCover [15,9,12] [] 0 1
        (fun result => result∈saved_rows_50688) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50684 := saved_node_50684 child hChild
      have hLift : ((saved_rows_50684).map (prependEndpoint 8)).all
          (fun result => decide (result∈saved_rows_50688))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 8 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50687 := saved_node_50687 child hChild
      have hLift : ((saved_rows_50687).map (prependEndpoint 8)).all
          (fun result => decide (result∈saved_rows_50688))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 8 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 16 [15,9,12] [] 0 1 0 1 8
    [(8,1,0),(8,1,1)] (fun result => result∈saved_rows_50688)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_033 hChildren result hResult

def saved_rows_50693 : List EndpointRow := [([13,13,0,9],1,1),([13,13,0,14],1,1),([13,17,10,14],0,1)]

theorem saved_node_50693 :
    PlainNodeCoverage [16,15,9,12] [] 1 0 1 0 8 saved_rows_50693 := by
  have hChildren : ∀ e, e∈[(13,1,0),(13,1,1)] →
      PrefixTransitionCover [15,9,12] [] 1 0
        (fun result => result∈saved_rows_50693) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50691 := saved_node_50691 child hChild
      have hLift : ((saved_rows_50691).map (prependEndpoint 13)).all
          (fun result => decide (result∈saved_rows_50693))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 13 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50692 := saved_node_50692 child hChild
      have hLift : ((saved_rows_50692).map (prependEndpoint 13)).all
          (fun result => decide (result∈saved_rows_50693))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 13 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 16 [15,9,12] [] 1 0 1 0 8
    [(13,1,0),(13,1,1)] (fun result => result∈saved_rows_50693)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_037 hChildren result hResult

def saved_rows_50696 : List EndpointRow := [([18,3,1,4],1,1),([18,7,11,4],0,1),([18,7,11,9],0,1)]

theorem saved_node_50696 :
    PlainNodeCoverage [16,15,9,12] [] 1 0 1 1 9 saved_rows_50696 := by
  have hChildren : ∀ e, e∈[(18,0,0),(18,0,1)] →
      PrefixTransitionCover [15,9,12] [] 1 0
        (fun result => result∈saved_rows_50696) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50694 := saved_node_50694 child hChild
      have hLift : ((saved_rows_50694).map (prependEndpoint 18)).all
          (fun result => decide (result∈saved_rows_50696))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 18 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50695 := saved_node_50695 child hChild
      have hLift : ((saved_rows_50695).map (prependEndpoint 18)).all
          (fun result => decide (result∈saved_rows_50696))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 18 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 16 [15,9,12] [] 1 0 1 1 9
    [(18,0,0),(18,0,1)] (fun result => result∈saved_rows_50696)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_040 hChildren result hResult

def saved_rows_50700 : List EndpointRow := [([3,13,10,14],0,1),([3,18,0,9],1,1),([3,18,0,14],1,1)]

theorem saved_node_50700 :
    PlainNodeCoverage [16,15,9,12] [] 1 1 0 0 7 saved_rows_50700 := by
  have hChildren : ∀ e, e∈[(3,1,0),(3,1,1)] →
      PrefixTransitionCover [15,9,12] [] 1 1
        (fun result => result∈saved_rows_50700) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50698 := saved_node_50698 child hChild
      have hLift : ((saved_rows_50698).map (prependEndpoint 3)).all
          (fun result => decide (result∈saved_rows_50700))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 3 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50699 := saved_node_50699 child hChild
      have hLift : ((saved_rows_50699).map (prependEndpoint 3)).all
          (fun result => decide (result∈saved_rows_50700))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 3 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 16 [15,9,12] [] 1 1 0 0 7
    [(3,1,0),(3,1,1)] (fun result => result∈saved_rows_50700)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_043 hChildren result hResult

def saved_rows_50703 : List EndpointRow := [([8,3,11,4],0,1),([8,3,11,9],0,1),([8,8,1,4],1,1)]

theorem saved_node_50703 :
    PlainNodeCoverage [16,15,9,12] [] 1 1 0 1 8 saved_rows_50703 := by
  have hChildren : ∀ e, e∈[(8,0,0),(8,0,1)] →
      PrefixTransitionCover [15,9,12] [] 1 1
        (fun result => result∈saved_rows_50703) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50701 := saved_node_50701 child hChild
      have hLift : ((saved_rows_50701).map (prependEndpoint 8)).all
          (fun result => decide (result∈saved_rows_50703))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 8 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50702 := saved_node_50702 child hChild
      have hLift : ((saved_rows_50702).map (prependEndpoint 8)).all
          (fun result => decide (result∈saved_rows_50703))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 8 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 16 [15,9,12] [] 1 1 0 1 8
    [(8,0,0),(8,0,1)] (fun result => result∈saved_rows_50703)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_046 hChildren result hResult

def saved_rows_50707 : List EndpointRow := [([4,3,11,4],0,1),([4,3,11,9],0,1),([4,8,1,4],1,1)]

theorem saved_node_50707 :
    PlainNodeCoverage [16,15,9,12] [] 0 0 0 0 8 saved_rows_50707 := by
  have hChildren : ∀ e, e∈[(4,0,0),(4,0,1)] →
      PrefixTransitionCover [15,9,12] [] 0 0
        (fun result => result∈saved_rows_50707) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50677 := saved_node_50677 child hChild
      have hLift : ((saved_rows_50677).map (prependEndpoint 4)).all
          (fun result => decide (result∈saved_rows_50707))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 4 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50680 := saved_node_50680 child hChild
      have hLift : ((saved_rows_50680).map (prependEndpoint 4)).all
          (fun result => decide (result∈saved_rows_50707))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 4 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 16 [15,9,12] [] 0 0 0 0 8
    [(4,0,0),(4,0,1)] (fun result => result∈saved_rows_50707)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_049 hChildren result hResult

def saved_rows_50708 : List EndpointRow := [([8,13,10,14],0,1),([8,18,0,9],1,1),([8,18,0,14],1,1)]

theorem saved_node_50708 :
    PlainNodeCoverage [16,15,9,12] [] 0 0 0 1 9 saved_rows_50708 := by
  have hChildren : ∀ e, e∈[(8,1,0),(8,1,1)] →
      PrefixTransitionCover [15,9,12] [] 0 0
        (fun result => result∈saved_rows_50708) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50684 := saved_node_50684 child hChild
      have hLift : ((saved_rows_50684).map (prependEndpoint 8)).all
          (fun result => decide (result∈saved_rows_50708))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 8 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50687 := saved_node_50687 child hChild
      have hLift : ((saved_rows_50687).map (prependEndpoint 8)).all
          (fun result => decide (result∈saved_rows_50708))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 8 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 16 [15,9,12] [] 0 0 0 1 9
    [(8,1,0),(8,1,1)] (fun result => result∈saved_rows_50708)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_050 hChildren result hResult

def saved_rows_50710 : List EndpointRow := [([14,3,1,4],1,1),([14,7,11,4],0,1),([14,7,11,9],0,1)]

theorem saved_node_50710 :
    PlainNodeCoverage [16,15,9,12] [] 0 1 1 0 7 saved_rows_50710 := by
  have hChildren : ∀ e, e∈[(14,0,0),(14,0,1)] →
      PrefixTransitionCover [15,9,12] [] 0 1
        (fun result => result∈saved_rows_50710) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50660 := saved_node_50660 child hChild
      have hLift : ((saved_rows_50660).map (prependEndpoint 14)).all
          (fun result => decide (result∈saved_rows_50710))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 14 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50665 := saved_node_50665 child hChild
      have hLift : ((saved_rows_50665).map (prependEndpoint 14)).all
          (fun result => decide (result∈saved_rows_50710))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 14 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 16 [15,9,12] [] 0 1 1 0 7
    [(14,0,0),(14,0,1)] (fun result => result∈saved_rows_50710)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_051 hChildren result hResult

def saved_rows_50711 : List EndpointRow := [([18,13,0,9],1,1),([18,13,0,14],1,1),([18,17,10,14],0,1)]

theorem saved_node_50711 :
    PlainNodeCoverage [16,15,9,12] [] 0 1 1 1 8 saved_rows_50711 := by
  have hChildren : ∀ e, e∈[(18,1,0),(18,1,1)] →
      PrefixTransitionCover [15,9,12] [] 0 1
        (fun result => result∈saved_rows_50711) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50669 := saved_node_50669 child hChild
      have hLift : ((saved_rows_50669).map (prependEndpoint 18)).all
          (fun result => decide (result∈saved_rows_50711))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 18 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50672 := saved_node_50672 child hChild
      have hLift : ((saved_rows_50672).map (prependEndpoint 18)).all
          (fun result => decide (result∈saved_rows_50711))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 18 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 16 [15,9,12] [] 0 1 1 1 8
    [(18,1,0),(18,1,1)] (fun result => result∈saved_rows_50711)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_052 hChildren result hResult

def saved_rows_50714 : List EndpointRow := [([3,13,10,14],0,1),([3,18,0,9],1,1),([3,18,0,14],1,1)]

theorem saved_node_50714 :
    PlainNodeCoverage [16,15,9,12] [] 1 0 0 0 8 saved_rows_50714 := by
  have hChildren : ∀ e, e∈[(3,1,0),(3,1,1)] →
      PrefixTransitionCover [15,9,12] [] 1 0
        (fun result => result∈saved_rows_50714) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50698 := saved_node_50698 child hChild
      have hLift : ((saved_rows_50698).map (prependEndpoint 3)).all
          (fun result => decide (result∈saved_rows_50714))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 3 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50699 := saved_node_50699 child hChild
      have hLift : ((saved_rows_50699).map (prependEndpoint 3)).all
          (fun result => decide (result∈saved_rows_50714))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 3 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 16 [15,9,12] [] 1 0 0 0 8
    [(3,1,0),(3,1,1)] (fun result => result∈saved_rows_50714)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_054 hChildren result hResult

def saved_rows_50715 : List EndpointRow := [([8,3,11,4],0,1),([8,3,11,9],0,1),([8,8,1,4],1,1)]

theorem saved_node_50715 :
    PlainNodeCoverage [16,15,9,12] [] 1 0 0 1 9 saved_rows_50715 := by
  have hChildren : ∀ e, e∈[(8,0,0),(8,0,1)] →
      PrefixTransitionCover [15,9,12] [] 1 0
        (fun result => result∈saved_rows_50715) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50701 := saved_node_50701 child hChild
      have hLift : ((saved_rows_50701).map (prependEndpoint 8)).all
          (fun result => decide (result∈saved_rows_50715))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 8 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50702 := saved_node_50702 child hChild
      have hLift : ((saved_rows_50702).map (prependEndpoint 8)).all
          (fun result => decide (result∈saved_rows_50715))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 8 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 16 [15,9,12] [] 1 0 0 1 9
    [(8,0,0),(8,0,1)] (fun result => result∈saved_rows_50715)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_055 hChildren result hResult

def saved_rows_50717 : List EndpointRow := [([13,13,0,9],1,1),([13,13,0,14],1,1),([13,17,10,14],0,1)]

theorem saved_node_50717 :
    PlainNodeCoverage [16,15,9,12] [] 1 1 1 0 7 saved_rows_50717 := by
  have hChildren : ∀ e, e∈[(13,1,0),(13,1,1)] →
      PrefixTransitionCover [15,9,12] [] 1 1
        (fun result => result∈saved_rows_50717) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50691 := saved_node_50691 child hChild
      have hLift : ((saved_rows_50691).map (prependEndpoint 13)).all
          (fun result => decide (result∈saved_rows_50717))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 13 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50692 := saved_node_50692 child hChild
      have hLift : ((saved_rows_50692).map (prependEndpoint 13)).all
          (fun result => decide (result∈saved_rows_50717))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 13 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 16 [15,9,12] [] 1 1 1 0 7
    [(13,1,0),(13,1,1)] (fun result => result∈saved_rows_50717)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_056 hChildren result hResult

def saved_rows_50718 : List EndpointRow := [([18,3,1,4],1,1),([18,7,11,4],0,1),([18,7,11,9],0,1)]

theorem saved_node_50718 :
    PlainNodeCoverage [16,15,9,12] [] 1 1 1 1 8 saved_rows_50718 := by
  have hChildren : ∀ e, e∈[(18,0,0),(18,0,1)] →
      PrefixTransitionCover [15,9,12] [] 1 1
        (fun result => result∈saved_rows_50718) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50694 := saved_node_50694 child hChild
      have hLift : ((saved_rows_50694).map (prependEndpoint 18)).all
          (fun result => decide (result∈saved_rows_50718))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 18 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50695 := saved_node_50695 child hChild
      have hLift : ((saved_rows_50695).map (prependEndpoint 18)).all
          (fun result => decide (result∈saved_rows_50718))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 18 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 16 [15,9,12] [] 1 1 1 1 8
    [(18,0,0),(18,0,1)] (fun result => result∈saved_rows_50718)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_057 hChildren result hResult

def saved_rows_50674 : List EndpointRow := [([3,14,3,1,4],1,1),([3,14,7,11,4],0,1),([3,14,7,11,9],0,1),([3,18,13,0,9],1,1),([3,18,13,0,14],1,1),([3,18,17,10,14],0,1)]

theorem saved_node_50674 :
    PlainNodeCoverage [12,16,15,9,12] [] 1 0 0 0 4 saved_rows_50674 := by
  have hChildren : ∀ e, e∈[(3,1,0),(3,1,1)] →
      PrefixTransitionCover [16,15,9,12] [] 1 0
        (fun result => result∈saved_rows_50674) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50666 := saved_node_50666 child hChild
      have hLift : ((saved_rows_50666).map (prependEndpoint 3)).all
          (fun result => decide (result∈saved_rows_50674))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 3 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50673 := saved_node_50673 child hChild
      have hLift : ((saved_rows_50673).map (prependEndpoint 3)).all
          (fun result => decide (result∈saved_rows_50674))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 3 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 12 [16,15,9,12] [] 1 0 0 0 4
    [(3,1,0),(3,1,1)] (fun result => result∈saved_rows_50674)
    UniformCapLeftTailDynamics.Q7Query2475Cells01.cell_066 hChildren result hResult

def saved_rows_50689 : List EndpointRow := [([8,4,3,11,4],0,1),([8,4,3,11,9],0,1),([8,4,8,1,4],1,1),([8,8,13,10,14],0,1),([8,8,18,0,9],1,1),([8,8,18,0,14],1,1)]

theorem saved_node_50689 :
    PlainNodeCoverage [12,16,15,9,12] [] 1 0 0 1 5 saved_rows_50689 := by
  have hChildren : ∀ e, e∈[(8,0,0),(8,0,1)] →
      PrefixTransitionCover [16,15,9,12] [] 1 0
        (fun result => result∈saved_rows_50689) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50681 := saved_node_50681 child hChild
      have hLift : ((saved_rows_50681).map (prependEndpoint 8)).all
          (fun result => decide (result∈saved_rows_50689))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 8 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50688 := saved_node_50688 child hChild
      have hLift : ((saved_rows_50688).map (prependEndpoint 8)).all
          (fun result => decide (result∈saved_rows_50689))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 8 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 12 [16,15,9,12] [] 1 0 0 1 5
    [(8,0,0),(8,0,1)] (fun result => result∈saved_rows_50689)
    UniformCapLeftTailDynamics.Q7Query2475Cells01.cell_067 hChildren result hResult

def saved_rows_50697 : List EndpointRow := [([13,13,13,0,9],1,1),([13,13,13,0,14],1,1),([13,13,17,10,14],0,1),([13,18,3,1,4],1,1),([13,18,7,11,4],0,1),([13,18,7,11,9],0,1)]

theorem saved_node_50697 :
    PlainNodeCoverage [12,16,15,9,12] [] 1 1 1 0 3 saved_rows_50697 := by
  have hChildren : ∀ e, e∈[(13,1,0),(13,1,1)] →
      PrefixTransitionCover [16,15,9,12] [] 1 1
        (fun result => result∈saved_rows_50697) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50693 := saved_node_50693 child hChild
      have hLift : ((saved_rows_50693).map (prependEndpoint 13)).all
          (fun result => decide (result∈saved_rows_50697))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 13 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50696 := saved_node_50696 child hChild
      have hLift : ((saved_rows_50696).map (prependEndpoint 13)).all
          (fun result => decide (result∈saved_rows_50697))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 13 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 12 [16,15,9,12] [] 1 1 1 0 3
    [(13,1,0),(13,1,1)] (fun result => result∈saved_rows_50697)
    UniformCapLeftTailDynamics.Q7Query2475Cells01.cell_068 hChildren result hResult

def saved_rows_50704 : List EndpointRow := [([18,3,13,10,14],0,1),([18,3,18,0,9],1,1),([18,3,18,0,14],1,1),([18,8,3,11,4],0,1),([18,8,3,11,9],0,1),([18,8,8,1,4],1,1)]

theorem saved_node_50704 :
    PlainNodeCoverage [12,16,15,9,12] [] 1 1 1 1 4 saved_rows_50704 := by
  have hChildren : ∀ e, e∈[(18,0,0),(18,0,1)] →
      PrefixTransitionCover [16,15,9,12] [] 1 1
        (fun result => result∈saved_rows_50704) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50700 := saved_node_50700 child hChild
      have hLift : ((saved_rows_50700).map (prependEndpoint 18)).all
          (fun result => decide (result∈saved_rows_50704))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 18 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50703 := saved_node_50703 child hChild
      have hLift : ((saved_rows_50703).map (prependEndpoint 18)).all
          (fun result => decide (result∈saved_rows_50704))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 18 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 12 [16,15,9,12] [] 1 1 1 1 4
    [(18,0,0),(18,0,1)] (fun result => result∈saved_rows_50704)
    UniformCapLeftTailDynamics.Q7Query2475Cells01.cell_069 hChildren result hResult

def saved_rows_50709 : List EndpointRow := [([4,4,3,11,4],0,1),([4,4,3,11,9],0,1),([4,4,8,1,4],1,1),([4,8,13,10,14],0,1),([4,8,18,0,9],1,1),([4,8,18,0,14],1,1)]

theorem saved_node_50709 :
    PlainNodeCoverage [12,16,15,9,12] [] 0 0 0 0 4 saved_rows_50709 := by
  have hChildren : ∀ e, e∈[(4,0,0),(4,0,1)] →
      PrefixTransitionCover [16,15,9,12] [] 0 0
        (fun result => result∈saved_rows_50709) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50707 := saved_node_50707 child hChild
      have hLift : ((saved_rows_50707).map (prependEndpoint 4)).all
          (fun result => decide (result∈saved_rows_50709))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 4 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50708 := saved_node_50708 child hChild
      have hLift : ((saved_rows_50708).map (prependEndpoint 4)).all
          (fun result => decide (result∈saved_rows_50709))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 4 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 12 [16,15,9,12] [] 0 0 0 0 4
    [(4,0,0),(4,0,1)] (fun result => result∈saved_rows_50709)
    UniformCapLeftTailDynamics.Q7Query2475Cells01.cell_070 hChildren result hResult

def saved_rows_50712 : List EndpointRow := [([8,14,3,1,4],1,1),([8,14,7,11,4],0,1),([8,14,7,11,9],0,1),([8,18,13,0,9],1,1),([8,18,13,0,14],1,1),([8,18,17,10,14],0,1)]

theorem saved_node_50712 :
    PlainNodeCoverage [12,16,15,9,12] [] 0 0 0 1 5 saved_rows_50712 := by
  have hChildren : ∀ e, e∈[(8,1,0),(8,1,1)] →
      PrefixTransitionCover [16,15,9,12] [] 0 0
        (fun result => result∈saved_rows_50712) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50710 := saved_node_50710 child hChild
      have hLift : ((saved_rows_50710).map (prependEndpoint 8)).all
          (fun result => decide (result∈saved_rows_50712))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 8 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50711 := saved_node_50711 child hChild
      have hLift : ((saved_rows_50711).map (prependEndpoint 8)).all
          (fun result => decide (result∈saved_rows_50712))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 8 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 12 [16,15,9,12] [] 0 0 0 1 5
    [(8,1,0),(8,1,1)] (fun result => result∈saved_rows_50712)
    UniformCapLeftTailDynamics.Q7Query2475Cells01.cell_071 hChildren result hResult

def saved_rows_50716 : List EndpointRow := [([14,3,13,10,14],0,1),([14,3,18,0,9],1,1),([14,3,18,0,14],1,1),([14,8,3,11,4],0,1),([14,8,3,11,9],0,1),([14,8,8,1,4],1,1)]

theorem saved_node_50716 :
    PlainNodeCoverage [12,16,15,9,12] [] 0 1 1 0 3 saved_rows_50716 := by
  have hChildren : ∀ e, e∈[(14,0,0),(14,0,1)] →
      PrefixTransitionCover [16,15,9,12] [] 0 1
        (fun result => result∈saved_rows_50716) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50714 := saved_node_50714 child hChild
      have hLift : ((saved_rows_50714).map (prependEndpoint 14)).all
          (fun result => decide (result∈saved_rows_50716))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 14 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50715 := saved_node_50715 child hChild
      have hLift : ((saved_rows_50715).map (prependEndpoint 14)).all
          (fun result => decide (result∈saved_rows_50716))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 14 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 12 [16,15,9,12] [] 0 1 1 0 3
    [(14,0,0),(14,0,1)] (fun result => result∈saved_rows_50716)
    UniformCapLeftTailDynamics.Q7Query2475Cells01.cell_072 hChildren result hResult

def saved_rows_50719 : List EndpointRow := [([18,13,13,0,9],1,1),([18,13,13,0,14],1,1),([18,13,17,10,14],0,1),([18,18,3,1,4],1,1),([18,18,7,11,4],0,1),([18,18,7,11,9],0,1)]

theorem saved_node_50719 :
    PlainNodeCoverage [12,16,15,9,12] [] 0 1 1 1 4 saved_rows_50719 := by
  have hChildren : ∀ e, e∈[(18,1,0),(18,1,1)] →
      PrefixTransitionCover [16,15,9,12] [] 0 1
        (fun result => result∈saved_rows_50719) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50717 := saved_node_50717 child hChild
      have hLift : ((saved_rows_50717).map (prependEndpoint 18)).all
          (fun result => decide (result∈saved_rows_50719))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 18 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50718 := saved_node_50718 child hChild
      have hLift : ((saved_rows_50718).map (prependEndpoint 18)).all
          (fun result => decide (result∈saved_rows_50719))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 18 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 12 [16,15,9,12] [] 0 1 1 1 4
    [(18,1,0),(18,1,1)] (fun result => result∈saved_rows_50719)
    UniformCapLeftTailDynamics.Q7Query2475Cells01.cell_073 hChildren result hResult

def saved_rows_50723 : List EndpointRow := [([13,13,13,0,9],1,1),([13,13,13,0,14],1,1),([13,13,17,10,14],0,1),([13,18,3,1,4],1,1),([13,18,7,11,4],0,1),([13,18,7,11,9],0,1)]

theorem saved_node_50723 :
    PlainNodeCoverage [12,16,15,9,12] [] 1 0 1 0 4 saved_rows_50723 := by
  have hChildren : ∀ e, e∈[(13,1,0),(13,1,1)] →
      PrefixTransitionCover [16,15,9,12] [] 1 0
        (fun result => result∈saved_rows_50723) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50693 := saved_node_50693 child hChild
      have hLift : ((saved_rows_50693).map (prependEndpoint 13)).all
          (fun result => decide (result∈saved_rows_50723))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 13 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50696 := saved_node_50696 child hChild
      have hLift : ((saved_rows_50696).map (prependEndpoint 13)).all
          (fun result => decide (result∈saved_rows_50723))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 13 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 12 [16,15,9,12] [] 1 0 1 0 4
    [(13,1,0),(13,1,1)] (fun result => result∈saved_rows_50723)
    UniformCapLeftTailDynamics.Q7Query2475Cells01.cell_047 hChildren result hResult

def saved_rows_50724 : List EndpointRow := [([18,3,13,10,14],0,1),([18,3,18,0,9],1,1),([18,3,18,0,14],1,1),([18,8,3,11,4],0,1),([18,8,3,11,9],0,1),([18,8,8,1,4],1,1)]

theorem saved_node_50724 :
    PlainNodeCoverage [12,16,15,9,12] [] 1 0 1 1 5 saved_rows_50724 := by
  have hChildren : ∀ e, e∈[(18,0,0),(18,0,1)] →
      PrefixTransitionCover [16,15,9,12] [] 1 0
        (fun result => result∈saved_rows_50724) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50700 := saved_node_50700 child hChild
      have hLift : ((saved_rows_50700).map (prependEndpoint 18)).all
          (fun result => decide (result∈saved_rows_50724))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 18 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50703 := saved_node_50703 child hChild
      have hLift : ((saved_rows_50703).map (prependEndpoint 18)).all
          (fun result => decide (result∈saved_rows_50724))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 18 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 12 [16,15,9,12] [] 1 0 1 1 5
    [(18,0,0),(18,0,1)] (fun result => result∈saved_rows_50724)
    UniformCapLeftTailDynamics.Q7Query2475Cells01.cell_050 hChildren result hResult

def saved_rows_50726 : List EndpointRow := [([3,14,3,1,4],1,1),([3,14,7,11,4],0,1),([3,14,7,11,9],0,1),([3,18,13,0,9],1,1),([3,18,13,0,14],1,1),([3,18,17,10,14],0,1)]

theorem saved_node_50726 :
    PlainNodeCoverage [12,16,15,9,12] [] 1 1 0 0 3 saved_rows_50726 := by
  have hChildren : ∀ e, e∈[(3,1,0),(3,1,1)] →
      PrefixTransitionCover [16,15,9,12] [] 1 1
        (fun result => result∈saved_rows_50726) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50666 := saved_node_50666 child hChild
      have hLift : ((saved_rows_50666).map (prependEndpoint 3)).all
          (fun result => decide (result∈saved_rows_50726))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 3 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50673 := saved_node_50673 child hChild
      have hLift : ((saved_rows_50673).map (prependEndpoint 3)).all
          (fun result => decide (result∈saved_rows_50726))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 3 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 12 [16,15,9,12] [] 1 1 0 0 3
    [(3,1,0),(3,1,1)] (fun result => result∈saved_rows_50726)
    UniformCapLeftTailDynamics.Q7Query2475Cells01.cell_053 hChildren result hResult

def saved_rows_50727 : List EndpointRow := [([8,4,3,11,4],0,1),([8,4,3,11,9],0,1),([8,4,8,1,4],1,1),([8,8,13,10,14],0,1),([8,8,18,0,9],1,1),([8,8,18,0,14],1,1)]

theorem saved_node_50727 :
    PlainNodeCoverage [12,16,15,9,12] [] 1 1 0 1 4 saved_rows_50727 := by
  have hChildren : ∀ e, e∈[(8,0,0),(8,0,1)] →
      PrefixTransitionCover [16,15,9,12] [] 1 1
        (fun result => result∈saved_rows_50727) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50681 := saved_node_50681 child hChild
      have hLift : ((saved_rows_50681).map (prependEndpoint 8)).all
          (fun result => decide (result∈saved_rows_50727))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 8 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50688 := saved_node_50688 child hChild
      have hLift : ((saved_rows_50688).map (prependEndpoint 8)).all
          (fun result => decide (result∈saved_rows_50727))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 8 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 12 [16,15,9,12] [] 1 1 0 1 4
    [(8,0,0),(8,0,1)] (fun result => result∈saved_rows_50727)
    UniformCapLeftTailDynamics.Q7Query2475Cells01.cell_060 hChildren result hResult

def saved_rows_50730 : List EndpointRow := [([14,3,13,10,14],0,1),([14,3,18,0,9],1,1),([14,3,18,0,14],1,1),([14,8,3,11,4],0,1),([14,8,3,11,9],0,1),([14,8,8,1,4],1,1)]

theorem saved_node_50730 :
    PlainNodeCoverage [12,16,15,9,12] [] 0 0 1 0 4 saved_rows_50730 := by
  have hChildren : ∀ e, e∈[(14,0,0),(14,0,1)] →
      PrefixTransitionCover [16,15,9,12] [] 0 0
        (fun result => result∈saved_rows_50730) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50714 := saved_node_50714 child hChild
      have hLift : ((saved_rows_50714).map (prependEndpoint 14)).all
          (fun result => decide (result∈saved_rows_50730))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 14 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50715 := saved_node_50715 child hChild
      have hLift : ((saved_rows_50715).map (prependEndpoint 14)).all
          (fun result => decide (result∈saved_rows_50730))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 14 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 12 [16,15,9,12] [] 0 0 1 0 4
    [(14,0,0),(14,0,1)] (fun result => result∈saved_rows_50730)
    UniformCapLeftTailDynamics.Q7Query2475Cells01.cell_062 hChildren result hResult

def saved_rows_50731 : List EndpointRow := [([18,13,13,0,9],1,1),([18,13,13,0,14],1,1),([18,13,17,10,14],0,1),([18,18,3,1,4],1,1),([18,18,7,11,4],0,1),([18,18,7,11,9],0,1)]

theorem saved_node_50731 :
    PlainNodeCoverage [12,16,15,9,12] [] 0 0 1 1 5 saved_rows_50731 := by
  have hChildren : ∀ e, e∈[(18,1,0),(18,1,1)] →
      PrefixTransitionCover [16,15,9,12] [] 0 0
        (fun result => result∈saved_rows_50731) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50717 := saved_node_50717 child hChild
      have hLift : ((saved_rows_50717).map (prependEndpoint 18)).all
          (fun result => decide (result∈saved_rows_50731))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 18 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50718 := saved_node_50718 child hChild
      have hLift : ((saved_rows_50718).map (prependEndpoint 18)).all
          (fun result => decide (result∈saved_rows_50731))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 18 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 12 [16,15,9,12] [] 0 0 1 1 5
    [(18,1,0),(18,1,1)] (fun result => result∈saved_rows_50731)
    UniformCapLeftTailDynamics.Q7Query2475Cells01.cell_063 hChildren result hResult

def saved_rows_50733 : List EndpointRow := [([4,4,3,11,4],0,1),([4,4,3,11,9],0,1),([4,4,8,1,4],1,1),([4,8,13,10,14],0,1),([4,8,18,0,9],1,1),([4,8,18,0,14],1,1)]

theorem saved_node_50733 :
    PlainNodeCoverage [12,16,15,9,12] [] 0 1 0 0 3 saved_rows_50733 := by
  have hChildren : ∀ e, e∈[(4,0,0),(4,0,1)] →
      PrefixTransitionCover [16,15,9,12] [] 0 1
        (fun result => result∈saved_rows_50733) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50707 := saved_node_50707 child hChild
      have hLift : ((saved_rows_50707).map (prependEndpoint 4)).all
          (fun result => decide (result∈saved_rows_50733))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 4 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50708 := saved_node_50708 child hChild
      have hLift : ((saved_rows_50708).map (prependEndpoint 4)).all
          (fun result => decide (result∈saved_rows_50733))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 4 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 12 [16,15,9,12] [] 0 1 0 0 3
    [(4,0,0),(4,0,1)] (fun result => result∈saved_rows_50733)
    UniformCapLeftTailDynamics.Q7Query2475Cells01.cell_064 hChildren result hResult

def saved_rows_50734 : List EndpointRow := [([8,14,3,1,4],1,1),([8,14,7,11,4],0,1),([8,14,7,11,9],0,1),([8,18,13,0,9],1,1),([8,18,13,0,14],1,1),([8,18,17,10,14],0,1)]

theorem saved_node_50734 :
    PlainNodeCoverage [12,16,15,9,12] [] 0 1 0 1 4 saved_rows_50734 := by
  have hChildren : ∀ e, e∈[(8,1,0),(8,1,1)] →
      PrefixTransitionCover [16,15,9,12] [] 0 1
        (fun result => result∈saved_rows_50734) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50710 := saved_node_50710 child hChild
      have hLift : ((saved_rows_50710).map (prependEndpoint 8)).all
          (fun result => decide (result∈saved_rows_50734))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 8 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50711 := saved_node_50711 child hChild
      have hLift : ((saved_rows_50711).map (prependEndpoint 8)).all
          (fun result => decide (result∈saved_rows_50734))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 8 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 12 [16,15,9,12] [] 0 1 0 1 4
    [(8,1,0),(8,1,1)] (fun result => result∈saved_rows_50734)
    UniformCapLeftTailDynamics.Q7Query2475Cells01.cell_065 hChildren result hResult

def saved_rows_50690 : List EndpointRow := [([12,3,14,3,1,4],1,1),([12,3,14,7,11,4],0,1),([12,3,14,7,11,9],0,1),([12,3,18,13,0,9],1,1),([12,3,18,13,0,14],1,1),([12,3,18,17,10,14],0,1),([12,8,4,3,11,4],0,1),([12,8,4,3,11,9],0,1),([12,8,4,8,1,4],1,1),([12,8,8,13,10,14],0,1),([12,8,8,18,0,9],1,1),([12,8,8,18,0,14],1,1)]

theorem saved_node_50690 :
    PlainNodeCoverage [5,12,16,15,9,12] [] 0 0 1 0 1 saved_rows_50690 := by
  have hChildren : ∀ e, e∈[(12,0,0),(12,0,1)] →
      PrefixTransitionCover [12,16,15,9,12] [] 0 0
        (fun result => result∈saved_rows_50690) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50674 := saved_node_50674 child hChild
      have hLift : ((saved_rows_50674).map (prependEndpoint 12)).all
          (fun result => decide (result∈saved_rows_50690))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 12 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50689 := saved_node_50689 child hChild
      have hLift : ((saved_rows_50689).map (prependEndpoint 12)).all
          (fun result => decide (result∈saved_rows_50690))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 12 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [12,16,15,9,12] [] 0 0 1 0 1
    [(12,0,0),(12,0,1)] (fun result => result∈saved_rows_50690)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_034 hChildren result hResult

def saved_rows_50705 : List EndpointRow := [([16,13,13,13,0,9],1,1),([16,13,13,13,0,14],1,1),([16,13,13,17,10,14],0,1),([16,13,18,3,1,4],1,1),([16,13,18,7,11,4],0,1),([16,13,18,7,11,9],0,1),([16,18,3,13,10,14],0,1),([16,18,3,18,0,9],1,1),([16,18,3,18,0,14],1,1),([16,18,8,3,11,4],0,1),([16,18,8,3,11,9],0,1),([16,18,8,8,1,4],1,1)]

theorem saved_node_50705 :
    PlainNodeCoverage [5,12,16,15,9,12] [] 0 0 1 1 2 saved_rows_50705 := by
  have hChildren : ∀ e, e∈[(16,1,0),(16,1,1)] →
      PrefixTransitionCover [12,16,15,9,12] [] 0 0
        (fun result => result∈saved_rows_50705) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50697 := saved_node_50697 child hChild
      have hLift : ((saved_rows_50697).map (prependEndpoint 16)).all
          (fun result => decide (result∈saved_rows_50705))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 16 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50704 := saved_node_50704 child hChild
      have hLift : ((saved_rows_50704).map (prependEndpoint 16)).all
          (fun result => decide (result∈saved_rows_50705))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 16 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [12,16,15,9,12] [] 0 0 1 1 2
    [(16,1,0),(16,1,1)] (fun result => result∈saved_rows_50705)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_047 hChildren result hResult

def saved_rows_50713 : List EndpointRow := [([2,4,4,3,11,4],0,1),([2,4,4,3,11,9],0,1),([2,4,4,8,1,4],1,1),([2,4,8,13,10,14],0,1),([2,4,8,18,0,9],1,1),([2,4,8,18,0,14],1,1),([2,8,14,3,1,4],1,1),([2,8,14,7,11,4],0,1),([2,8,14,7,11,9],0,1),([2,8,18,13,0,9],1,1),([2,8,18,13,0,14],1,1),([2,8,18,17,10,14],0,1)]

theorem saved_node_50713 :
    PlainNodeCoverage [5,12,16,15,9,12] [] 0 1 0 0 0 saved_rows_50713 := by
  have hChildren : ∀ e, e∈[(2,0,0),(2,0,1)] →
      PrefixTransitionCover [12,16,15,9,12] [] 0 1
        (fun result => result∈saved_rows_50713) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50709 := saved_node_50709 child hChild
      have hLift : ((saved_rows_50709).map (prependEndpoint 2)).all
          (fun result => decide (result∈saved_rows_50713))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 2 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50712 := saved_node_50712 child hChild
      have hLift : ((saved_rows_50712).map (prependEndpoint 2)).all
          (fun result => decide (result∈saved_rows_50713))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 2 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [12,16,15,9,12] [] 0 1 0 0 0
    [(2,0,0),(2,0,1)] (fun result => result∈saved_rows_50713)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_053 hChildren result hResult

def saved_rows_50720 : List EndpointRow := [([6,14,3,13,10,14],0,1),([6,14,3,18,0,9],1,1),([6,14,3,18,0,14],1,1),([6,14,8,3,11,4],0,1),([6,14,8,3,11,9],0,1),([6,14,8,8,1,4],1,1),([6,18,13,13,0,9],1,1),([6,18,13,13,0,14],1,1),([6,18,13,17,10,14],0,1),([6,18,18,3,1,4],1,1),([6,18,18,7,11,4],0,1),([6,18,18,7,11,9],0,1)]

theorem saved_node_50720 :
    PlainNodeCoverage [5,12,16,15,9,12] [] 0 1 0 1 1 saved_rows_50720 := by
  have hChildren : ∀ e, e∈[(6,1,0),(6,1,1)] →
      PrefixTransitionCover [12,16,15,9,12] [] 0 1
        (fun result => result∈saved_rows_50720) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50716 := saved_node_50716 child hChild
      have hLift : ((saved_rows_50716).map (prependEndpoint 6)).all
          (fun result => decide (result∈saved_rows_50720))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 6 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50719 := saved_node_50719 child hChild
      have hLift : ((saved_rows_50719).map (prependEndpoint 6)).all
          (fun result => decide (result∈saved_rows_50720))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 6 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [12,16,15,9,12] [] 0 1 0 1 1
    [(6,1,0),(6,1,1)] (fun result => result∈saved_rows_50720)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_058 hChildren result hResult

def saved_rows_50725 : List EndpointRow := [([11,13,13,13,0,9],1,1),([11,13,13,13,0,14],1,1),([11,13,13,17,10,14],0,1),([11,13,18,3,1,4],1,1),([11,13,18,7,11,4],0,1),([11,13,18,7,11,9],0,1),([11,18,3,13,10,14],0,1),([11,18,3,18,0,9],1,1),([11,18,3,18,0,14],1,1),([11,18,8,3,11,4],0,1),([11,18,8,3,11,9],0,1),([11,18,8,8,1,4],1,1)]

theorem saved_node_50725 :
    PlainNodeCoverage [5,12,16,15,9,12] [] 1 0 1 0 1 saved_rows_50725 := by
  have hChildren : ∀ e, e∈[(11,1,0),(11,1,1)] →
      PrefixTransitionCover [12,16,15,9,12] [] 1 0
        (fun result => result∈saved_rows_50725) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50723 := saved_node_50723 child hChild
      have hLift : ((saved_rows_50723).map (prependEndpoint 11)).all
          (fun result => decide (result∈saved_rows_50725))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 11 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50724 := saved_node_50724 child hChild
      have hLift : ((saved_rows_50724).map (prependEndpoint 11)).all
          (fun result => decide (result∈saved_rows_50725))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 11 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [12,16,15,9,12] [] 1 0 1 0 1
    [(11,1,0),(11,1,1)] (fun result => result∈saved_rows_50725)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_061 hChildren result hResult

def saved_rows_50728 : List EndpointRow := [([16,3,14,3,1,4],1,1),([16,3,14,7,11,4],0,1),([16,3,14,7,11,9],0,1),([16,3,18,13,0,9],1,1),([16,3,18,13,0,14],1,1),([16,3,18,17,10,14],0,1),([16,8,4,3,11,4],0,1),([16,8,4,3,11,9],0,1),([16,8,4,8,1,4],1,1),([16,8,8,13,10,14],0,1),([16,8,8,18,0,9],1,1),([16,8,8,18,0,14],1,1)]

theorem saved_node_50728 :
    PlainNodeCoverage [5,12,16,15,9,12] [] 1 0 1 1 2 saved_rows_50728 := by
  have hChildren : ∀ e, e∈[(16,0,0),(16,0,1)] →
      PrefixTransitionCover [12,16,15,9,12] [] 1 0
        (fun result => result∈saved_rows_50728) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50726 := saved_node_50726 child hChild
      have hLift : ((saved_rows_50726).map (prependEndpoint 16)).all
          (fun result => decide (result∈saved_rows_50728))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 16 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50727 := saved_node_50727 child hChild
      have hLift : ((saved_rows_50727).map (prependEndpoint 16)).all
          (fun result => decide (result∈saved_rows_50728))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 16 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [12,16,15,9,12] [] 1 0 1 1 2
    [(16,0,0),(16,0,1)] (fun result => result∈saved_rows_50728)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_062 hChildren result hResult

def saved_rows_50732 : List EndpointRow := [([1,14,3,13,10,14],0,1),([1,14,3,18,0,9],1,1),([1,14,3,18,0,14],1,1),([1,14,8,3,11,4],0,1),([1,14,8,3,11,9],0,1),([1,14,8,8,1,4],1,1),([1,18,13,13,0,9],1,1),([1,18,13,13,0,14],1,1),([1,18,13,17,10,14],0,1),([1,18,18,3,1,4],1,1),([1,18,18,7,11,4],0,1),([1,18,18,7,11,9],0,1)]

theorem saved_node_50732 :
    PlainNodeCoverage [5,12,16,15,9,12] [] 1 1 0 0 0 saved_rows_50732 := by
  have hChildren : ∀ e, e∈[(1,1,0),(1,1,1)] →
      PrefixTransitionCover [12,16,15,9,12] [] 1 1
        (fun result => result∈saved_rows_50732) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50730 := saved_node_50730 child hChild
      have hLift : ((saved_rows_50730).map (prependEndpoint 1)).all
          (fun result => decide (result∈saved_rows_50732))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 1 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50731 := saved_node_50731 child hChild
      have hLift : ((saved_rows_50731).map (prependEndpoint 1)).all
          (fun result => decide (result∈saved_rows_50732))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 1 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [12,16,15,9,12] [] 1 1 0 0 0
    [(1,1,0),(1,1,1)] (fun result => result∈saved_rows_50732)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_064 hChildren result hResult

def saved_rows_50735 : List EndpointRow := [([6,4,4,3,11,4],0,1),([6,4,4,3,11,9],0,1),([6,4,4,8,1,4],1,1),([6,4,8,13,10,14],0,1),([6,4,8,18,0,9],1,1),([6,4,8,18,0,14],1,1),([6,8,14,3,1,4],1,1),([6,8,14,7,11,4],0,1),([6,8,14,7,11,9],0,1),([6,8,18,13,0,9],1,1),([6,8,18,13,0,14],1,1),([6,8,18,17,10,14],0,1)]

theorem saved_node_50735 :
    PlainNodeCoverage [5,12,16,15,9,12] [] 1 1 0 1 1 saved_rows_50735 := by
  have hChildren : ∀ e, e∈[(6,0,0),(6,0,1)] →
      PrefixTransitionCover [12,16,15,9,12] [] 1 1
        (fun result => result∈saved_rows_50735) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50733 := saved_node_50733 child hChild
      have hLift : ((saved_rows_50733).map (prependEndpoint 6)).all
          (fun result => decide (result∈saved_rows_50735))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 6 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50734 := saved_node_50734 child hChild
      have hLift : ((saved_rows_50734).map (prependEndpoint 6)).all
          (fun result => decide (result∈saved_rows_50735))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 6 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [12,16,15,9,12] [] 1 1 0 1 1
    [(6,0,0),(6,0,1)] (fun result => result∈saved_rows_50735)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_065 hChildren result hResult

def saved_rows_50739 : List EndpointRow := [([2,4,4,3,11,4],0,1),([2,4,4,3,11,9],0,1),([2,4,4,8,1,4],1,1),([2,4,8,13,10,14],0,1),([2,4,8,18,0,9],1,1),([2,4,8,18,0,14],1,1),([2,8,14,3,1,4],1,1),([2,8,14,7,11,4],0,1),([2,8,14,7,11,9],0,1),([2,8,18,13,0,9],1,1),([2,8,18,13,0,14],1,1),([2,8,18,17,10,14],0,1)]

theorem saved_node_50739 :
    PlainNodeCoverage [5,12,16,15,9,12] [] 0 0 0 0 1 saved_rows_50739 := by
  have hChildren : ∀ e, e∈[(2,0,0),(2,0,1)] →
      PrefixTransitionCover [12,16,15,9,12] [] 0 0
        (fun result => result∈saved_rows_50739) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50709 := saved_node_50709 child hChild
      have hLift : ((saved_rows_50709).map (prependEndpoint 2)).all
          (fun result => decide (result∈saved_rows_50739))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 2 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50712 := saved_node_50712 child hChild
      have hLift : ((saved_rows_50712).map (prependEndpoint 2)).all
          (fun result => decide (result∈saved_rows_50739))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 2 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [12,16,15,9,12] [] 0 0 0 0 1
    [(2,0,0),(2,0,1)] (fun result => result∈saved_rows_50739)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_068 hChildren result hResult

def saved_rows_50740 : List EndpointRow := [([6,14,3,13,10,14],0,1),([6,14,3,18,0,9],1,1),([6,14,3,18,0,14],1,1),([6,14,8,3,11,4],0,1),([6,14,8,3,11,9],0,1),([6,14,8,8,1,4],1,1),([6,18,13,13,0,9],1,1),([6,18,13,13,0,14],1,1),([6,18,13,17,10,14],0,1),([6,18,18,3,1,4],1,1),([6,18,18,7,11,4],0,1),([6,18,18,7,11,9],0,1)]

theorem saved_node_50740 :
    PlainNodeCoverage [5,12,16,15,9,12] [] 0 0 0 1 2 saved_rows_50740 := by
  have hChildren : ∀ e, e∈[(6,1,0),(6,1,1)] →
      PrefixTransitionCover [12,16,15,9,12] [] 0 0
        (fun result => result∈saved_rows_50740) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50716 := saved_node_50716 child hChild
      have hLift : ((saved_rows_50716).map (prependEndpoint 6)).all
          (fun result => decide (result∈saved_rows_50740))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 6 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50719 := saved_node_50719 child hChild
      have hLift : ((saved_rows_50719).map (prependEndpoint 6)).all
          (fun result => decide (result∈saved_rows_50740))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 6 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [12,16,15,9,12] [] 0 0 0 1 2
    [(6,1,0),(6,1,1)] (fun result => result∈saved_rows_50740)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_069 hChildren result hResult

def saved_rows_50742 : List EndpointRow := [([12,3,14,3,1,4],1,1),([12,3,14,7,11,4],0,1),([12,3,14,7,11,9],0,1),([12,3,18,13,0,9],1,1),([12,3,18,13,0,14],1,1),([12,3,18,17,10,14],0,1),([12,8,4,3,11,4],0,1),([12,8,4,3,11,9],0,1),([12,8,4,8,1,4],1,1),([12,8,8,13,10,14],0,1),([12,8,8,18,0,9],1,1),([12,8,8,18,0,14],1,1)]

theorem saved_node_50742 :
    PlainNodeCoverage [5,12,16,15,9,12] [] 0 1 1 0 0 saved_rows_50742 := by
  have hChildren : ∀ e, e∈[(12,0,0),(12,0,1)] →
      PrefixTransitionCover [12,16,15,9,12] [] 0 1
        (fun result => result∈saved_rows_50742) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50674 := saved_node_50674 child hChild
      have hLift : ((saved_rows_50674).map (prependEndpoint 12)).all
          (fun result => decide (result∈saved_rows_50742))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 12 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50689 := saved_node_50689 child hChild
      have hLift : ((saved_rows_50689).map (prependEndpoint 12)).all
          (fun result => decide (result∈saved_rows_50742))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 12 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [12,16,15,9,12] [] 0 1 1 0 0
    [(12,0,0),(12,0,1)] (fun result => result∈saved_rows_50742)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_071 hChildren result hResult

def saved_rows_50743 : List EndpointRow := [([16,13,13,13,0,9],1,1),([16,13,13,13,0,14],1,1),([16,13,13,17,10,14],0,1),([16,13,18,3,1,4],1,1),([16,13,18,7,11,4],0,1),([16,13,18,7,11,9],0,1),([16,18,3,13,10,14],0,1),([16,18,3,18,0,9],1,1),([16,18,3,18,0,14],1,1),([16,18,8,3,11,4],0,1),([16,18,8,3,11,9],0,1),([16,18,8,8,1,4],1,1)]

theorem saved_node_50743 :
    PlainNodeCoverage [5,12,16,15,9,12] [] 0 1 1 1 1 saved_rows_50743 := by
  have hChildren : ∀ e, e∈[(16,1,0),(16,1,1)] →
      PrefixTransitionCover [12,16,15,9,12] [] 0 1
        (fun result => result∈saved_rows_50743) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50697 := saved_node_50697 child hChild
      have hLift : ((saved_rows_50697).map (prependEndpoint 16)).all
          (fun result => decide (result∈saved_rows_50743))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 16 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50704 := saved_node_50704 child hChild
      have hLift : ((saved_rows_50704).map (prependEndpoint 16)).all
          (fun result => decide (result∈saved_rows_50743))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 16 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [12,16,15,9,12] [] 0 1 1 1 1
    [(16,1,0),(16,1,1)] (fun result => result∈saved_rows_50743)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_072 hChildren result hResult

def saved_rows_50746 : List EndpointRow := [([1,14,3,13,10,14],0,1),([1,14,3,18,0,9],1,1),([1,14,3,18,0,14],1,1),([1,14,8,3,11,4],0,1),([1,14,8,3,11,9],0,1),([1,14,8,8,1,4],1,1),([1,18,13,13,0,9],1,1),([1,18,13,13,0,14],1,1),([1,18,13,17,10,14],0,1),([1,18,18,3,1,4],1,1),([1,18,18,7,11,4],0,1),([1,18,18,7,11,9],0,1)]

theorem saved_node_50746 :
    PlainNodeCoverage [5,12,16,15,9,12] [] 1 0 0 0 1 saved_rows_50746 := by
  have hChildren : ∀ e, e∈[(1,1,0),(1,1,1)] →
      PrefixTransitionCover [12,16,15,9,12] [] 1 0
        (fun result => result∈saved_rows_50746) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50730 := saved_node_50730 child hChild
      have hLift : ((saved_rows_50730).map (prependEndpoint 1)).all
          (fun result => decide (result∈saved_rows_50746))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 1 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50731 := saved_node_50731 child hChild
      have hLift : ((saved_rows_50731).map (prependEndpoint 1)).all
          (fun result => decide (result∈saved_rows_50746))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 1 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [12,16,15,9,12] [] 1 0 0 0 1
    [(1,1,0),(1,1,1)] (fun result => result∈saved_rows_50746)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_075 hChildren result hResult

def saved_rows_50747 : List EndpointRow := [([6,4,4,3,11,4],0,1),([6,4,4,3,11,9],0,1),([6,4,4,8,1,4],1,1),([6,4,8,13,10,14],0,1),([6,4,8,18,0,9],1,1),([6,4,8,18,0,14],1,1),([6,8,14,3,1,4],1,1),([6,8,14,7,11,4],0,1),([6,8,14,7,11,9],0,1),([6,8,18,13,0,9],1,1),([6,8,18,13,0,14],1,1),([6,8,18,17,10,14],0,1)]

theorem saved_node_50747 :
    PlainNodeCoverage [5,12,16,15,9,12] [] 1 0 0 1 2 saved_rows_50747 := by
  have hChildren : ∀ e, e∈[(6,0,0),(6,0,1)] →
      PrefixTransitionCover [12,16,15,9,12] [] 1 0
        (fun result => result∈saved_rows_50747) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50733 := saved_node_50733 child hChild
      have hLift : ((saved_rows_50733).map (prependEndpoint 6)).all
          (fun result => decide (result∈saved_rows_50747))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 6 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50734 := saved_node_50734 child hChild
      have hLift : ((saved_rows_50734).map (prependEndpoint 6)).all
          (fun result => decide (result∈saved_rows_50747))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 6 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [12,16,15,9,12] [] 1 0 0 1 2
    [(6,0,0),(6,0,1)] (fun result => result∈saved_rows_50747)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_076 hChildren result hResult

def saved_rows_50749 : List EndpointRow := [([11,13,13,13,0,9],1,1),([11,13,13,13,0,14],1,1),([11,13,13,17,10,14],0,1),([11,13,18,3,1,4],1,1),([11,13,18,7,11,4],0,1),([11,13,18,7,11,9],0,1),([11,18,3,13,10,14],0,1),([11,18,3,18,0,9],1,1),([11,18,3,18,0,14],1,1),([11,18,8,3,11,4],0,1),([11,18,8,3,11,9],0,1),([11,18,8,8,1,4],1,1)]

theorem saved_node_50749 :
    PlainNodeCoverage [5,12,16,15,9,12] [] 1 1 1 0 0 saved_rows_50749 := by
  have hChildren : ∀ e, e∈[(11,1,0),(11,1,1)] →
      PrefixTransitionCover [12,16,15,9,12] [] 1 1
        (fun result => result∈saved_rows_50749) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50723 := saved_node_50723 child hChild
      have hLift : ((saved_rows_50723).map (prependEndpoint 11)).all
          (fun result => decide (result∈saved_rows_50749))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 11 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50724 := saved_node_50724 child hChild
      have hLift : ((saved_rows_50724).map (prependEndpoint 11)).all
          (fun result => decide (result∈saved_rows_50749))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 11 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [12,16,15,9,12] [] 1 1 1 0 0
    [(11,1,0),(11,1,1)] (fun result => result∈saved_rows_50749)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_078 hChildren result hResult

def saved_rows_50750 : List EndpointRow := [([16,3,14,3,1,4],1,1),([16,3,14,7,11,4],0,1),([16,3,14,7,11,9],0,1),([16,3,18,13,0,9],1,1),([16,3,18,13,0,14],1,1),([16,3,18,17,10,14],0,1),([16,8,4,3,11,4],0,1),([16,8,4,3,11,9],0,1),([16,8,4,8,1,4],1,1),([16,8,8,13,10,14],0,1),([16,8,8,18,0,9],1,1),([16,8,8,18,0,14],1,1)]

theorem saved_node_50750 :
    PlainNodeCoverage [5,12,16,15,9,12] [] 1 1 1 1 1 saved_rows_50750 := by
  have hChildren : ∀ e, e∈[(16,0,0),(16,0,1)] →
      PrefixTransitionCover [12,16,15,9,12] [] 1 1
        (fun result => result∈saved_rows_50750) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50726 := saved_node_50726 child hChild
      have hLift : ((saved_rows_50726).map (prependEndpoint 16)).all
          (fun result => decide (result∈saved_rows_50750))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 16 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50727 := saved_node_50727 child hChild
      have hLift : ((saved_rows_50727).map (prependEndpoint 16)).all
          (fun result => decide (result∈saved_rows_50750))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 16 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [12,16,15,9,12] [] 1 1 1 1 1
    [(16,0,0),(16,0,1)] (fun result => result∈saved_rows_50750)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_079 hChildren result hResult

def saved_rows_50706 : List EndpointRow := [([0,12,3,14,3,1,4],1,1),([0,12,3,14,7,11,4],0,1),([0,12,3,14,7,11,9],0,1),([0,12,3,18,13,0,9],1,1),([0,12,3,18,13,0,14],1,1),([0,12,3,18,17,10,14],0,1),([0,12,8,4,3,11,4],0,1),([0,12,8,4,3,11,9],0,1),([0,12,8,4,8,1,4],1,1),([0,12,8,8,13,10,14],0,1),([0,12,8,8,18,0,9],1,1),([0,12,8,8,18,0,14],1,1),([0,16,13,13,13,0,9],1,1),([0,16,13,13,13,0,14],1,1),([0,16,13,13,17,10,14],0,1),([0,16,13,18,3,1,4],1,1),([0,16,13,18,7,11,4],0,1),([0,16,13,18,7,11,9],0,1),([0,16,18,3,13,10,14],0,1),([0,16,18,3,18,0,9],1,1),([0,16,18,3,18,0,14],1,1),([0,16,18,8,3,11,4],0,1),([0,16,18,8,3,11,9],0,1),([0,16,18,8,8,1,4],1,1)]

theorem saved_node_50706 :
    PlainNodeCoverage [3,5,12,16,15,9,12] [] 0 0 0 0 2 saved_rows_50706 := by
  have hChildren : ∀ e, e∈[(0,1,0),(0,1,1)] →
      PrefixTransitionCover [5,12,16,15,9,12] [] 0 0
        (fun result => result∈saved_rows_50706) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50690 := saved_node_50690 child hChild
      have hLift : ((saved_rows_50690).map (prependEndpoint 0)).all
          (fun result => decide (result∈saved_rows_50706))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 0 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50705 := saved_node_50705 child hChild
      have hLift : ((saved_rows_50705).map (prependEndpoint 0)).all
          (fun result => decide (result∈saved_rows_50706))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 0 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [5,12,16,15,9,12] [] 0 0 0 0 2
    [(0,1,0),(0,1,1)] (fun result => result∈saved_rows_50706)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_048 hChildren result hResult

def saved_rows_50721 : List EndpointRow := [([5,2,4,4,3,11,4],0,1),([5,2,4,4,3,11,9],0,1),([5,2,4,4,8,1,4],1,1),([5,2,4,8,13,10,14],0,1),([5,2,4,8,18,0,9],1,1),([5,2,4,8,18,0,14],1,1),([5,2,8,14,3,1,4],1,1),([5,2,8,14,7,11,4],0,1),([5,2,8,14,7,11,9],0,1),([5,2,8,18,13,0,9],1,1),([5,2,8,18,13,0,14],1,1),([5,2,8,18,17,10,14],0,1),([5,6,14,3,13,10,14],0,1),([5,6,14,3,18,0,9],1,1),([5,6,14,3,18,0,14],1,1),([5,6,14,8,3,11,4],0,1),([5,6,14,8,3,11,9],0,1),([5,6,14,8,8,1,4],1,1),([5,6,18,13,13,0,9],1,1),([5,6,18,13,13,0,14],1,1),([5,6,18,13,17,10,14],0,1),([5,6,18,18,3,1,4],1,1),([5,6,18,18,7,11,4],0,1),([5,6,18,18,7,11,9],0,1)]

theorem saved_node_50721 :
    PlainNodeCoverage [3,5,12,16,15,9,12] [] 0 0 0 1 3 saved_rows_50721 := by
  have hChildren : ∀ e, e∈[(5,0,0),(5,0,1)] →
      PrefixTransitionCover [5,12,16,15,9,12] [] 0 0
        (fun result => result∈saved_rows_50721) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50713 := saved_node_50713 child hChild
      have hLift : ((saved_rows_50713).map (prependEndpoint 5)).all
          (fun result => decide (result∈saved_rows_50721))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 5 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50720 := saved_node_50720 child hChild
      have hLift : ((saved_rows_50720).map (prependEndpoint 5)).all
          (fun result => decide (result∈saved_rows_50721))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 5 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [5,12,16,15,9,12] [] 0 0 0 1 3
    [(5,0,0),(5,0,1)] (fun result => result∈saved_rows_50721)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_059 hChildren result hResult

def saved_rows_50729 : List EndpointRow := [([10,11,13,13,13,0,9],1,1),([10,11,13,13,13,0,14],1,1),([10,11,13,13,17,10,14],0,1),([10,11,13,18,3,1,4],1,1),([10,11,13,18,7,11,4],0,1),([10,11,13,18,7,11,9],0,1),([10,11,18,3,13,10,14],0,1),([10,11,18,3,18,0,9],1,1),([10,11,18,3,18,0,14],1,1),([10,11,18,8,3,11,4],0,1),([10,11,18,8,3,11,9],0,1),([10,11,18,8,8,1,4],1,1),([10,16,3,14,3,1,4],1,1),([10,16,3,14,7,11,4],0,1),([10,16,3,14,7,11,9],0,1),([10,16,3,18,13,0,9],1,1),([10,16,3,18,13,0,14],1,1),([10,16,3,18,17,10,14],0,1),([10,16,8,4,3,11,4],0,1),([10,16,8,4,3,11,9],0,1),([10,16,8,4,8,1,4],1,1),([10,16,8,8,13,10,14],0,1),([10,16,8,8,18,0,9],1,1),([10,16,8,8,18,0,14],1,1)]

theorem saved_node_50729 :
    PlainNodeCoverage [3,5,12,16,15,9,12] [] 0 1 1 0 1 saved_rows_50729 := by
  have hChildren : ∀ e, e∈[(10,1,0),(10,1,1)] →
      PrefixTransitionCover [5,12,16,15,9,12] [] 0 1
        (fun result => result∈saved_rows_50729) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50725 := saved_node_50725 child hChild
      have hLift : ((saved_rows_50725).map (prependEndpoint 10)).all
          (fun result => decide (result∈saved_rows_50729))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 10 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50728 := saved_node_50728 child hChild
      have hLift : ((saved_rows_50728).map (prependEndpoint 10)).all
          (fun result => decide (result∈saved_rows_50729))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 10 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [5,12,16,15,9,12] [] 0 1 1 0 1
    [(10,1,0),(10,1,1)] (fun result => result∈saved_rows_50729)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_063 hChildren result hResult

def saved_rows_50736 : List EndpointRow := [([15,1,14,3,13,10,14],0,1),([15,1,14,3,18,0,9],1,1),([15,1,14,3,18,0,14],1,1),([15,1,14,8,3,11,4],0,1),([15,1,14,8,3,11,9],0,1),([15,1,14,8,8,1,4],1,1),([15,1,18,13,13,0,9],1,1),([15,1,18,13,13,0,14],1,1),([15,1,18,13,17,10,14],0,1),([15,1,18,18,3,1,4],1,1),([15,1,18,18,7,11,4],0,1),([15,1,18,18,7,11,9],0,1),([15,6,4,4,3,11,4],0,1),([15,6,4,4,3,11,9],0,1),([15,6,4,4,8,1,4],1,1),([15,6,4,8,13,10,14],0,1),([15,6,4,8,18,0,9],1,1),([15,6,4,8,18,0,14],1,1),([15,6,8,14,3,1,4],1,1),([15,6,8,14,7,11,4],0,1),([15,6,8,14,7,11,9],0,1),([15,6,8,18,13,0,9],1,1),([15,6,8,18,13,0,14],1,1),([15,6,8,18,17,10,14],0,1)]

theorem saved_node_50736 :
    PlainNodeCoverage [3,5,12,16,15,9,12] [] 0 1 1 1 2 saved_rows_50736 := by
  have hChildren : ∀ e, e∈[(15,0,0),(15,0,1)] →
      PrefixTransitionCover [5,12,16,15,9,12] [] 0 1
        (fun result => result∈saved_rows_50736) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50732 := saved_node_50732 child hChild
      have hLift : ((saved_rows_50732).map (prependEndpoint 15)).all
          (fun result => decide (result∈saved_rows_50736))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 15 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50735 := saved_node_50735 child hChild
      have hLift : ((saved_rows_50735).map (prependEndpoint 15)).all
          (fun result => decide (result∈saved_rows_50736))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 15 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [5,12,16,15,9,12] [] 0 1 1 1 2
    [(15,0,0),(15,0,1)] (fun result => result∈saved_rows_50736)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_066 hChildren result hResult

def saved_rows_50741 : List EndpointRow := [([0,2,4,4,3,11,4],0,1),([0,2,4,4,3,11,9],0,1),([0,2,4,4,8,1,4],1,1),([0,2,4,8,13,10,14],0,1),([0,2,4,8,18,0,9],1,1),([0,2,4,8,18,0,14],1,1),([0,2,8,14,3,1,4],1,1),([0,2,8,14,7,11,4],0,1),([0,2,8,14,7,11,9],0,1),([0,2,8,18,13,0,9],1,1),([0,2,8,18,13,0,14],1,1),([0,2,8,18,17,10,14],0,1),([0,6,14,3,13,10,14],0,1),([0,6,14,3,18,0,9],1,1),([0,6,14,3,18,0,14],1,1),([0,6,14,8,3,11,4],0,1),([0,6,14,8,3,11,9],0,1),([0,6,14,8,8,1,4],1,1),([0,6,18,13,13,0,9],1,1),([0,6,18,13,13,0,14],1,1),([0,6,18,13,17,10,14],0,1),([0,6,18,18,3,1,4],1,1),([0,6,18,18,7,11,4],0,1),([0,6,18,18,7,11,9],0,1)]

theorem saved_node_50741 :
    PlainNodeCoverage [3,5,12,16,15,9,12] [] 1 0 0 0 2 saved_rows_50741 := by
  have hChildren : ∀ e, e∈[(0,0,0),(0,0,1)] →
      PrefixTransitionCover [5,12,16,15,9,12] [] 1 0
        (fun result => result∈saved_rows_50741) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50739 := saved_node_50739 child hChild
      have hLift : ((saved_rows_50739).map (prependEndpoint 0)).all
          (fun result => decide (result∈saved_rows_50741))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 0 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50740 := saved_node_50740 child hChild
      have hLift : ((saved_rows_50740).map (prependEndpoint 0)).all
          (fun result => decide (result∈saved_rows_50741))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 0 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [5,12,16,15,9,12] [] 1 0 0 0 2
    [(0,0,0),(0,0,1)] (fun result => result∈saved_rows_50741)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_070 hChildren result hResult

def saved_rows_50744 : List EndpointRow := [([4,12,3,14,3,1,4],1,1),([4,12,3,14,7,11,4],0,1),([4,12,3,14,7,11,9],0,1),([4,12,3,18,13,0,9],1,1),([4,12,3,18,13,0,14],1,1),([4,12,3,18,17,10,14],0,1),([4,12,8,4,3,11,4],0,1),([4,12,8,4,3,11,9],0,1),([4,12,8,4,8,1,4],1,1),([4,12,8,8,13,10,14],0,1),([4,12,8,8,18,0,9],1,1),([4,12,8,8,18,0,14],1,1),([4,16,13,13,13,0,9],1,1),([4,16,13,13,13,0,14],1,1),([4,16,13,13,17,10,14],0,1),([4,16,13,18,3,1,4],1,1),([4,16,13,18,7,11,4],0,1),([4,16,13,18,7,11,9],0,1),([4,16,18,3,13,10,14],0,1),([4,16,18,3,18,0,9],1,1),([4,16,18,3,18,0,14],1,1),([4,16,18,8,3,11,4],0,1),([4,16,18,8,3,11,9],0,1),([4,16,18,8,8,1,4],1,1)]

theorem saved_node_50744 :
    PlainNodeCoverage [3,5,12,16,15,9,12] [] 1 0 0 1 3 saved_rows_50744 := by
  have hChildren : ∀ e, e∈[(4,1,0),(4,1,1)] →
      PrefixTransitionCover [5,12,16,15,9,12] [] 1 0
        (fun result => result∈saved_rows_50744) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50742 := saved_node_50742 child hChild
      have hLift : ((saved_rows_50742).map (prependEndpoint 4)).all
          (fun result => decide (result∈saved_rows_50744))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 4 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50743 := saved_node_50743 child hChild
      have hLift : ((saved_rows_50743).map (prependEndpoint 4)).all
          (fun result => decide (result∈saved_rows_50744))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 4 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [5,12,16,15,9,12] [] 1 0 0 1 3
    [(4,1,0),(4,1,1)] (fun result => result∈saved_rows_50744)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_073 hChildren result hResult

def saved_rows_50748 : List EndpointRow := [([10,1,14,3,13,10,14],0,1),([10,1,14,3,18,0,9],1,1),([10,1,14,3,18,0,14],1,1),([10,1,14,8,3,11,4],0,1),([10,1,14,8,3,11,9],0,1),([10,1,14,8,8,1,4],1,1),([10,1,18,13,13,0,9],1,1),([10,1,18,13,13,0,14],1,1),([10,1,18,13,17,10,14],0,1),([10,1,18,18,3,1,4],1,1),([10,1,18,18,7,11,4],0,1),([10,1,18,18,7,11,9],0,1),([10,6,4,4,3,11,4],0,1),([10,6,4,4,3,11,9],0,1),([10,6,4,4,8,1,4],1,1),([10,6,4,8,13,10,14],0,1),([10,6,4,8,18,0,9],1,1),([10,6,4,8,18,0,14],1,1),([10,6,8,14,3,1,4],1,1),([10,6,8,14,7,11,4],0,1),([10,6,8,14,7,11,9],0,1),([10,6,8,18,13,0,9],1,1),([10,6,8,18,13,0,14],1,1),([10,6,8,18,17,10,14],0,1)]

theorem saved_node_50748 :
    PlainNodeCoverage [3,5,12,16,15,9,12] [] 1 1 1 0 1 saved_rows_50748 := by
  have hChildren : ∀ e, e∈[(10,0,0),(10,0,1)] →
      PrefixTransitionCover [5,12,16,15,9,12] [] 1 1
        (fun result => result∈saved_rows_50748) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50746 := saved_node_50746 child hChild
      have hLift : ((saved_rows_50746).map (prependEndpoint 10)).all
          (fun result => decide (result∈saved_rows_50748))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 10 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50747 := saved_node_50747 child hChild
      have hLift : ((saved_rows_50747).map (prependEndpoint 10)).all
          (fun result => decide (result∈saved_rows_50748))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 10 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [5,12,16,15,9,12] [] 1 1 1 0 1
    [(10,0,0),(10,0,1)] (fun result => result∈saved_rows_50748)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_077 hChildren result hResult

def saved_rows_50751 : List EndpointRow := [([14,11,13,13,13,0,9],1,1),([14,11,13,13,13,0,14],1,1),([14,11,13,13,17,10,14],0,1),([14,11,13,18,3,1,4],1,1),([14,11,13,18,7,11,4],0,1),([14,11,13,18,7,11,9],0,1),([14,11,18,3,13,10,14],0,1),([14,11,18,3,18,0,9],1,1),([14,11,18,3,18,0,14],1,1),([14,11,18,8,3,11,4],0,1),([14,11,18,8,3,11,9],0,1),([14,11,18,8,8,1,4],1,1),([14,16,3,14,3,1,4],1,1),([14,16,3,14,7,11,4],0,1),([14,16,3,14,7,11,9],0,1),([14,16,3,18,13,0,9],1,1),([14,16,3,18,13,0,14],1,1),([14,16,3,18,17,10,14],0,1),([14,16,8,4,3,11,4],0,1),([14,16,8,4,3,11,9],0,1),([14,16,8,4,8,1,4],1,1),([14,16,8,8,13,10,14],0,1),([14,16,8,8,18,0,9],1,1),([14,16,8,8,18,0,14],1,1)]

theorem saved_node_50751 :
    PlainNodeCoverage [3,5,12,16,15,9,12] [] 1 1 1 1 2 saved_rows_50751 := by
  have hChildren : ∀ e, e∈[(14,1,0),(14,1,1)] →
      PrefixTransitionCover [5,12,16,15,9,12] [] 1 1
        (fun result => result∈saved_rows_50751) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50749 := saved_node_50749 child hChild
      have hLift : ((saved_rows_50749).map (prependEndpoint 14)).all
          (fun result => decide (result∈saved_rows_50751))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 14 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50750 := saved_node_50750 child hChild
      have hLift : ((saved_rows_50750).map (prependEndpoint 14)).all
          (fun result => decide (result∈saved_rows_50751))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 14 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [5,12,16,15,9,12] [] 1 1 1 1 2
    [(14,1,0),(14,1,1)] (fun result => result∈saved_rows_50751)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_080 hChildren result hResult

def saved_rows_50757 : List EndpointRow := [([10,11,13,13,13,0,9],1,1),([10,11,13,13,13,0,14],1,1),([10,11,13,13,17,10,14],0,1),([10,11,13,18,3,1,4],1,1),([10,11,13,18,7,11,4],0,1),([10,11,13,18,7,11,9],0,1),([10,11,18,3,13,10,14],0,1),([10,11,18,3,18,0,9],1,1),([10,11,18,3,18,0,14],1,1),([10,11,18,8,3,11,4],0,1),([10,11,18,8,3,11,9],0,1),([10,11,18,8,8,1,4],1,1),([10,16,3,14,3,1,4],1,1),([10,16,3,14,7,11,4],0,1),([10,16,3,14,7,11,9],0,1),([10,16,3,18,13,0,9],1,1),([10,16,3,18,13,0,14],1,1),([10,16,3,18,17,10,14],0,1),([10,16,8,4,3,11,4],0,1),([10,16,8,4,3,11,9],0,1),([10,16,8,4,8,1,4],1,1),([10,16,8,8,13,10,14],0,1),([10,16,8,8,18,0,9],1,1),([10,16,8,8,18,0,14],1,1)]

theorem saved_node_50757 :
    PlainNodeCoverage [3,5,12,16,15,9,12] [] 0 0 1 0 2 saved_rows_50757 := by
  have hChildren : ∀ e, e∈[(10,1,0),(10,1,1)] →
      PrefixTransitionCover [5,12,16,15,9,12] [] 0 0
        (fun result => result∈saved_rows_50757) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50725 := saved_node_50725 child hChild
      have hLift : ((saved_rows_50725).map (prependEndpoint 10)).all
          (fun result => decide (result∈saved_rows_50757))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 10 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50728 := saved_node_50728 child hChild
      have hLift : ((saved_rows_50728).map (prependEndpoint 10)).all
          (fun result => decide (result∈saved_rows_50757))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 10 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [5,12,16,15,9,12] [] 0 0 1 0 2
    [(10,1,0),(10,1,1)] (fun result => result∈saved_rows_50757)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_082 hChildren result hResult

def saved_rows_50758 : List EndpointRow := [([15,1,14,3,13,10,14],0,1),([15,1,14,3,18,0,9],1,1),([15,1,14,3,18,0,14],1,1),([15,1,14,8,3,11,4],0,1),([15,1,14,8,3,11,9],0,1),([15,1,14,8,8,1,4],1,1),([15,1,18,13,13,0,9],1,1),([15,1,18,13,13,0,14],1,1),([15,1,18,13,17,10,14],0,1),([15,1,18,18,3,1,4],1,1),([15,1,18,18,7,11,4],0,1),([15,1,18,18,7,11,9],0,1),([15,6,4,4,3,11,4],0,1),([15,6,4,4,3,11,9],0,1),([15,6,4,4,8,1,4],1,1),([15,6,4,8,13,10,14],0,1),([15,6,4,8,18,0,9],1,1),([15,6,4,8,18,0,14],1,1),([15,6,8,14,3,1,4],1,1),([15,6,8,14,7,11,4],0,1),([15,6,8,14,7,11,9],0,1),([15,6,8,18,13,0,9],1,1),([15,6,8,18,13,0,14],1,1),([15,6,8,18,17,10,14],0,1)]

theorem saved_node_50758 :
    PlainNodeCoverage [3,5,12,16,15,9,12] [] 0 0 1 1 3 saved_rows_50758 := by
  have hChildren : ∀ e, e∈[(15,0,0),(15,0,1)] →
      PrefixTransitionCover [5,12,16,15,9,12] [] 0 0
        (fun result => result∈saved_rows_50758) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50732 := saved_node_50732 child hChild
      have hLift : ((saved_rows_50732).map (prependEndpoint 15)).all
          (fun result => decide (result∈saved_rows_50758))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 15 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50735 := saved_node_50735 child hChild
      have hLift : ((saved_rows_50735).map (prependEndpoint 15)).all
          (fun result => decide (result∈saved_rows_50758))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 15 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [5,12,16,15,9,12] [] 0 0 1 1 3
    [(15,0,0),(15,0,1)] (fun result => result∈saved_rows_50758)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_083 hChildren result hResult

def saved_rows_50760 : List EndpointRow := [([0,12,3,14,3,1,4],1,1),([0,12,3,14,7,11,4],0,1),([0,12,3,14,7,11,9],0,1),([0,12,3,18,13,0,9],1,1),([0,12,3,18,13,0,14],1,1),([0,12,3,18,17,10,14],0,1),([0,12,8,4,3,11,4],0,1),([0,12,8,4,3,11,9],0,1),([0,12,8,4,8,1,4],1,1),([0,12,8,8,13,10,14],0,1),([0,12,8,8,18,0,9],1,1),([0,12,8,8,18,0,14],1,1),([0,16,13,13,13,0,9],1,1),([0,16,13,13,13,0,14],1,1),([0,16,13,13,17,10,14],0,1),([0,16,13,18,3,1,4],1,1),([0,16,13,18,7,11,4],0,1),([0,16,13,18,7,11,9],0,1),([0,16,18,3,13,10,14],0,1),([0,16,18,3,18,0,9],1,1),([0,16,18,3,18,0,14],1,1),([0,16,18,8,3,11,4],0,1),([0,16,18,8,3,11,9],0,1),([0,16,18,8,8,1,4],1,1)]

theorem saved_node_50760 :
    PlainNodeCoverage [3,5,12,16,15,9,12] [] 0 1 0 0 1 saved_rows_50760 := by
  have hChildren : ∀ e, e∈[(0,1,0),(0,1,1)] →
      PrefixTransitionCover [5,12,16,15,9,12] [] 0 1
        (fun result => result∈saved_rows_50760) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50690 := saved_node_50690 child hChild
      have hLift : ((saved_rows_50690).map (prependEndpoint 0)).all
          (fun result => decide (result∈saved_rows_50760))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 0 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50705 := saved_node_50705 child hChild
      have hLift : ((saved_rows_50705).map (prependEndpoint 0)).all
          (fun result => decide (result∈saved_rows_50760))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 0 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [5,12,16,15,9,12] [] 0 1 0 0 1
    [(0,1,0),(0,1,1)] (fun result => result∈saved_rows_50760)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_085 hChildren result hResult

def saved_rows_50761 : List EndpointRow := [([5,2,4,4,3,11,4],0,1),([5,2,4,4,3,11,9],0,1),([5,2,4,4,8,1,4],1,1),([5,2,4,8,13,10,14],0,1),([5,2,4,8,18,0,9],1,1),([5,2,4,8,18,0,14],1,1),([5,2,8,14,3,1,4],1,1),([5,2,8,14,7,11,4],0,1),([5,2,8,14,7,11,9],0,1),([5,2,8,18,13,0,9],1,1),([5,2,8,18,13,0,14],1,1),([5,2,8,18,17,10,14],0,1),([5,6,14,3,13,10,14],0,1),([5,6,14,3,18,0,9],1,1),([5,6,14,3,18,0,14],1,1),([5,6,14,8,3,11,4],0,1),([5,6,14,8,3,11,9],0,1),([5,6,14,8,8,1,4],1,1),([5,6,18,13,13,0,9],1,1),([5,6,18,13,13,0,14],1,1),([5,6,18,13,17,10,14],0,1),([5,6,18,18,3,1,4],1,1),([5,6,18,18,7,11,4],0,1),([5,6,18,18,7,11,9],0,1)]

theorem saved_node_50761 :
    PlainNodeCoverage [3,5,12,16,15,9,12] [] 0 1 0 1 2 saved_rows_50761 := by
  have hChildren : ∀ e, e∈[(5,0,0),(5,0,1)] →
      PrefixTransitionCover [5,12,16,15,9,12] [] 0 1
        (fun result => result∈saved_rows_50761) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50713 := saved_node_50713 child hChild
      have hLift : ((saved_rows_50713).map (prependEndpoint 5)).all
          (fun result => decide (result∈saved_rows_50761))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 5 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50720 := saved_node_50720 child hChild
      have hLift : ((saved_rows_50720).map (prependEndpoint 5)).all
          (fun result => decide (result∈saved_rows_50761))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 5 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [5,12,16,15,9,12] [] 0 1 0 1 2
    [(5,0,0),(5,0,1)] (fun result => result∈saved_rows_50761)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_086 hChildren result hResult

def saved_rows_50764 : List EndpointRow := [([10,1,14,3,13,10,14],0,1),([10,1,14,3,18,0,9],1,1),([10,1,14,3,18,0,14],1,1),([10,1,14,8,3,11,4],0,1),([10,1,14,8,3,11,9],0,1),([10,1,14,8,8,1,4],1,1),([10,1,18,13,13,0,9],1,1),([10,1,18,13,13,0,14],1,1),([10,1,18,13,17,10,14],0,1),([10,1,18,18,3,1,4],1,1),([10,1,18,18,7,11,4],0,1),([10,1,18,18,7,11,9],0,1),([10,6,4,4,3,11,4],0,1),([10,6,4,4,3,11,9],0,1),([10,6,4,4,8,1,4],1,1),([10,6,4,8,13,10,14],0,1),([10,6,4,8,18,0,9],1,1),([10,6,4,8,18,0,14],1,1),([10,6,8,14,3,1,4],1,1),([10,6,8,14,7,11,4],0,1),([10,6,8,14,7,11,9],0,1),([10,6,8,18,13,0,9],1,1),([10,6,8,18,13,0,14],1,1),([10,6,8,18,17,10,14],0,1)]

theorem saved_node_50764 :
    PlainNodeCoverage [3,5,12,16,15,9,12] [] 1 0 1 0 2 saved_rows_50764 := by
  have hChildren : ∀ e, e∈[(10,0,0),(10,0,1)] →
      PrefixTransitionCover [5,12,16,15,9,12] [] 1 0
        (fun result => result∈saved_rows_50764) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50746 := saved_node_50746 child hChild
      have hLift : ((saved_rows_50746).map (prependEndpoint 10)).all
          (fun result => decide (result∈saved_rows_50764))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 10 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50747 := saved_node_50747 child hChild
      have hLift : ((saved_rows_50747).map (prependEndpoint 10)).all
          (fun result => decide (result∈saved_rows_50764))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 10 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [5,12,16,15,9,12] [] 1 0 1 0 2
    [(10,0,0),(10,0,1)] (fun result => result∈saved_rows_50764)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_088 hChildren result hResult

def saved_rows_50765 : List EndpointRow := [([14,11,13,13,13,0,9],1,1),([14,11,13,13,13,0,14],1,1),([14,11,13,13,17,10,14],0,1),([14,11,13,18,3,1,4],1,1),([14,11,13,18,7,11,4],0,1),([14,11,13,18,7,11,9],0,1),([14,11,18,3,13,10,14],0,1),([14,11,18,3,18,0,9],1,1),([14,11,18,3,18,0,14],1,1),([14,11,18,8,3,11,4],0,1),([14,11,18,8,3,11,9],0,1),([14,11,18,8,8,1,4],1,1),([14,16,3,14,3,1,4],1,1),([14,16,3,14,7,11,4],0,1),([14,16,3,14,7,11,9],0,1),([14,16,3,18,13,0,9],1,1),([14,16,3,18,13,0,14],1,1),([14,16,3,18,17,10,14],0,1),([14,16,8,4,3,11,4],0,1),([14,16,8,4,3,11,9],0,1),([14,16,8,4,8,1,4],1,1),([14,16,8,8,13,10,14],0,1),([14,16,8,8,18,0,9],1,1),([14,16,8,8,18,0,14],1,1)]

theorem saved_node_50765 :
    PlainNodeCoverage [3,5,12,16,15,9,12] [] 1 0 1 1 3 saved_rows_50765 := by
  have hChildren : ∀ e, e∈[(14,1,0),(14,1,1)] →
      PrefixTransitionCover [5,12,16,15,9,12] [] 1 0
        (fun result => result∈saved_rows_50765) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50749 := saved_node_50749 child hChild
      have hLift : ((saved_rows_50749).map (prependEndpoint 14)).all
          (fun result => decide (result∈saved_rows_50765))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 14 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50750 := saved_node_50750 child hChild
      have hLift : ((saved_rows_50750).map (prependEndpoint 14)).all
          (fun result => decide (result∈saved_rows_50765))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 14 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [5,12,16,15,9,12] [] 1 0 1 1 3
    [(14,1,0),(14,1,1)] (fun result => result∈saved_rows_50765)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_089 hChildren result hResult

def saved_rows_50767 : List EndpointRow := [([0,2,4,4,3,11,4],0,1),([0,2,4,4,3,11,9],0,1),([0,2,4,4,8,1,4],1,1),([0,2,4,8,13,10,14],0,1),([0,2,4,8,18,0,9],1,1),([0,2,4,8,18,0,14],1,1),([0,2,8,14,3,1,4],1,1),([0,2,8,14,7,11,4],0,1),([0,2,8,14,7,11,9],0,1),([0,2,8,18,13,0,9],1,1),([0,2,8,18,13,0,14],1,1),([0,2,8,18,17,10,14],0,1),([0,6,14,3,13,10,14],0,1),([0,6,14,3,18,0,9],1,1),([0,6,14,3,18,0,14],1,1),([0,6,14,8,3,11,4],0,1),([0,6,14,8,3,11,9],0,1),([0,6,14,8,8,1,4],1,1),([0,6,18,13,13,0,9],1,1),([0,6,18,13,13,0,14],1,1),([0,6,18,13,17,10,14],0,1),([0,6,18,18,3,1,4],1,1),([0,6,18,18,7,11,4],0,1),([0,6,18,18,7,11,9],0,1)]

theorem saved_node_50767 :
    PlainNodeCoverage [3,5,12,16,15,9,12] [] 1 1 0 0 1 saved_rows_50767 := by
  have hChildren : ∀ e, e∈[(0,0,0),(0,0,1)] →
      PrefixTransitionCover [5,12,16,15,9,12] [] 1 1
        (fun result => result∈saved_rows_50767) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50739 := saved_node_50739 child hChild
      have hLift : ((saved_rows_50739).map (prependEndpoint 0)).all
          (fun result => decide (result∈saved_rows_50767))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 0 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50740 := saved_node_50740 child hChild
      have hLift : ((saved_rows_50740).map (prependEndpoint 0)).all
          (fun result => decide (result∈saved_rows_50767))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 0 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [5,12,16,15,9,12] [] 1 1 0 0 1
    [(0,0,0),(0,0,1)] (fun result => result∈saved_rows_50767)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_091 hChildren result hResult

def saved_rows_50768 : List EndpointRow := [([4,12,3,14,3,1,4],1,1),([4,12,3,14,7,11,4],0,1),([4,12,3,14,7,11,9],0,1),([4,12,3,18,13,0,9],1,1),([4,12,3,18,13,0,14],1,1),([4,12,3,18,17,10,14],0,1),([4,12,8,4,3,11,4],0,1),([4,12,8,4,3,11,9],0,1),([4,12,8,4,8,1,4],1,1),([4,12,8,8,13,10,14],0,1),([4,12,8,8,18,0,9],1,1),([4,12,8,8,18,0,14],1,1),([4,16,13,13,13,0,9],1,1),([4,16,13,13,13,0,14],1,1),([4,16,13,13,17,10,14],0,1),([4,16,13,18,3,1,4],1,1),([4,16,13,18,7,11,4],0,1),([4,16,13,18,7,11,9],0,1),([4,16,18,3,13,10,14],0,1),([4,16,18,3,18,0,9],1,1),([4,16,18,3,18,0,14],1,1),([4,16,18,8,3,11,4],0,1),([4,16,18,8,3,11,9],0,1),([4,16,18,8,8,1,4],1,1)]

theorem saved_node_50768 :
    PlainNodeCoverage [3,5,12,16,15,9,12] [] 1 1 0 1 2 saved_rows_50768 := by
  have hChildren : ∀ e, e∈[(4,1,0),(4,1,1)] →
      PrefixTransitionCover [5,12,16,15,9,12] [] 1 1
        (fun result => result∈saved_rows_50768) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50742 := saved_node_50742 child hChild
      have hLift : ((saved_rows_50742).map (prependEndpoint 4)).all
          (fun result => decide (result∈saved_rows_50768))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 4 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50743 := saved_node_50743 child hChild
      have hLift : ((saved_rows_50743).map (prependEndpoint 4)).all
          (fun result => decide (result∈saved_rows_50768))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 4 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [5,12,16,15,9,12] [] 1 1 0 1 2
    [(4,1,0),(4,1,1)] (fun result => result∈saved_rows_50768)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_092 hChildren result hResult

def saved_rows_50722 : List EndpointRow := [([1,0,12,3,14,3,1,4],1,1),([1,0,12,3,14,7,11,4],0,1),([1,0,12,3,14,7,11,9],0,1),([1,0,12,3,18,13,0,9],1,1),([1,0,12,3,18,13,0,14],1,1),([1,0,12,3,18,17,10,14],0,1),([1,0,12,8,4,3,11,4],0,1),([1,0,12,8,4,3,11,9],0,1),([1,0,12,8,4,8,1,4],1,1),([1,0,12,8,8,13,10,14],0,1),([1,0,12,8,8,18,0,9],1,1),([1,0,12,8,8,18,0,14],1,1),([1,0,16,13,13,13,0,9],1,1),([1,0,16,13,13,13,0,14],1,1),([1,0,16,13,13,17,10,14],0,1),([1,0,16,13,18,3,1,4],1,1),([1,0,16,13,18,7,11,4],0,1),([1,0,16,13,18,7,11,9],0,1),([1,0,16,18,3,13,10,14],0,1),([1,0,16,18,3,18,0,9],1,1),([1,0,16,18,3,18,0,14],1,1),([1,0,16,18,8,3,11,4],0,1),([1,0,16,18,8,3,11,9],0,1),([1,0,16,18,8,8,1,4],1,1),([1,5,2,4,4,3,11,4],0,1),([1,5,2,4,4,3,11,9],0,1),([1,5,2,4,4,8,1,4],1,1),([1,5,2,4,8,13,10,14],0,1),([1,5,2,4,8,18,0,9],1,1),([1,5,2,4,8,18,0,14],1,1),([1,5,2,8,14,3,1,4],1,1),([1,5,2,8,14,7,11,4],0,1),([1,5,2,8,14,7,11,9],0,1),([1,5,2,8,18,13,0,9],1,1),([1,5,2,8,18,13,0,14],1,1),([1,5,2,8,18,17,10,14],0,1),([1,5,6,14,3,13,10,14],0,1),([1,5,6,14,3,18,0,9],1,1),([1,5,6,14,3,18,0,14],1,1),([1,5,6,14,8,3,11,4],0,1),([1,5,6,14,8,3,11,9],0,1),([1,5,6,14,8,8,1,4],1,1),([1,5,6,18,13,13,0,9],1,1),([1,5,6,18,13,13,0,14],1,1),([1,5,6,18,13,17,10,14],0,1),([1,5,6,18,18,3,1,4],1,1),([1,5,6,18,18,7,11,4],0,1),([1,5,6,18,18,7,11,9],0,1)]

theorem saved_node_50722 :
    PlainNodeCoverage [10,3,5,12,16,15,9,12] [] 0 0 0 0 8 saved_rows_50722 := by
  have hChildren : ∀ e, e∈[(1,0,0),(1,0,1)] →
      PrefixTransitionCover [3,5,12,16,15,9,12] [] 0 0
        (fun result => result∈saved_rows_50722) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50706 := saved_node_50706 child hChild
      have hLift : ((saved_rows_50706).map (prependEndpoint 1)).all
          (fun result => decide (result∈saved_rows_50722))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 1 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50721 := saved_node_50721 child hChild
      have hLift : ((saved_rows_50721).map (prependEndpoint 1)).all
          (fun result => decide (result∈saved_rows_50722))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 1 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [3,5,12,16,15,9,12] [] 0 0 0 0 8
    [(1,0,0),(1,0,1)] (fun result => result∈saved_rows_50722)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_060 hChildren result hResult

def saved_rows_50737 : List EndpointRow := [([5,10,11,13,13,13,0,9],1,1),([5,10,11,13,13,13,0,14],1,1),([5,10,11,13,13,17,10,14],0,1),([5,10,11,13,18,3,1,4],1,1),([5,10,11,13,18,7,11,4],0,1),([5,10,11,13,18,7,11,9],0,1),([5,10,11,18,3,13,10,14],0,1),([5,10,11,18,3,18,0,9],1,1),([5,10,11,18,3,18,0,14],1,1),([5,10,11,18,8,3,11,4],0,1),([5,10,11,18,8,3,11,9],0,1),([5,10,11,18,8,8,1,4],1,1),([5,10,16,3,14,3,1,4],1,1),([5,10,16,3,14,7,11,4],0,1),([5,10,16,3,14,7,11,9],0,1),([5,10,16,3,18,13,0,9],1,1),([5,10,16,3,18,13,0,14],1,1),([5,10,16,3,18,17,10,14],0,1),([5,10,16,8,4,3,11,4],0,1),([5,10,16,8,4,3,11,9],0,1),([5,10,16,8,4,8,1,4],1,1),([5,10,16,8,8,13,10,14],0,1),([5,10,16,8,8,18,0,9],1,1),([5,10,16,8,8,18,0,14],1,1),([5,15,1,14,3,13,10,14],0,1),([5,15,1,14,3,18,0,9],1,1),([5,15,1,14,3,18,0,14],1,1),([5,15,1,14,8,3,11,4],0,1),([5,15,1,14,8,3,11,9],0,1),([5,15,1,14,8,8,1,4],1,1),([5,15,1,18,13,13,0,9],1,1),([5,15,1,18,13,13,0,14],1,1),([5,15,1,18,13,17,10,14],0,1),([5,15,1,18,18,3,1,4],1,1),([5,15,1,18,18,7,11,4],0,1),([5,15,1,18,18,7,11,9],0,1),([5,15,6,4,4,3,11,4],0,1),([5,15,6,4,4,3,11,9],0,1),([5,15,6,4,4,8,1,4],1,1),([5,15,6,4,8,13,10,14],0,1),([5,15,6,4,8,18,0,9],1,1),([5,15,6,4,8,18,0,14],1,1),([5,15,6,8,14,3,1,4],1,1),([5,15,6,8,14,7,11,4],0,1),([5,15,6,8,14,7,11,9],0,1),([5,15,6,8,18,13,0,9],1,1),([5,15,6,8,18,13,0,14],1,1),([5,15,6,8,18,17,10,14],0,1)]

theorem saved_node_50737 :
    PlainNodeCoverage [10,3,5,12,16,15,9,12] [] 0 0 0 1 9 saved_rows_50737 := by
  have hChildren : ∀ e, e∈[(5,1,0),(5,1,1)] →
      PrefixTransitionCover [3,5,12,16,15,9,12] [] 0 0
        (fun result => result∈saved_rows_50737) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50729 := saved_node_50729 child hChild
      have hLift : ((saved_rows_50729).map (prependEndpoint 5)).all
          (fun result => decide (result∈saved_rows_50737))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 5 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50736 := saved_node_50736 child hChild
      have hLift : ((saved_rows_50736).map (prependEndpoint 5)).all
          (fun result => decide (result∈saved_rows_50737))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 5 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [3,5,12,16,15,9,12] [] 0 0 0 1 9
    [(5,1,0),(5,1,1)] (fun result => result∈saved_rows_50737)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_067 hChildren result hResult

def saved_rows_50745 : List EndpointRow := [([11,0,2,4,4,3,11,4],0,1),([11,0,2,4,4,3,11,9],0,1),([11,0,2,4,4,8,1,4],1,1),([11,0,2,4,8,13,10,14],0,1),([11,0,2,4,8,18,0,9],1,1),([11,0,2,4,8,18,0,14],1,1),([11,0,2,8,14,3,1,4],1,1),([11,0,2,8,14,7,11,4],0,1),([11,0,2,8,14,7,11,9],0,1),([11,0,2,8,18,13,0,9],1,1),([11,0,2,8,18,13,0,14],1,1),([11,0,2,8,18,17,10,14],0,1),([11,0,6,14,3,13,10,14],0,1),([11,0,6,14,3,18,0,9],1,1),([11,0,6,14,3,18,0,14],1,1),([11,0,6,14,8,3,11,4],0,1),([11,0,6,14,8,3,11,9],0,1),([11,0,6,14,8,8,1,4],1,1),([11,0,6,18,13,13,0,9],1,1),([11,0,6,18,13,13,0,14],1,1),([11,0,6,18,13,17,10,14],0,1),([11,0,6,18,18,3,1,4],1,1),([11,0,6,18,18,7,11,4],0,1),([11,0,6,18,18,7,11,9],0,1),([11,4,12,3,14,3,1,4],1,1),([11,4,12,3,14,7,11,4],0,1),([11,4,12,3,14,7,11,9],0,1),([11,4,12,3,18,13,0,9],1,1),([11,4,12,3,18,13,0,14],1,1),([11,4,12,3,18,17,10,14],0,1),([11,4,12,8,4,3,11,4],0,1),([11,4,12,8,4,3,11,9],0,1),([11,4,12,8,4,8,1,4],1,1),([11,4,12,8,8,13,10,14],0,1),([11,4,12,8,8,18,0,9],1,1),([11,4,12,8,8,18,0,14],1,1),([11,4,16,13,13,13,0,9],1,1),([11,4,16,13,13,13,0,14],1,1),([11,4,16,13,13,17,10,14],0,1),([11,4,16,13,18,3,1,4],1,1),([11,4,16,13,18,7,11,4],0,1),([11,4,16,13,18,7,11,9],0,1),([11,4,16,18,3,13,10,14],0,1),([11,4,16,18,3,18,0,9],1,1),([11,4,16,18,3,18,0,14],1,1),([11,4,16,18,8,3,11,4],0,1),([11,4,16,18,8,3,11,9],0,1),([11,4,16,18,8,8,1,4],1,1)]

theorem saved_node_50745 :
    PlainNodeCoverage [10,3,5,12,16,15,9,12] [] 0 1 1 0 7 saved_rows_50745 := by
  have hChildren : ∀ e, e∈[(11,0,0),(11,0,1)] →
      PrefixTransitionCover [3,5,12,16,15,9,12] [] 0 1
        (fun result => result∈saved_rows_50745) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50741 := saved_node_50741 child hChild
      have hLift : ((saved_rows_50741).map (prependEndpoint 11)).all
          (fun result => decide (result∈saved_rows_50745))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 11 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50744 := saved_node_50744 child hChild
      have hLift : ((saved_rows_50744).map (prependEndpoint 11)).all
          (fun result => decide (result∈saved_rows_50745))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 11 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [3,5,12,16,15,9,12] [] 0 1 1 0 7
    [(11,0,0),(11,0,1)] (fun result => result∈saved_rows_50745)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_074 hChildren result hResult

def saved_rows_50752 : List EndpointRow := [([15,10,1,14,3,13,10,14],0,1),([15,10,1,14,3,18,0,9],1,1),([15,10,1,14,3,18,0,14],1,1),([15,10,1,14,8,3,11,4],0,1),([15,10,1,14,8,3,11,9],0,1),([15,10,1,14,8,8,1,4],1,1),([15,10,1,18,13,13,0,9],1,1),([15,10,1,18,13,13,0,14],1,1),([15,10,1,18,13,17,10,14],0,1),([15,10,1,18,18,3,1,4],1,1),([15,10,1,18,18,7,11,4],0,1),([15,10,1,18,18,7,11,9],0,1),([15,10,6,4,4,3,11,4],0,1),([15,10,6,4,4,3,11,9],0,1),([15,10,6,4,4,8,1,4],1,1),([15,10,6,4,8,13,10,14],0,1),([15,10,6,4,8,18,0,9],1,1),([15,10,6,4,8,18,0,14],1,1),([15,10,6,8,14,3,1,4],1,1),([15,10,6,8,14,7,11,4],0,1),([15,10,6,8,14,7,11,9],0,1),([15,10,6,8,18,13,0,9],1,1),([15,10,6,8,18,13,0,14],1,1),([15,10,6,8,18,17,10,14],0,1),([15,14,11,13,13,13,0,9],1,1),([15,14,11,13,13,13,0,14],1,1),([15,14,11,13,13,17,10,14],0,1),([15,14,11,13,18,3,1,4],1,1),([15,14,11,13,18,7,11,4],0,1),([15,14,11,13,18,7,11,9],0,1),([15,14,11,18,3,13,10,14],0,1),([15,14,11,18,3,18,0,9],1,1),([15,14,11,18,3,18,0,14],1,1),([15,14,11,18,8,3,11,4],0,1),([15,14,11,18,8,3,11,9],0,1),([15,14,11,18,8,8,1,4],1,1),([15,14,16,3,14,3,1,4],1,1),([15,14,16,3,14,7,11,4],0,1),([15,14,16,3,14,7,11,9],0,1),([15,14,16,3,18,13,0,9],1,1),([15,14,16,3,18,13,0,14],1,1),([15,14,16,3,18,17,10,14],0,1),([15,14,16,8,4,3,11,4],0,1),([15,14,16,8,4,3,11,9],0,1),([15,14,16,8,4,8,1,4],1,1),([15,14,16,8,8,13,10,14],0,1),([15,14,16,8,8,18,0,9],1,1),([15,14,16,8,8,18,0,14],1,1)]

theorem saved_node_50752 :
    PlainNodeCoverage [10,3,5,12,16,15,9,12] [] 0 1 1 1 8 saved_rows_50752 := by
  have hChildren : ∀ e, e∈[(15,1,0),(15,1,1)] →
      PrefixTransitionCover [3,5,12,16,15,9,12] [] 0 1
        (fun result => result∈saved_rows_50752) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50748 := saved_node_50748 child hChild
      have hLift : ((saved_rows_50748).map (prependEndpoint 15)).all
          (fun result => decide (result∈saved_rows_50752))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 15 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50751 := saved_node_50751 child hChild
      have hLift : ((saved_rows_50751).map (prependEndpoint 15)).all
          (fun result => decide (result∈saved_rows_50752))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 15 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [3,5,12,16,15,9,12] [] 0 1 1 1 8
    [(15,1,0),(15,1,1)] (fun result => result∈saved_rows_50752)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_081 hChildren result hResult

def saved_rows_50759 : List EndpointRow := [([0,10,11,13,13,13,0,9],1,1),([0,10,11,13,13,13,0,14],1,1),([0,10,11,13,13,17,10,14],0,1),([0,10,11,13,18,3,1,4],1,1),([0,10,11,13,18,7,11,4],0,1),([0,10,11,13,18,7,11,9],0,1),([0,10,11,18,3,13,10,14],0,1),([0,10,11,18,3,18,0,9],1,1),([0,10,11,18,3,18,0,14],1,1),([0,10,11,18,8,3,11,4],0,1),([0,10,11,18,8,3,11,9],0,1),([0,10,11,18,8,8,1,4],1,1),([0,10,16,3,14,3,1,4],1,1),([0,10,16,3,14,7,11,4],0,1),([0,10,16,3,14,7,11,9],0,1),([0,10,16,3,18,13,0,9],1,1),([0,10,16,3,18,13,0,14],1,1),([0,10,16,3,18,17,10,14],0,1),([0,10,16,8,4,3,11,4],0,1),([0,10,16,8,4,3,11,9],0,1),([0,10,16,8,4,8,1,4],1,1),([0,10,16,8,8,13,10,14],0,1),([0,10,16,8,8,18,0,9],1,1),([0,10,16,8,8,18,0,14],1,1),([0,15,1,14,3,13,10,14],0,1),([0,15,1,14,3,18,0,9],1,1),([0,15,1,14,3,18,0,14],1,1),([0,15,1,14,8,3,11,4],0,1),([0,15,1,14,8,3,11,9],0,1),([0,15,1,14,8,8,1,4],1,1),([0,15,1,18,13,13,0,9],1,1),([0,15,1,18,13,13,0,14],1,1),([0,15,1,18,13,17,10,14],0,1),([0,15,1,18,18,3,1,4],1,1),([0,15,1,18,18,7,11,4],0,1),([0,15,1,18,18,7,11,9],0,1),([0,15,6,4,4,3,11,4],0,1),([0,15,6,4,4,3,11,9],0,1),([0,15,6,4,4,8,1,4],1,1),([0,15,6,4,8,13,10,14],0,1),([0,15,6,4,8,18,0,9],1,1),([0,15,6,4,8,18,0,14],1,1),([0,15,6,8,14,3,1,4],1,1),([0,15,6,8,14,7,11,4],0,1),([0,15,6,8,14,7,11,9],0,1),([0,15,6,8,18,13,0,9],1,1),([0,15,6,8,18,13,0,14],1,1),([0,15,6,8,18,17,10,14],0,1)]

theorem saved_node_50759 :
    PlainNodeCoverage [10,3,5,12,16,15,9,12] [] 1 0 0 0 8 saved_rows_50759 := by
  have hChildren : ∀ e, e∈[(0,1,0),(0,1,1)] →
      PrefixTransitionCover [3,5,12,16,15,9,12] [] 1 0
        (fun result => result∈saved_rows_50759) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50757 := saved_node_50757 child hChild
      have hLift : ((saved_rows_50757).map (prependEndpoint 0)).all
          (fun result => decide (result∈saved_rows_50759))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 0 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50758 := saved_node_50758 child hChild
      have hLift : ((saved_rows_50758).map (prependEndpoint 0)).all
          (fun result => decide (result∈saved_rows_50759))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 0 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [3,5,12,16,15,9,12] [] 1 0 0 0 8
    [(0,1,0),(0,1,1)] (fun result => result∈saved_rows_50759)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_084 hChildren result hResult

def saved_rows_50762 : List EndpointRow := [([5,0,12,3,14,3,1,4],1,1),([5,0,12,3,14,7,11,4],0,1),([5,0,12,3,14,7,11,9],0,1),([5,0,12,3,18,13,0,9],1,1),([5,0,12,3,18,13,0,14],1,1),([5,0,12,3,18,17,10,14],0,1),([5,0,12,8,4,3,11,4],0,1),([5,0,12,8,4,3,11,9],0,1),([5,0,12,8,4,8,1,4],1,1),([5,0,12,8,8,13,10,14],0,1),([5,0,12,8,8,18,0,9],1,1),([5,0,12,8,8,18,0,14],1,1),([5,0,16,13,13,13,0,9],1,1),([5,0,16,13,13,13,0,14],1,1),([5,0,16,13,13,17,10,14],0,1),([5,0,16,13,18,3,1,4],1,1),([5,0,16,13,18,7,11,4],0,1),([5,0,16,13,18,7,11,9],0,1),([5,0,16,18,3,13,10,14],0,1),([5,0,16,18,3,18,0,9],1,1),([5,0,16,18,3,18,0,14],1,1),([5,0,16,18,8,3,11,4],0,1),([5,0,16,18,8,3,11,9],0,1),([5,0,16,18,8,8,1,4],1,1),([5,5,2,4,4,3,11,4],0,1),([5,5,2,4,4,3,11,9],0,1),([5,5,2,4,4,8,1,4],1,1),([5,5,2,4,8,13,10,14],0,1),([5,5,2,4,8,18,0,9],1,1),([5,5,2,4,8,18,0,14],1,1),([5,5,2,8,14,3,1,4],1,1),([5,5,2,8,14,7,11,4],0,1),([5,5,2,8,14,7,11,9],0,1),([5,5,2,8,18,13,0,9],1,1),([5,5,2,8,18,13,0,14],1,1),([5,5,2,8,18,17,10,14],0,1),([5,5,6,14,3,13,10,14],0,1),([5,5,6,14,3,18,0,9],1,1),([5,5,6,14,3,18,0,14],1,1),([5,5,6,14,8,3,11,4],0,1),([5,5,6,14,8,3,11,9],0,1),([5,5,6,14,8,8,1,4],1,1),([5,5,6,18,13,13,0,9],1,1),([5,5,6,18,13,13,0,14],1,1),([5,5,6,18,13,17,10,14],0,1),([5,5,6,18,18,3,1,4],1,1),([5,5,6,18,18,7,11,4],0,1),([5,5,6,18,18,7,11,9],0,1)]

theorem saved_node_50762 :
    PlainNodeCoverage [10,3,5,12,16,15,9,12] [] 1 0 0 1 9 saved_rows_50762 := by
  have hChildren : ∀ e, e∈[(5,0,0),(5,0,1)] →
      PrefixTransitionCover [3,5,12,16,15,9,12] [] 1 0
        (fun result => result∈saved_rows_50762) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50760 := saved_node_50760 child hChild
      have hLift : ((saved_rows_50760).map (prependEndpoint 5)).all
          (fun result => decide (result∈saved_rows_50762))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 5 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50761 := saved_node_50761 child hChild
      have hLift : ((saved_rows_50761).map (prependEndpoint 5)).all
          (fun result => decide (result∈saved_rows_50762))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 5 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [3,5,12,16,15,9,12] [] 1 0 0 1 9
    [(5,0,0),(5,0,1)] (fun result => result∈saved_rows_50762)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_087 hChildren result hResult

def saved_rows_50766 : List EndpointRow := [([10,10,1,14,3,13,10,14],0,1),([10,10,1,14,3,18,0,9],1,1),([10,10,1,14,3,18,0,14],1,1),([10,10,1,14,8,3,11,4],0,1),([10,10,1,14,8,3,11,9],0,1),([10,10,1,14,8,8,1,4],1,1),([10,10,1,18,13,13,0,9],1,1),([10,10,1,18,13,13,0,14],1,1),([10,10,1,18,13,17,10,14],0,1),([10,10,1,18,18,3,1,4],1,1),([10,10,1,18,18,7,11,4],0,1),([10,10,1,18,18,7,11,9],0,1),([10,10,6,4,4,3,11,4],0,1),([10,10,6,4,4,3,11,9],0,1),([10,10,6,4,4,8,1,4],1,1),([10,10,6,4,8,13,10,14],0,1),([10,10,6,4,8,18,0,9],1,1),([10,10,6,4,8,18,0,14],1,1),([10,10,6,8,14,3,1,4],1,1),([10,10,6,8,14,7,11,4],0,1),([10,10,6,8,14,7,11,9],0,1),([10,10,6,8,18,13,0,9],1,1),([10,10,6,8,18,13,0,14],1,1),([10,10,6,8,18,17,10,14],0,1),([10,14,11,13,13,13,0,9],1,1),([10,14,11,13,13,13,0,14],1,1),([10,14,11,13,13,17,10,14],0,1),([10,14,11,13,18,3,1,4],1,1),([10,14,11,13,18,7,11,4],0,1),([10,14,11,13,18,7,11,9],0,1),([10,14,11,18,3,13,10,14],0,1),([10,14,11,18,3,18,0,9],1,1),([10,14,11,18,3,18,0,14],1,1),([10,14,11,18,8,3,11,4],0,1),([10,14,11,18,8,3,11,9],0,1),([10,14,11,18,8,8,1,4],1,1),([10,14,16,3,14,3,1,4],1,1),([10,14,16,3,14,7,11,4],0,1),([10,14,16,3,14,7,11,9],0,1),([10,14,16,3,18,13,0,9],1,1),([10,14,16,3,18,13,0,14],1,1),([10,14,16,3,18,17,10,14],0,1),([10,14,16,8,4,3,11,4],0,1),([10,14,16,8,4,3,11,9],0,1),([10,14,16,8,4,8,1,4],1,1),([10,14,16,8,8,13,10,14],0,1),([10,14,16,8,8,18,0,9],1,1),([10,14,16,8,8,18,0,14],1,1)]

theorem saved_node_50766 :
    PlainNodeCoverage [10,3,5,12,16,15,9,12] [] 1 1 1 0 7 saved_rows_50766 := by
  have hChildren : ∀ e, e∈[(10,1,0),(10,1,1)] →
      PrefixTransitionCover [3,5,12,16,15,9,12] [] 1 1
        (fun result => result∈saved_rows_50766) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50764 := saved_node_50764 child hChild
      have hLift : ((saved_rows_50764).map (prependEndpoint 10)).all
          (fun result => decide (result∈saved_rows_50766))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 10 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50765 := saved_node_50765 child hChild
      have hLift : ((saved_rows_50765).map (prependEndpoint 10)).all
          (fun result => decide (result∈saved_rows_50766))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 10 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [3,5,12,16,15,9,12] [] 1 1 1 0 7
    [(10,1,0),(10,1,1)] (fun result => result∈saved_rows_50766)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_090 hChildren result hResult

def saved_rows_50769 : List EndpointRow := [([15,0,2,4,4,3,11,4],0,1),([15,0,2,4,4,3,11,9],0,1),([15,0,2,4,4,8,1,4],1,1),([15,0,2,4,8,13,10,14],0,1),([15,0,2,4,8,18,0,9],1,1),([15,0,2,4,8,18,0,14],1,1),([15,0,2,8,14,3,1,4],1,1),([15,0,2,8,14,7,11,4],0,1),([15,0,2,8,14,7,11,9],0,1),([15,0,2,8,18,13,0,9],1,1),([15,0,2,8,18,13,0,14],1,1),([15,0,2,8,18,17,10,14],0,1),([15,0,6,14,3,13,10,14],0,1),([15,0,6,14,3,18,0,9],1,1),([15,0,6,14,3,18,0,14],1,1),([15,0,6,14,8,3,11,4],0,1),([15,0,6,14,8,3,11,9],0,1),([15,0,6,14,8,8,1,4],1,1),([15,0,6,18,13,13,0,9],1,1),([15,0,6,18,13,13,0,14],1,1),([15,0,6,18,13,17,10,14],0,1),([15,0,6,18,18,3,1,4],1,1),([15,0,6,18,18,7,11,4],0,1),([15,0,6,18,18,7,11,9],0,1),([15,4,12,3,14,3,1,4],1,1),([15,4,12,3,14,7,11,4],0,1),([15,4,12,3,14,7,11,9],0,1),([15,4,12,3,18,13,0,9],1,1),([15,4,12,3,18,13,0,14],1,1),([15,4,12,3,18,17,10,14],0,1),([15,4,12,8,4,3,11,4],0,1),([15,4,12,8,4,3,11,9],0,1),([15,4,12,8,4,8,1,4],1,1),([15,4,12,8,8,13,10,14],0,1),([15,4,12,8,8,18,0,9],1,1),([15,4,12,8,8,18,0,14],1,1),([15,4,16,13,13,13,0,9],1,1),([15,4,16,13,13,13,0,14],1,1),([15,4,16,13,13,17,10,14],0,1),([15,4,16,13,18,3,1,4],1,1),([15,4,16,13,18,7,11,4],0,1),([15,4,16,13,18,7,11,9],0,1),([15,4,16,18,3,13,10,14],0,1),([15,4,16,18,3,18,0,9],1,1),([15,4,16,18,3,18,0,14],1,1),([15,4,16,18,8,3,11,4],0,1),([15,4,16,18,8,3,11,9],0,1),([15,4,16,18,8,8,1,4],1,1)]

theorem saved_node_50769 :
    PlainNodeCoverage [10,3,5,12,16,15,9,12] [] 1 1 1 1 8 saved_rows_50769 := by
  have hChildren : ∀ e, e∈[(15,0,0),(15,0,1)] →
      PrefixTransitionCover [3,5,12,16,15,9,12] [] 1 1
        (fun result => result∈saved_rows_50769) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50767 := saved_node_50767 child hChild
      have hLift : ((saved_rows_50767).map (prependEndpoint 15)).all
          (fun result => decide (result∈saved_rows_50769))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 15 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50768 := saved_node_50768 child hChild
      have hLift : ((saved_rows_50768).map (prependEndpoint 15)).all
          (fun result => decide (result∈saved_rows_50769))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 15 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [3,5,12,16,15,9,12] [] 1 1 1 1 8
    [(15,0,0),(15,0,1)] (fun result => result∈saved_rows_50769)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_093 hChildren result hResult

def saved_rows_50738 : List EndpointRow := [([4,1,0,12,3,14,3,1,4],1,1),([4,1,0,12,3,14,7,11,4],0,1),([4,1,0,12,3,14,7,11,9],0,1),([4,1,0,12,3,18,13,0,9],1,1),([4,1,0,12,3,18,13,0,14],1,1),([4,1,0,12,3,18,17,10,14],0,1),([4,1,0,12,8,4,3,11,4],0,1),([4,1,0,12,8,4,3,11,9],0,1),([4,1,0,12,8,4,8,1,4],1,1),([4,1,0,12,8,8,13,10,14],0,1),([4,1,0,12,8,8,18,0,9],1,1),([4,1,0,12,8,8,18,0,14],1,1),([4,1,0,16,13,13,13,0,9],1,1),([4,1,0,16,13,13,13,0,14],1,1),([4,1,0,16,13,13,17,10,14],0,1),([4,1,0,16,13,18,3,1,4],1,1),([4,1,0,16,13,18,7,11,4],0,1),([4,1,0,16,13,18,7,11,9],0,1),([4,1,0,16,18,3,13,10,14],0,1),([4,1,0,16,18,3,18,0,9],1,1),([4,1,0,16,18,3,18,0,14],1,1),([4,1,0,16,18,8,3,11,4],0,1),([4,1,0,16,18,8,3,11,9],0,1),([4,1,0,16,18,8,8,1,4],1,1),([4,1,5,2,4,4,3,11,4],0,1),([4,1,5,2,4,4,3,11,9],0,1),([4,1,5,2,4,4,8,1,4],1,1),([4,1,5,2,4,8,13,10,14],0,1),([4,1,5,2,4,8,18,0,9],1,1),([4,1,5,2,4,8,18,0,14],1,1),([4,1,5,2,8,14,3,1,4],1,1),([4,1,5,2,8,14,7,11,4],0,1),([4,1,5,2,8,14,7,11,9],0,1),([4,1,5,2,8,18,13,0,9],1,1),([4,1,5,2,8,18,13,0,14],1,1),([4,1,5,2,8,18,17,10,14],0,1),([4,1,5,6,14,3,13,10,14],0,1),([4,1,5,6,14,3,18,0,9],1,1),([4,1,5,6,14,3,18,0,14],1,1),([4,1,5,6,14,8,3,11,4],0,1),([4,1,5,6,14,8,3,11,9],0,1),([4,1,5,6,14,8,8,1,4],1,1),([4,1,5,6,18,13,13,0,9],1,1),([4,1,5,6,18,13,13,0,14],1,1),([4,1,5,6,18,13,17,10,14],0,1),([4,1,5,6,18,18,3,1,4],1,1),([4,1,5,6,18,18,7,11,4],0,1),([4,1,5,6,18,18,7,11,9],0,1),([4,5,10,11,13,13,13,0,9],1,1),([4,5,10,11,13,13,13,0,14],1,1),([4,5,10,11,13,13,17,10,14],0,1),([4,5,10,11,13,18,3,1,4],1,1),([4,5,10,11,13,18,7,11,4],0,1),([4,5,10,11,13,18,7,11,9],0,1),([4,5,10,11,18,3,13,10,14],0,1),([4,5,10,11,18,3,18,0,9],1,1),([4,5,10,11,18,3,18,0,14],1,1),([4,5,10,11,18,8,3,11,4],0,1),([4,5,10,11,18,8,3,11,9],0,1),([4,5,10,11,18,8,8,1,4],1,1),([4,5,10,16,3,14,3,1,4],1,1),([4,5,10,16,3,14,7,11,4],0,1),([4,5,10,16,3,14,7,11,9],0,1),([4,5,10,16,3,18,13,0,9],1,1),([4,5,10,16,3,18,13,0,14],1,1),([4,5,10,16,3,18,17,10,14],0,1),([4,5,10,16,8,4,3,11,4],0,1),([4,5,10,16,8,4,3,11,9],0,1),([4,5,10,16,8,4,8,1,4],1,1),([4,5,10,16,8,8,13,10,14],0,1),([4,5,10,16,8,8,18,0,9],1,1),([4,5,10,16,8,8,18,0,14],1,1),([4,5,15,1,14,3,13,10,14],0,1),([4,5,15,1,14,3,18,0,9],1,1),([4,5,15,1,14,3,18,0,14],1,1),([4,5,15,1,14,8,3,11,4],0,1),([4,5,15,1,14,8,3,11,9],0,1),([4,5,15,1,14,8,8,1,4],1,1),([4,5,15,1,18,13,13,0,9],1,1),([4,5,15,1,18,13,13,0,14],1,1),([4,5,15,1,18,13,17,10,14],0,1),([4,5,15,1,18,18,3,1,4],1,1),([4,5,15,1,18,18,7,11,4],0,1),([4,5,15,1,18,18,7,11,9],0,1),([4,5,15,6,4,4,3,11,4],0,1),([4,5,15,6,4,4,3,11,9],0,1),([4,5,15,6,4,4,8,1,4],1,1),([4,5,15,6,4,8,13,10,14],0,1),([4,5,15,6,4,8,18,0,9],1,1),([4,5,15,6,4,8,18,0,14],1,1),([4,5,15,6,8,14,3,1,4],1,1),([4,5,15,6,8,14,7,11,4],0,1),([4,5,15,6,8,14,7,11,9],0,1),([4,5,15,6,8,18,13,0,9],1,1),([4,5,15,6,8,18,13,0,14],1,1),([4,5,15,6,8,18,17,10,14],0,1)]

theorem saved_node_50738 :
    PlainNodeCoverage [12,10,3,5,12,16,15,9,12] [] 0 0 0 0 4 saved_rows_50738 := by
  have hChildren : ∀ e, e∈[(4,0,0),(4,0,1)] →
      PrefixTransitionCover [10,3,5,12,16,15,9,12] [] 0 0
        (fun result => result∈saved_rows_50738) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50722 := saved_node_50722 child hChild
      have hLift : ((saved_rows_50722).map (prependEndpoint 4)).all
          (fun result => decide (result∈saved_rows_50738))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 4 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50737 := saved_node_50737 child hChild
      have hLift : ((saved_rows_50737).map (prependEndpoint 4)).all
          (fun result => decide (result∈saved_rows_50738))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 4 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 12 [10,3,5,12,16,15,9,12] [] 0 0 0 0 4
    [(4,0,0),(4,0,1)] (fun result => result∈saved_rows_50738)
    UniformCapLeftTailDynamics.Q7Query2475Cells01.cell_070 hChildren result hResult

def saved_rows_50753 : List EndpointRow := [([8,11,0,2,4,4,3,11,4],0,1),([8,11,0,2,4,4,3,11,9],0,1),([8,11,0,2,4,4,8,1,4],1,1),([8,11,0,2,4,8,13,10,14],0,1),([8,11,0,2,4,8,18,0,9],1,1),([8,11,0,2,4,8,18,0,14],1,1),([8,11,0,2,8,14,3,1,4],1,1),([8,11,0,2,8,14,7,11,4],0,1),([8,11,0,2,8,14,7,11,9],0,1),([8,11,0,2,8,18,13,0,9],1,1),([8,11,0,2,8,18,13,0,14],1,1),([8,11,0,2,8,18,17,10,14],0,1),([8,11,0,6,14,3,13,10,14],0,1),([8,11,0,6,14,3,18,0,9],1,1),([8,11,0,6,14,3,18,0,14],1,1),([8,11,0,6,14,8,3,11,4],0,1),([8,11,0,6,14,8,3,11,9],0,1),([8,11,0,6,14,8,8,1,4],1,1),([8,11,0,6,18,13,13,0,9],1,1),([8,11,0,6,18,13,13,0,14],1,1),([8,11,0,6,18,13,17,10,14],0,1),([8,11,0,6,18,18,3,1,4],1,1),([8,11,0,6,18,18,7,11,4],0,1),([8,11,0,6,18,18,7,11,9],0,1),([8,11,4,12,3,14,3,1,4],1,1),([8,11,4,12,3,14,7,11,4],0,1),([8,11,4,12,3,14,7,11,9],0,1),([8,11,4,12,3,18,13,0,9],1,1),([8,11,4,12,3,18,13,0,14],1,1),([8,11,4,12,3,18,17,10,14],0,1),([8,11,4,12,8,4,3,11,4],0,1),([8,11,4,12,8,4,3,11,9],0,1),([8,11,4,12,8,4,8,1,4],1,1),([8,11,4,12,8,8,13,10,14],0,1),([8,11,4,12,8,8,18,0,9],1,1),([8,11,4,12,8,8,18,0,14],1,1),([8,11,4,16,13,13,13,0,9],1,1),([8,11,4,16,13,13,13,0,14],1,1),([8,11,4,16,13,13,17,10,14],0,1),([8,11,4,16,13,18,3,1,4],1,1),([8,11,4,16,13,18,7,11,4],0,1),([8,11,4,16,13,18,7,11,9],0,1),([8,11,4,16,18,3,13,10,14],0,1),([8,11,4,16,18,3,18,0,9],1,1),([8,11,4,16,18,3,18,0,14],1,1),([8,11,4,16,18,8,3,11,4],0,1),([8,11,4,16,18,8,3,11,9],0,1),([8,11,4,16,18,8,8,1,4],1,1),([8,15,10,1,14,3,13,10,14],0,1),([8,15,10,1,14,3,18,0,9],1,1),([8,15,10,1,14,3,18,0,14],1,1),([8,15,10,1,14,8,3,11,4],0,1),([8,15,10,1,14,8,3,11,9],0,1),([8,15,10,1,14,8,8,1,4],1,1),([8,15,10,1,18,13,13,0,9],1,1),([8,15,10,1,18,13,13,0,14],1,1),([8,15,10,1,18,13,17,10,14],0,1),([8,15,10,1,18,18,3,1,4],1,1),([8,15,10,1,18,18,7,11,4],0,1),([8,15,10,1,18,18,7,11,9],0,1),([8,15,10,6,4,4,3,11,4],0,1),([8,15,10,6,4,4,3,11,9],0,1),([8,15,10,6,4,4,8,1,4],1,1),([8,15,10,6,4,8,13,10,14],0,1),([8,15,10,6,4,8,18,0,9],1,1),([8,15,10,6,4,8,18,0,14],1,1),([8,15,10,6,8,14,3,1,4],1,1),([8,15,10,6,8,14,7,11,4],0,1),([8,15,10,6,8,14,7,11,9],0,1),([8,15,10,6,8,18,13,0,9],1,1),([8,15,10,6,8,18,13,0,14],1,1),([8,15,10,6,8,18,17,10,14],0,1),([8,15,14,11,13,13,13,0,9],1,1),([8,15,14,11,13,13,13,0,14],1,1),([8,15,14,11,13,13,17,10,14],0,1),([8,15,14,11,13,18,3,1,4],1,1),([8,15,14,11,13,18,7,11,4],0,1),([8,15,14,11,13,18,7,11,9],0,1),([8,15,14,11,18,3,13,10,14],0,1),([8,15,14,11,18,3,18,0,9],1,1),([8,15,14,11,18,3,18,0,14],1,1),([8,15,14,11,18,8,3,11,4],0,1),([8,15,14,11,18,8,3,11,9],0,1),([8,15,14,11,18,8,8,1,4],1,1),([8,15,14,16,3,14,3,1,4],1,1),([8,15,14,16,3,14,7,11,4],0,1),([8,15,14,16,3,14,7,11,9],0,1),([8,15,14,16,3,18,13,0,9],1,1),([8,15,14,16,3,18,13,0,14],1,1),([8,15,14,16,3,18,17,10,14],0,1),([8,15,14,16,8,4,3,11,4],0,1),([8,15,14,16,8,4,3,11,9],0,1),([8,15,14,16,8,4,8,1,4],1,1),([8,15,14,16,8,8,13,10,14],0,1),([8,15,14,16,8,8,18,0,9],1,1),([8,15,14,16,8,8,18,0,14],1,1)]

theorem saved_node_50753 :
    PlainNodeCoverage [12,10,3,5,12,16,15,9,12] [] 0 0 0 1 5 saved_rows_50753 := by
  have hChildren : ∀ e, e∈[(8,1,0),(8,1,1)] →
      PrefixTransitionCover [10,3,5,12,16,15,9,12] [] 0 0
        (fun result => result∈saved_rows_50753) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50745 := saved_node_50745 child hChild
      have hLift : ((saved_rows_50745).map (prependEndpoint 8)).all
          (fun result => decide (result∈saved_rows_50753))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 8 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50752 := saved_node_50752 child hChild
      have hLift : ((saved_rows_50752).map (prependEndpoint 8)).all
          (fun result => decide (result∈saved_rows_50753))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 8 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 12 [10,3,5,12,16,15,9,12] [] 0 0 0 1 5
    [(8,1,0),(8,1,1)] (fun result => result∈saved_rows_50753)
    UniformCapLeftTailDynamics.Q7Query2475Cells01.cell_071 hChildren result hResult

def saved_rows_50763 : List EndpointRow := [([14,0,10,11,13,13,13,0,9],1,1),([14,0,10,11,13,13,13,0,14],1,1),([14,0,10,11,13,13,17,10,14],0,1),([14,0,10,11,13,18,3,1,4],1,1),([14,0,10,11,13,18,7,11,4],0,1),([14,0,10,11,13,18,7,11,9],0,1),([14,0,10,11,18,3,13,10,14],0,1),([14,0,10,11,18,3,18,0,9],1,1),([14,0,10,11,18,3,18,0,14],1,1),([14,0,10,11,18,8,3,11,4],0,1),([14,0,10,11,18,8,3,11,9],0,1),([14,0,10,11,18,8,8,1,4],1,1),([14,0,10,16,3,14,3,1,4],1,1),([14,0,10,16,3,14,7,11,4],0,1),([14,0,10,16,3,14,7,11,9],0,1),([14,0,10,16,3,18,13,0,9],1,1),([14,0,10,16,3,18,13,0,14],1,1),([14,0,10,16,3,18,17,10,14],0,1),([14,0,10,16,8,4,3,11,4],0,1),([14,0,10,16,8,4,3,11,9],0,1),([14,0,10,16,8,4,8,1,4],1,1),([14,0,10,16,8,8,13,10,14],0,1),([14,0,10,16,8,8,18,0,9],1,1),([14,0,10,16,8,8,18,0,14],1,1),([14,0,15,1,14,3,13,10,14],0,1),([14,0,15,1,14,3,18,0,9],1,1),([14,0,15,1,14,3,18,0,14],1,1),([14,0,15,1,14,8,3,11,4],0,1),([14,0,15,1,14,8,3,11,9],0,1),([14,0,15,1,14,8,8,1,4],1,1),([14,0,15,1,18,13,13,0,9],1,1),([14,0,15,1,18,13,13,0,14],1,1),([14,0,15,1,18,13,17,10,14],0,1),([14,0,15,1,18,18,3,1,4],1,1),([14,0,15,1,18,18,7,11,4],0,1),([14,0,15,1,18,18,7,11,9],0,1),([14,0,15,6,4,4,3,11,4],0,1),([14,0,15,6,4,4,3,11,9],0,1),([14,0,15,6,4,4,8,1,4],1,1),([14,0,15,6,4,8,13,10,14],0,1),([14,0,15,6,4,8,18,0,9],1,1),([14,0,15,6,4,8,18,0,14],1,1),([14,0,15,6,8,14,3,1,4],1,1),([14,0,15,6,8,14,7,11,4],0,1),([14,0,15,6,8,14,7,11,9],0,1),([14,0,15,6,8,18,13,0,9],1,1),([14,0,15,6,8,18,13,0,14],1,1),([14,0,15,6,8,18,17,10,14],0,1),([14,5,0,12,3,14,3,1,4],1,1),([14,5,0,12,3,14,7,11,4],0,1),([14,5,0,12,3,14,7,11,9],0,1),([14,5,0,12,3,18,13,0,9],1,1),([14,5,0,12,3,18,13,0,14],1,1),([14,5,0,12,3,18,17,10,14],0,1),([14,5,0,12,8,4,3,11,4],0,1),([14,5,0,12,8,4,3,11,9],0,1),([14,5,0,12,8,4,8,1,4],1,1),([14,5,0,12,8,8,13,10,14],0,1),([14,5,0,12,8,8,18,0,9],1,1),([14,5,0,12,8,8,18,0,14],1,1),([14,5,0,16,13,13,13,0,9],1,1),([14,5,0,16,13,13,13,0,14],1,1),([14,5,0,16,13,13,17,10,14],0,1),([14,5,0,16,13,18,3,1,4],1,1),([14,5,0,16,13,18,7,11,4],0,1),([14,5,0,16,13,18,7,11,9],0,1),([14,5,0,16,18,3,13,10,14],0,1),([14,5,0,16,18,3,18,0,9],1,1),([14,5,0,16,18,3,18,0,14],1,1),([14,5,0,16,18,8,3,11,4],0,1),([14,5,0,16,18,8,3,11,9],0,1),([14,5,0,16,18,8,8,1,4],1,1),([14,5,5,2,4,4,3,11,4],0,1),([14,5,5,2,4,4,3,11,9],0,1),([14,5,5,2,4,4,8,1,4],1,1),([14,5,5,2,4,8,13,10,14],0,1),([14,5,5,2,4,8,18,0,9],1,1),([14,5,5,2,4,8,18,0,14],1,1),([14,5,5,2,8,14,3,1,4],1,1),([14,5,5,2,8,14,7,11,4],0,1),([14,5,5,2,8,14,7,11,9],0,1),([14,5,5,2,8,18,13,0,9],1,1),([14,5,5,2,8,18,13,0,14],1,1),([14,5,5,2,8,18,17,10,14],0,1),([14,5,5,6,14,3,13,10,14],0,1),([14,5,5,6,14,3,18,0,9],1,1),([14,5,5,6,14,3,18,0,14],1,1),([14,5,5,6,14,8,3,11,4],0,1),([14,5,5,6,14,8,3,11,9],0,1),([14,5,5,6,14,8,8,1,4],1,1),([14,5,5,6,18,13,13,0,9],1,1),([14,5,5,6,18,13,13,0,14],1,1),([14,5,5,6,18,13,17,10,14],0,1),([14,5,5,6,18,18,3,1,4],1,1),([14,5,5,6,18,18,7,11,4],0,1),([14,5,5,6,18,18,7,11,9],0,1)]

theorem saved_node_50763 :
    PlainNodeCoverage [12,10,3,5,12,16,15,9,12] [] 0 1 1 0 3 saved_rows_50763 := by
  have hChildren : ∀ e, e∈[(14,0,0),(14,0,1)] →
      PrefixTransitionCover [10,3,5,12,16,15,9,12] [] 0 1
        (fun result => result∈saved_rows_50763) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50759 := saved_node_50759 child hChild
      have hLift : ((saved_rows_50759).map (prependEndpoint 14)).all
          (fun result => decide (result∈saved_rows_50763))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 14 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50762 := saved_node_50762 child hChild
      have hLift : ((saved_rows_50762).map (prependEndpoint 14)).all
          (fun result => decide (result∈saved_rows_50763))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 14 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 12 [10,3,5,12,16,15,9,12] [] 0 1 1 0 3
    [(14,0,0),(14,0,1)] (fun result => result∈saved_rows_50763)
    UniformCapLeftTailDynamics.Q7Query2475Cells01.cell_072 hChildren result hResult

def saved_rows_50770 : List EndpointRow := [([18,10,10,1,14,3,13,10,14],0,1),([18,10,10,1,14,3,18,0,9],1,1),([18,10,10,1,14,3,18,0,14],1,1),([18,10,10,1,14,8,3,11,4],0,1),([18,10,10,1,14,8,3,11,9],0,1),([18,10,10,1,14,8,8,1,4],1,1),([18,10,10,1,18,13,13,0,9],1,1),([18,10,10,1,18,13,13,0,14],1,1),([18,10,10,1,18,13,17,10,14],0,1),([18,10,10,1,18,18,3,1,4],1,1),([18,10,10,1,18,18,7,11,4],0,1),([18,10,10,1,18,18,7,11,9],0,1),([18,10,10,6,4,4,3,11,4],0,1),([18,10,10,6,4,4,3,11,9],0,1),([18,10,10,6,4,4,8,1,4],1,1),([18,10,10,6,4,8,13,10,14],0,1),([18,10,10,6,4,8,18,0,9],1,1),([18,10,10,6,4,8,18,0,14],1,1),([18,10,10,6,8,14,3,1,4],1,1),([18,10,10,6,8,14,7,11,4],0,1),([18,10,10,6,8,14,7,11,9],0,1),([18,10,10,6,8,18,13,0,9],1,1),([18,10,10,6,8,18,13,0,14],1,1),([18,10,10,6,8,18,17,10,14],0,1),([18,10,14,11,13,13,13,0,9],1,1),([18,10,14,11,13,13,13,0,14],1,1),([18,10,14,11,13,13,17,10,14],0,1),([18,10,14,11,13,18,3,1,4],1,1),([18,10,14,11,13,18,7,11,4],0,1),([18,10,14,11,13,18,7,11,9],0,1),([18,10,14,11,18,3,13,10,14],0,1),([18,10,14,11,18,3,18,0,9],1,1),([18,10,14,11,18,3,18,0,14],1,1),([18,10,14,11,18,8,3,11,4],0,1),([18,10,14,11,18,8,3,11,9],0,1),([18,10,14,11,18,8,8,1,4],1,1),([18,10,14,16,3,14,3,1,4],1,1),([18,10,14,16,3,14,7,11,4],0,1),([18,10,14,16,3,14,7,11,9],0,1),([18,10,14,16,3,18,13,0,9],1,1),([18,10,14,16,3,18,13,0,14],1,1),([18,10,14,16,3,18,17,10,14],0,1),([18,10,14,16,8,4,3,11,4],0,1),([18,10,14,16,8,4,3,11,9],0,1),([18,10,14,16,8,4,8,1,4],1,1),([18,10,14,16,8,8,13,10,14],0,1),([18,10,14,16,8,8,18,0,9],1,1),([18,10,14,16,8,8,18,0,14],1,1),([18,15,0,2,4,4,3,11,4],0,1),([18,15,0,2,4,4,3,11,9],0,1),([18,15,0,2,4,4,8,1,4],1,1),([18,15,0,2,4,8,13,10,14],0,1),([18,15,0,2,4,8,18,0,9],1,1),([18,15,0,2,4,8,18,0,14],1,1),([18,15,0,2,8,14,3,1,4],1,1),([18,15,0,2,8,14,7,11,4],0,1),([18,15,0,2,8,14,7,11,9],0,1),([18,15,0,2,8,18,13,0,9],1,1),([18,15,0,2,8,18,13,0,14],1,1),([18,15,0,2,8,18,17,10,14],0,1),([18,15,0,6,14,3,13,10,14],0,1),([18,15,0,6,14,3,18,0,9],1,1),([18,15,0,6,14,3,18,0,14],1,1),([18,15,0,6,14,8,3,11,4],0,1),([18,15,0,6,14,8,3,11,9],0,1),([18,15,0,6,14,8,8,1,4],1,1),([18,15,0,6,18,13,13,0,9],1,1),([18,15,0,6,18,13,13,0,14],1,1),([18,15,0,6,18,13,17,10,14],0,1),([18,15,0,6,18,18,3,1,4],1,1),([18,15,0,6,18,18,7,11,4],0,1),([18,15,0,6,18,18,7,11,9],0,1),([18,15,4,12,3,14,3,1,4],1,1),([18,15,4,12,3,14,7,11,4],0,1),([18,15,4,12,3,14,7,11,9],0,1),([18,15,4,12,3,18,13,0,9],1,1),([18,15,4,12,3,18,13,0,14],1,1),([18,15,4,12,3,18,17,10,14],0,1),([18,15,4,12,8,4,3,11,4],0,1),([18,15,4,12,8,4,3,11,9],0,1),([18,15,4,12,8,4,8,1,4],1,1),([18,15,4,12,8,8,13,10,14],0,1),([18,15,4,12,8,8,18,0,9],1,1),([18,15,4,12,8,8,18,0,14],1,1),([18,15,4,16,13,13,13,0,9],1,1),([18,15,4,16,13,13,13,0,14],1,1),([18,15,4,16,13,13,17,10,14],0,1),([18,15,4,16,13,18,3,1,4],1,1),([18,15,4,16,13,18,7,11,4],0,1),([18,15,4,16,13,18,7,11,9],0,1),([18,15,4,16,18,3,13,10,14],0,1),([18,15,4,16,18,3,18,0,9],1,1),([18,15,4,16,18,3,18,0,14],1,1),([18,15,4,16,18,8,3,11,4],0,1),([18,15,4,16,18,8,3,11,9],0,1),([18,15,4,16,18,8,8,1,4],1,1)]

theorem saved_node_50770 :
    PlainNodeCoverage [12,10,3,5,12,16,15,9,12] [] 0 1 1 1 4 saved_rows_50770 := by
  have hChildren : ∀ e, e∈[(18,1,0),(18,1,1)] →
      PrefixTransitionCover [10,3,5,12,16,15,9,12] [] 0 1
        (fun result => result∈saved_rows_50770) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50766 := saved_node_50766 child hChild
      have hLift : ((saved_rows_50766).map (prependEndpoint 18)).all
          (fun result => decide (result∈saved_rows_50770))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 18 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50769 := saved_node_50769 child hChild
      have hLift : ((saved_rows_50769).map (prependEndpoint 18)).all
          (fun result => decide (result∈saved_rows_50770))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 18 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 12 [10,3,5,12,16,15,9,12] [] 0 1 1 1 4
    [(18,1,0),(18,1,1)] (fun result => result∈saved_rows_50770)
    UniformCapLeftTailDynamics.Q7Query2475Cells01.cell_073 hChildren result hResult

def saved_rows_50754 : List EndpointRow := [([2,4,1,0,12,3,14,3,1,4],1,1),([2,4,1,0,12,3,14,7,11,4],0,1),([2,4,1,0,12,3,14,7,11,9],0,1),([2,4,1,0,12,3,18,13,0,9],1,1),([2,4,1,0,12,3,18,13,0,14],1,1),([2,4,1,0,12,3,18,17,10,14],0,1),([2,4,1,0,12,8,4,3,11,4],0,1),([2,4,1,0,12,8,4,3,11,9],0,1),([2,4,1,0,12,8,4,8,1,4],1,1),([2,4,1,0,12,8,8,13,10,14],0,1),([2,4,1,0,12,8,8,18,0,9],1,1),([2,4,1,0,12,8,8,18,0,14],1,1),([2,4,1,0,16,13,13,13,0,9],1,1),([2,4,1,0,16,13,13,13,0,14],1,1),([2,4,1,0,16,13,13,17,10,14],0,1),([2,4,1,0,16,13,18,3,1,4],1,1),([2,4,1,0,16,13,18,7,11,4],0,1),([2,4,1,0,16,13,18,7,11,9],0,1),([2,4,1,0,16,18,3,13,10,14],0,1),([2,4,1,0,16,18,3,18,0,9],1,1),([2,4,1,0,16,18,3,18,0,14],1,1),([2,4,1,0,16,18,8,3,11,4],0,1),([2,4,1,0,16,18,8,3,11,9],0,1),([2,4,1,0,16,18,8,8,1,4],1,1),([2,4,1,5,2,4,4,3,11,4],0,1),([2,4,1,5,2,4,4,3,11,9],0,1),([2,4,1,5,2,4,4,8,1,4],1,1),([2,4,1,5,2,4,8,13,10,14],0,1),([2,4,1,5,2,4,8,18,0,9],1,1),([2,4,1,5,2,4,8,18,0,14],1,1),([2,4,1,5,2,8,14,3,1,4],1,1),([2,4,1,5,2,8,14,7,11,4],0,1),([2,4,1,5,2,8,14,7,11,9],0,1),([2,4,1,5,2,8,18,13,0,9],1,1),([2,4,1,5,2,8,18,13,0,14],1,1),([2,4,1,5,2,8,18,17,10,14],0,1),([2,4,1,5,6,14,3,13,10,14],0,1),([2,4,1,5,6,14,3,18,0,9],1,1),([2,4,1,5,6,14,3,18,0,14],1,1),([2,4,1,5,6,14,8,3,11,4],0,1),([2,4,1,5,6,14,8,3,11,9],0,1),([2,4,1,5,6,14,8,8,1,4],1,1),([2,4,1,5,6,18,13,13,0,9],1,1),([2,4,1,5,6,18,13,13,0,14],1,1),([2,4,1,5,6,18,13,17,10,14],0,1),([2,4,1,5,6,18,18,3,1,4],1,1),([2,4,1,5,6,18,18,7,11,4],0,1),([2,4,1,5,6,18,18,7,11,9],0,1),([2,4,5,10,11,13,13,13,0,9],1,1),([2,4,5,10,11,13,13,13,0,14],1,1),([2,4,5,10,11,13,13,17,10,14],0,1),([2,4,5,10,11,13,18,3,1,4],1,1),([2,4,5,10,11,13,18,7,11,4],0,1),([2,4,5,10,11,13,18,7,11,9],0,1),([2,4,5,10,11,18,3,13,10,14],0,1),([2,4,5,10,11,18,3,18,0,9],1,1),([2,4,5,10,11,18,3,18,0,14],1,1),([2,4,5,10,11,18,8,3,11,4],0,1),([2,4,5,10,11,18,8,3,11,9],0,1),([2,4,5,10,11,18,8,8,1,4],1,1),([2,4,5,10,16,3,14,3,1,4],1,1),([2,4,5,10,16,3,14,7,11,4],0,1),([2,4,5,10,16,3,14,7,11,9],0,1),([2,4,5,10,16,3,18,13,0,9],1,1),([2,4,5,10,16,3,18,13,0,14],1,1),([2,4,5,10,16,3,18,17,10,14],0,1),([2,4,5,10,16,8,4,3,11,4],0,1),([2,4,5,10,16,8,4,3,11,9],0,1),([2,4,5,10,16,8,4,8,1,4],1,1),([2,4,5,10,16,8,8,13,10,14],0,1),([2,4,5,10,16,8,8,18,0,9],1,1),([2,4,5,10,16,8,8,18,0,14],1,1),([2,4,5,15,1,14,3,13,10,14],0,1),([2,4,5,15,1,14,3,18,0,9],1,1),([2,4,5,15,1,14,3,18,0,14],1,1),([2,4,5,15,1,14,8,3,11,4],0,1),([2,4,5,15,1,14,8,3,11,9],0,1),([2,4,5,15,1,14,8,8,1,4],1,1),([2,4,5,15,1,18,13,13,0,9],1,1),([2,4,5,15,1,18,13,13,0,14],1,1),([2,4,5,15,1,18,13,17,10,14],0,1),([2,4,5,15,1,18,18,3,1,4],1,1),([2,4,5,15,1,18,18,7,11,4],0,1),([2,4,5,15,1,18,18,7,11,9],0,1),([2,4,5,15,6,4,4,3,11,4],0,1),([2,4,5,15,6,4,4,3,11,9],0,1),([2,4,5,15,6,4,4,8,1,4],1,1),([2,4,5,15,6,4,8,13,10,14],0,1),([2,4,5,15,6,4,8,18,0,9],1,1),([2,4,5,15,6,4,8,18,0,14],1,1),([2,4,5,15,6,8,14,3,1,4],1,1),([2,4,5,15,6,8,14,7,11,4],0,1),([2,4,5,15,6,8,14,7,11,9],0,1),([2,4,5,15,6,8,18,13,0,9],1,1),([2,4,5,15,6,8,18,13,0,14],1,1),([2,4,5,15,6,8,18,17,10,14],0,1),([2,8,11,0,2,4,4,3,11,4],0,1),([2,8,11,0,2,4,4,3,11,9],0,1),([2,8,11,0,2,4,4,8,1,4],1,1),([2,8,11,0,2,4,8,13,10,14],0,1),([2,8,11,0,2,4,8,18,0,9],1,1),([2,8,11,0,2,4,8,18,0,14],1,1),([2,8,11,0,2,8,14,3,1,4],1,1),([2,8,11,0,2,8,14,7,11,4],0,1),([2,8,11,0,2,8,14,7,11,9],0,1),([2,8,11,0,2,8,18,13,0,9],1,1),([2,8,11,0,2,8,18,13,0,14],1,1),([2,8,11,0,2,8,18,17,10,14],0,1),([2,8,11,0,6,14,3,13,10,14],0,1),([2,8,11,0,6,14,3,18,0,9],1,1),([2,8,11,0,6,14,3,18,0,14],1,1),([2,8,11,0,6,14,8,3,11,4],0,1),([2,8,11,0,6,14,8,3,11,9],0,1),([2,8,11,0,6,14,8,8,1,4],1,1),([2,8,11,0,6,18,13,13,0,9],1,1),([2,8,11,0,6,18,13,13,0,14],1,1),([2,8,11,0,6,18,13,17,10,14],0,1),([2,8,11,0,6,18,18,3,1,4],1,1),([2,8,11,0,6,18,18,7,11,4],0,1),([2,8,11,0,6,18,18,7,11,9],0,1),([2,8,11,4,12,3,14,3,1,4],1,1),([2,8,11,4,12,3,14,7,11,4],0,1),([2,8,11,4,12,3,14,7,11,9],0,1),([2,8,11,4,12,3,18,13,0,9],1,1),([2,8,11,4,12,3,18,13,0,14],1,1),([2,8,11,4,12,3,18,17,10,14],0,1),([2,8,11,4,12,8,4,3,11,4],0,1),([2,8,11,4,12,8,4,3,11,9],0,1),([2,8,11,4,12,8,4,8,1,4],1,1),([2,8,11,4,12,8,8,13,10,14],0,1),([2,8,11,4,12,8,8,18,0,9],1,1),([2,8,11,4,12,8,8,18,0,14],1,1),([2,8,11,4,16,13,13,13,0,9],1,1),([2,8,11,4,16,13,13,13,0,14],1,1),([2,8,11,4,16,13,13,17,10,14],0,1),([2,8,11,4,16,13,18,3,1,4],1,1),([2,8,11,4,16,13,18,7,11,4],0,1),([2,8,11,4,16,13,18,7,11,9],0,1),([2,8,11,4,16,18,3,13,10,14],0,1),([2,8,11,4,16,18,3,18,0,9],1,1),([2,8,11,4,16,18,3,18,0,14],1,1),([2,8,11,4,16,18,8,3,11,4],0,1),([2,8,11,4,16,18,8,3,11,9],0,1),([2,8,11,4,16,18,8,8,1,4],1,1),([2,8,15,10,1,14,3,13,10,14],0,1),([2,8,15,10,1,14,3,18,0,9],1,1),([2,8,15,10,1,14,3,18,0,14],1,1),([2,8,15,10,1,14,8,3,11,4],0,1),([2,8,15,10,1,14,8,3,11,9],0,1),([2,8,15,10,1,14,8,8,1,4],1,1),([2,8,15,10,1,18,13,13,0,9],1,1),([2,8,15,10,1,18,13,13,0,14],1,1),([2,8,15,10,1,18,13,17,10,14],0,1),([2,8,15,10,1,18,18,3,1,4],1,1),([2,8,15,10,1,18,18,7,11,4],0,1),([2,8,15,10,1,18,18,7,11,9],0,1),([2,8,15,10,6,4,4,3,11,4],0,1),([2,8,15,10,6,4,4,3,11,9],0,1),([2,8,15,10,6,4,4,8,1,4],1,1),([2,8,15,10,6,4,8,13,10,14],0,1),([2,8,15,10,6,4,8,18,0,9],1,1),([2,8,15,10,6,4,8,18,0,14],1,1),([2,8,15,10,6,8,14,3,1,4],1,1),([2,8,15,10,6,8,14,7,11,4],0,1),([2,8,15,10,6,8,14,7,11,9],0,1),([2,8,15,10,6,8,18,13,0,9],1,1),([2,8,15,10,6,8,18,13,0,14],1,1),([2,8,15,10,6,8,18,17,10,14],0,1),([2,8,15,14,11,13,13,13,0,9],1,1),([2,8,15,14,11,13,13,13,0,14],1,1),([2,8,15,14,11,13,13,17,10,14],0,1),([2,8,15,14,11,13,18,3,1,4],1,1),([2,8,15,14,11,13,18,7,11,4],0,1),([2,8,15,14,11,13,18,7,11,9],0,1),([2,8,15,14,11,18,3,13,10,14],0,1),([2,8,15,14,11,18,3,18,0,9],1,1),([2,8,15,14,11,18,3,18,0,14],1,1),([2,8,15,14,11,18,8,3,11,4],0,1),([2,8,15,14,11,18,8,3,11,9],0,1),([2,8,15,14,11,18,8,8,1,4],1,1),([2,8,15,14,16,3,14,3,1,4],1,1),([2,8,15,14,16,3,14,7,11,4],0,1),([2,8,15,14,16,3,14,7,11,9],0,1),([2,8,15,14,16,3,18,13,0,9],1,1),([2,8,15,14,16,3,18,13,0,14],1,1),([2,8,15,14,16,3,18,17,10,14],0,1),([2,8,15,14,16,8,4,3,11,4],0,1),([2,8,15,14,16,8,4,3,11,9],0,1),([2,8,15,14,16,8,4,8,1,4],1,1),([2,8,15,14,16,8,8,13,10,14],0,1),([2,8,15,14,16,8,8,18,0,9],1,1),([2,8,15,14,16,8,8,18,0,14],1,1)]

theorem saved_node_50754 :
    PlainNodeCoverage [11,12,10,3,5,12,16,15,9,12] [2] 0 0 0 0 7 saved_rows_50754 := by
  have hChildren : ∀ e, e∈[(2,0,0),(2,0,1)] →
      PrefixTransitionCover [12,10,3,5,12,16,15,9,12] [2] 0 0
        (fun result => result∈saved_rows_50754) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50738 := saved_node_50738 child hChild
      have hLift : ((saved_rows_50738).map (prependEndpoint 2)).all
          (fun result => decide (result∈saved_rows_50754))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 2 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50753 := saved_node_50753 child hChild
      have hLift : ((saved_rows_50753).map (prependEndpoint 2)).all
          (fun result => decide (result∈saved_rows_50754))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 2 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 11 [12,10,3,5,12,16,15,9,12] [2] 0 0 0 0 7
    [(2,0,0),(2,0,1)] (fun result => result∈saved_rows_50754)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_050 hChildren result hResult

def saved_rows_50755 : List EndpointRow := []

theorem saved_node_50755 :
    PlainNodeCoverage [11,12,10,3,5,12,16,15,9,12] [2] 0 0 0 1 8 saved_rows_50755 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [12,10,3,5,12,16,15,9,12] [2] 0 0
        (fun result => result∈saved_rows_50755) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 11 [12,10,3,5,12,16,15,9,12] [2] 0 0 0 1 8
    [] (fun result => result∈saved_rows_50755)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_051 hChildren result hResult

def saved_rows_50756 : List EndpointRow := []

theorem saved_node_50756 :
    PlainNodeCoverage [11,12,10,3,5,12,16,15,9,12] [6] 0 0 0 0 7 saved_rows_50756 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [12,10,3,5,12,16,15,9,12] [6] 0 0
        (fun result => result∈saved_rows_50756) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 11 [12,10,3,5,12,16,15,9,12] [6] 0 0 0 0 7
    [] (fun result => result∈saved_rows_50756)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_052 hChildren result hResult

def saved_rows_50771 : List EndpointRow := [([6,14,0,10,11,13,13,13,0,9],1,1),([6,14,0,10,11,13,13,13,0,14],1,1),([6,14,0,10,11,13,13,17,10,14],0,1),([6,14,0,10,11,13,18,3,1,4],1,1),([6,14,0,10,11,13,18,7,11,4],0,1),([6,14,0,10,11,13,18,7,11,9],0,1),([6,14,0,10,11,18,3,13,10,14],0,1),([6,14,0,10,11,18,3,18,0,9],1,1),([6,14,0,10,11,18,3,18,0,14],1,1),([6,14,0,10,11,18,8,3,11,4],0,1),([6,14,0,10,11,18,8,3,11,9],0,1),([6,14,0,10,11,18,8,8,1,4],1,1),([6,14,0,10,16,3,14,3,1,4],1,1),([6,14,0,10,16,3,14,7,11,4],0,1),([6,14,0,10,16,3,14,7,11,9],0,1),([6,14,0,10,16,3,18,13,0,9],1,1),([6,14,0,10,16,3,18,13,0,14],1,1),([6,14,0,10,16,3,18,17,10,14],0,1),([6,14,0,10,16,8,4,3,11,4],0,1),([6,14,0,10,16,8,4,3,11,9],0,1),([6,14,0,10,16,8,4,8,1,4],1,1),([6,14,0,10,16,8,8,13,10,14],0,1),([6,14,0,10,16,8,8,18,0,9],1,1),([6,14,0,10,16,8,8,18,0,14],1,1),([6,14,0,15,1,14,3,13,10,14],0,1),([6,14,0,15,1,14,3,18,0,9],1,1),([6,14,0,15,1,14,3,18,0,14],1,1),([6,14,0,15,1,14,8,3,11,4],0,1),([6,14,0,15,1,14,8,3,11,9],0,1),([6,14,0,15,1,14,8,8,1,4],1,1),([6,14,0,15,1,18,13,13,0,9],1,1),([6,14,0,15,1,18,13,13,0,14],1,1),([6,14,0,15,1,18,13,17,10,14],0,1),([6,14,0,15,1,18,18,3,1,4],1,1),([6,14,0,15,1,18,18,7,11,4],0,1),([6,14,0,15,1,18,18,7,11,9],0,1),([6,14,0,15,6,4,4,3,11,4],0,1),([6,14,0,15,6,4,4,3,11,9],0,1),([6,14,0,15,6,4,4,8,1,4],1,1),([6,14,0,15,6,4,8,13,10,14],0,1),([6,14,0,15,6,4,8,18,0,9],1,1),([6,14,0,15,6,4,8,18,0,14],1,1),([6,14,0,15,6,8,14,3,1,4],1,1),([6,14,0,15,6,8,14,7,11,4],0,1),([6,14,0,15,6,8,14,7,11,9],0,1),([6,14,0,15,6,8,18,13,0,9],1,1),([6,14,0,15,6,8,18,13,0,14],1,1),([6,14,0,15,6,8,18,17,10,14],0,1),([6,14,5,0,12,3,14,3,1,4],1,1),([6,14,5,0,12,3,14,7,11,4],0,1),([6,14,5,0,12,3,14,7,11,9],0,1),([6,14,5,0,12,3,18,13,0,9],1,1),([6,14,5,0,12,3,18,13,0,14],1,1),([6,14,5,0,12,3,18,17,10,14],0,1),([6,14,5,0,12,8,4,3,11,4],0,1),([6,14,5,0,12,8,4,3,11,9],0,1),([6,14,5,0,12,8,4,8,1,4],1,1),([6,14,5,0,12,8,8,13,10,14],0,1),([6,14,5,0,12,8,8,18,0,9],1,1),([6,14,5,0,12,8,8,18,0,14],1,1),([6,14,5,0,16,13,13,13,0,9],1,1),([6,14,5,0,16,13,13,13,0,14],1,1),([6,14,5,0,16,13,13,17,10,14],0,1),([6,14,5,0,16,13,18,3,1,4],1,1),([6,14,5,0,16,13,18,7,11,4],0,1),([6,14,5,0,16,13,18,7,11,9],0,1),([6,14,5,0,16,18,3,13,10,14],0,1),([6,14,5,0,16,18,3,18,0,9],1,1),([6,14,5,0,16,18,3,18,0,14],1,1),([6,14,5,0,16,18,8,3,11,4],0,1),([6,14,5,0,16,18,8,3,11,9],0,1),([6,14,5,0,16,18,8,8,1,4],1,1),([6,14,5,5,2,4,4,3,11,4],0,1),([6,14,5,5,2,4,4,3,11,9],0,1),([6,14,5,5,2,4,4,8,1,4],1,1),([6,14,5,5,2,4,8,13,10,14],0,1),([6,14,5,5,2,4,8,18,0,9],1,1),([6,14,5,5,2,4,8,18,0,14],1,1),([6,14,5,5,2,8,14,3,1,4],1,1),([6,14,5,5,2,8,14,7,11,4],0,1),([6,14,5,5,2,8,14,7,11,9],0,1),([6,14,5,5,2,8,18,13,0,9],1,1),([6,14,5,5,2,8,18,13,0,14],1,1),([6,14,5,5,2,8,18,17,10,14],0,1),([6,14,5,5,6,14,3,13,10,14],0,1),([6,14,5,5,6,14,3,18,0,9],1,1),([6,14,5,5,6,14,3,18,0,14],1,1),([6,14,5,5,6,14,8,3,11,4],0,1),([6,14,5,5,6,14,8,3,11,9],0,1),([6,14,5,5,6,14,8,8,1,4],1,1),([6,14,5,5,6,18,13,13,0,9],1,1),([6,14,5,5,6,18,13,13,0,14],1,1),([6,14,5,5,6,18,13,17,10,14],0,1),([6,14,5,5,6,18,18,3,1,4],1,1),([6,14,5,5,6,18,18,7,11,4],0,1),([6,14,5,5,6,18,18,7,11,9],0,1),([6,18,10,10,1,14,3,13,10,14],0,1),([6,18,10,10,1,14,3,18,0,9],1,1),([6,18,10,10,1,14,3,18,0,14],1,1),([6,18,10,10,1,14,8,3,11,4],0,1),([6,18,10,10,1,14,8,3,11,9],0,1),([6,18,10,10,1,14,8,8,1,4],1,1),([6,18,10,10,1,18,13,13,0,9],1,1),([6,18,10,10,1,18,13,13,0,14],1,1),([6,18,10,10,1,18,13,17,10,14],0,1),([6,18,10,10,1,18,18,3,1,4],1,1),([6,18,10,10,1,18,18,7,11,4],0,1),([6,18,10,10,1,18,18,7,11,9],0,1),([6,18,10,10,6,4,4,3,11,4],0,1),([6,18,10,10,6,4,4,3,11,9],0,1),([6,18,10,10,6,4,4,8,1,4],1,1),([6,18,10,10,6,4,8,13,10,14],0,1),([6,18,10,10,6,4,8,18,0,9],1,1),([6,18,10,10,6,4,8,18,0,14],1,1),([6,18,10,10,6,8,14,3,1,4],1,1),([6,18,10,10,6,8,14,7,11,4],0,1),([6,18,10,10,6,8,14,7,11,9],0,1),([6,18,10,10,6,8,18,13,0,9],1,1),([6,18,10,10,6,8,18,13,0,14],1,1),([6,18,10,10,6,8,18,17,10,14],0,1),([6,18,10,14,11,13,13,13,0,9],1,1),([6,18,10,14,11,13,13,13,0,14],1,1),([6,18,10,14,11,13,13,17,10,14],0,1),([6,18,10,14,11,13,18,3,1,4],1,1),([6,18,10,14,11,13,18,7,11,4],0,1),([6,18,10,14,11,13,18,7,11,9],0,1),([6,18,10,14,11,18,3,13,10,14],0,1),([6,18,10,14,11,18,3,18,0,9],1,1),([6,18,10,14,11,18,3,18,0,14],1,1),([6,18,10,14,11,18,8,3,11,4],0,1),([6,18,10,14,11,18,8,3,11,9],0,1),([6,18,10,14,11,18,8,8,1,4],1,1),([6,18,10,14,16,3,14,3,1,4],1,1),([6,18,10,14,16,3,14,7,11,4],0,1),([6,18,10,14,16,3,14,7,11,9],0,1),([6,18,10,14,16,3,18,13,0,9],1,1),([6,18,10,14,16,3,18,13,0,14],1,1),([6,18,10,14,16,3,18,17,10,14],0,1),([6,18,10,14,16,8,4,3,11,4],0,1),([6,18,10,14,16,8,4,3,11,9],0,1),([6,18,10,14,16,8,4,8,1,4],1,1),([6,18,10,14,16,8,8,13,10,14],0,1),([6,18,10,14,16,8,8,18,0,9],1,1),([6,18,10,14,16,8,8,18,0,14],1,1),([6,18,15,0,2,4,4,3,11,4],0,1),([6,18,15,0,2,4,4,3,11,9],0,1),([6,18,15,0,2,4,4,8,1,4],1,1),([6,18,15,0,2,4,8,13,10,14],0,1),([6,18,15,0,2,4,8,18,0,9],1,1),([6,18,15,0,2,4,8,18,0,14],1,1),([6,18,15,0,2,8,14,3,1,4],1,1),([6,18,15,0,2,8,14,7,11,4],0,1),([6,18,15,0,2,8,14,7,11,9],0,1),([6,18,15,0,2,8,18,13,0,9],1,1),([6,18,15,0,2,8,18,13,0,14],1,1),([6,18,15,0,2,8,18,17,10,14],0,1),([6,18,15,0,6,14,3,13,10,14],0,1),([6,18,15,0,6,14,3,18,0,9],1,1),([6,18,15,0,6,14,3,18,0,14],1,1),([6,18,15,0,6,14,8,3,11,4],0,1),([6,18,15,0,6,14,8,3,11,9],0,1),([6,18,15,0,6,14,8,8,1,4],1,1),([6,18,15,0,6,18,13,13,0,9],1,1),([6,18,15,0,6,18,13,13,0,14],1,1),([6,18,15,0,6,18,13,17,10,14],0,1),([6,18,15,0,6,18,18,3,1,4],1,1),([6,18,15,0,6,18,18,7,11,4],0,1),([6,18,15,0,6,18,18,7,11,9],0,1),([6,18,15,4,12,3,14,3,1,4],1,1),([6,18,15,4,12,3,14,7,11,4],0,1),([6,18,15,4,12,3,14,7,11,9],0,1),([6,18,15,4,12,3,18,13,0,9],1,1),([6,18,15,4,12,3,18,13,0,14],1,1),([6,18,15,4,12,3,18,17,10,14],0,1),([6,18,15,4,12,8,4,3,11,4],0,1),([6,18,15,4,12,8,4,3,11,9],0,1),([6,18,15,4,12,8,4,8,1,4],1,1),([6,18,15,4,12,8,8,13,10,14],0,1),([6,18,15,4,12,8,8,18,0,9],1,1),([6,18,15,4,12,8,8,18,0,14],1,1),([6,18,15,4,16,13,13,13,0,9],1,1),([6,18,15,4,16,13,13,13,0,14],1,1),([6,18,15,4,16,13,13,17,10,14],0,1),([6,18,15,4,16,13,18,3,1,4],1,1),([6,18,15,4,16,13,18,7,11,4],0,1),([6,18,15,4,16,13,18,7,11,9],0,1),([6,18,15,4,16,18,3,13,10,14],0,1),([6,18,15,4,16,18,3,18,0,9],1,1),([6,18,15,4,16,18,3,18,0,14],1,1),([6,18,15,4,16,18,8,3,11,4],0,1),([6,18,15,4,16,18,8,3,11,9],0,1),([6,18,15,4,16,18,8,8,1,4],1,1)]

theorem saved_node_50771 :
    PlainNodeCoverage [11,12,10,3,5,12,16,15,9,12] [6] 0 0 0 1 8 saved_rows_50771 := by
  have hChildren : ∀ e, e∈[(6,1,0),(6,1,1)] →
      PrefixTransitionCover [12,10,3,5,12,16,15,9,12] [6] 0 0
        (fun result => result∈saved_rows_50771) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_50763 := saved_node_50763 child hChild
      have hLift : ((saved_rows_50763).map (prependEndpoint 6)).all
          (fun result => decide (result∈saved_rows_50771))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 6 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_50770 := saved_node_50770 child hChild
      have hLift : ((saved_rows_50770).map (prependEndpoint 6)).all
          (fun result => decide (result∈saved_rows_50771))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 6 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 11 [12,10,3,5,12,16,15,9,12] [6] 0 0 0 1 8
    [(6,1,0),(6,1,1)] (fun result => result∈saved_rows_50771)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_059 hChildren result hResult

def savedB : List Nat := [12,10,3,5,12,16,15,9,12]

def savedTarget : List Nat := 11::savedB

def savedTwoRows : List EndpointRow := [([2,4,1,0,12,3,14,3,1,4],1,1),([2,4,1,0,12,3,14,7,11,4],0,1),([2,4,1,0,12,3,14,7,11,9],0,1),([2,4,1,0,12,3,18,13,0,9],1,1),([2,4,1,0,12,3,18,13,0,14],1,1),([2,4,1,0,12,3,18,17,10,14],0,1),([2,4,1,0,12,8,4,3,11,4],0,1),([2,4,1,0,12,8,4,3,11,9],0,1),([2,4,1,0,12,8,4,8,1,4],1,1),([2,4,1,0,12,8,8,13,10,14],0,1),([2,4,1,0,12,8,8,18,0,9],1,1),([2,4,1,0,12,8,8,18,0,14],1,1),([2,4,1,0,16,13,13,13,0,9],1,1),([2,4,1,0,16,13,13,13,0,14],1,1),([2,4,1,0,16,13,13,17,10,14],0,1),([2,4,1,0,16,13,18,3,1,4],1,1),([2,4,1,0,16,13,18,7,11,4],0,1),([2,4,1,0,16,13,18,7,11,9],0,1),([2,4,1,0,16,18,3,13,10,14],0,1),([2,4,1,0,16,18,3,18,0,9],1,1),([2,4,1,0,16,18,3,18,0,14],1,1),([2,4,1,0,16,18,8,3,11,4],0,1),([2,4,1,0,16,18,8,3,11,9],0,1),([2,4,1,0,16,18,8,8,1,4],1,1),([2,4,1,5,2,4,4,3,11,4],0,1),([2,4,1,5,2,4,4,3,11,9],0,1),([2,4,1,5,2,4,4,8,1,4],1,1),([2,4,1,5,2,4,8,13,10,14],0,1),([2,4,1,5,2,4,8,18,0,9],1,1),([2,4,1,5,2,4,8,18,0,14],1,1),([2,4,1,5,2,8,14,3,1,4],1,1),([2,4,1,5,2,8,14,7,11,4],0,1),([2,4,1,5,2,8,14,7,11,9],0,1),([2,4,1,5,2,8,18,13,0,9],1,1),([2,4,1,5,2,8,18,13,0,14],1,1),([2,4,1,5,2,8,18,17,10,14],0,1),([2,4,1,5,6,14,3,13,10,14],0,1),([2,4,1,5,6,14,3,18,0,9],1,1),([2,4,1,5,6,14,3,18,0,14],1,1),([2,4,1,5,6,14,8,3,11,4],0,1),([2,4,1,5,6,14,8,3,11,9],0,1),([2,4,1,5,6,14,8,8,1,4],1,1),([2,4,1,5,6,18,13,13,0,9],1,1),([2,4,1,5,6,18,13,13,0,14],1,1),([2,4,1,5,6,18,13,17,10,14],0,1),([2,4,1,5,6,18,18,3,1,4],1,1),([2,4,1,5,6,18,18,7,11,4],0,1),([2,4,1,5,6,18,18,7,11,9],0,1),([2,4,5,10,11,13,13,13,0,9],1,1),([2,4,5,10,11,13,13,13,0,14],1,1),([2,4,5,10,11,13,13,17,10,14],0,1),([2,4,5,10,11,13,18,3,1,4],1,1),([2,4,5,10,11,13,18,7,11,4],0,1),([2,4,5,10,11,13,18,7,11,9],0,1),([2,4,5,10,11,18,3,13,10,14],0,1),([2,4,5,10,11,18,3,18,0,9],1,1),([2,4,5,10,11,18,3,18,0,14],1,1),([2,4,5,10,11,18,8,3,11,4],0,1),([2,4,5,10,11,18,8,3,11,9],0,1),([2,4,5,10,11,18,8,8,1,4],1,1),([2,4,5,10,16,3,14,3,1,4],1,1),([2,4,5,10,16,3,14,7,11,4],0,1),([2,4,5,10,16,3,14,7,11,9],0,1),([2,4,5,10,16,3,18,13,0,9],1,1),([2,4,5,10,16,3,18,13,0,14],1,1),([2,4,5,10,16,3,18,17,10,14],0,1),([2,4,5,10,16,8,4,3,11,4],0,1),([2,4,5,10,16,8,4,3,11,9],0,1),([2,4,5,10,16,8,4,8,1,4],1,1),([2,4,5,10,16,8,8,13,10,14],0,1),([2,4,5,10,16,8,8,18,0,9],1,1),([2,4,5,10,16,8,8,18,0,14],1,1),([2,4,5,15,1,14,3,13,10,14],0,1),([2,4,5,15,1,14,3,18,0,9],1,1),([2,4,5,15,1,14,3,18,0,14],1,1),([2,4,5,15,1,14,8,3,11,4],0,1),([2,4,5,15,1,14,8,3,11,9],0,1),([2,4,5,15,1,14,8,8,1,4],1,1),([2,4,5,15,1,18,13,13,0,9],1,1),([2,4,5,15,1,18,13,13,0,14],1,1),([2,4,5,15,1,18,13,17,10,14],0,1),([2,4,5,15,1,18,18,3,1,4],1,1),([2,4,5,15,1,18,18,7,11,4],0,1),([2,4,5,15,1,18,18,7,11,9],0,1),([2,4,5,15,6,4,4,3,11,4],0,1),([2,4,5,15,6,4,4,3,11,9],0,1),([2,4,5,15,6,4,4,8,1,4],1,1),([2,4,5,15,6,4,8,13,10,14],0,1),([2,4,5,15,6,4,8,18,0,9],1,1),([2,4,5,15,6,4,8,18,0,14],1,1),([2,4,5,15,6,8,14,3,1,4],1,1),([2,4,5,15,6,8,14,7,11,4],0,1),([2,4,5,15,6,8,14,7,11,9],0,1),([2,4,5,15,6,8,18,13,0,9],1,1),([2,4,5,15,6,8,18,13,0,14],1,1),([2,4,5,15,6,8,18,17,10,14],0,1),([2,8,11,0,2,4,4,3,11,4],0,1),([2,8,11,0,2,4,4,3,11,9],0,1),([2,8,11,0,2,4,4,8,1,4],1,1),([2,8,11,0,2,4,8,13,10,14],0,1),([2,8,11,0,2,4,8,18,0,9],1,1),([2,8,11,0,2,4,8,18,0,14],1,1),([2,8,11,0,2,8,14,3,1,4],1,1),([2,8,11,0,2,8,14,7,11,4],0,1),([2,8,11,0,2,8,14,7,11,9],0,1),([2,8,11,0,2,8,18,13,0,9],1,1),([2,8,11,0,2,8,18,13,0,14],1,1),([2,8,11,0,2,8,18,17,10,14],0,1),([2,8,11,0,6,14,3,13,10,14],0,1),([2,8,11,0,6,14,3,18,0,9],1,1),([2,8,11,0,6,14,3,18,0,14],1,1),([2,8,11,0,6,14,8,3,11,4],0,1),([2,8,11,0,6,14,8,3,11,9],0,1),([2,8,11,0,6,14,8,8,1,4],1,1),([2,8,11,0,6,18,13,13,0,9],1,1),([2,8,11,0,6,18,13,13,0,14],1,1),([2,8,11,0,6,18,13,17,10,14],0,1),([2,8,11,0,6,18,18,3,1,4],1,1),([2,8,11,0,6,18,18,7,11,4],0,1),([2,8,11,0,6,18,18,7,11,9],0,1),([2,8,11,4,12,3,14,3,1,4],1,1),([2,8,11,4,12,3,14,7,11,4],0,1),([2,8,11,4,12,3,14,7,11,9],0,1),([2,8,11,4,12,3,18,13,0,9],1,1),([2,8,11,4,12,3,18,13,0,14],1,1),([2,8,11,4,12,3,18,17,10,14],0,1),([2,8,11,4,12,8,4,3,11,4],0,1),([2,8,11,4,12,8,4,3,11,9],0,1),([2,8,11,4,12,8,4,8,1,4],1,1),([2,8,11,4,12,8,8,13,10,14],0,1),([2,8,11,4,12,8,8,18,0,9],1,1),([2,8,11,4,12,8,8,18,0,14],1,1),([2,8,11,4,16,13,13,13,0,9],1,1),([2,8,11,4,16,13,13,13,0,14],1,1),([2,8,11,4,16,13,13,17,10,14],0,1),([2,8,11,4,16,13,18,3,1,4],1,1),([2,8,11,4,16,13,18,7,11,4],0,1),([2,8,11,4,16,13,18,7,11,9],0,1),([2,8,11,4,16,18,3,13,10,14],0,1),([2,8,11,4,16,18,3,18,0,9],1,1),([2,8,11,4,16,18,3,18,0,14],1,1),([2,8,11,4,16,18,8,3,11,4],0,1),([2,8,11,4,16,18,8,3,11,9],0,1),([2,8,11,4,16,18,8,8,1,4],1,1),([2,8,15,10,1,14,3,13,10,14],0,1),([2,8,15,10,1,14,3,18,0,9],1,1),([2,8,15,10,1,14,3,18,0,14],1,1),([2,8,15,10,1,14,8,3,11,4],0,1),([2,8,15,10,1,14,8,3,11,9],0,1),([2,8,15,10,1,14,8,8,1,4],1,1),([2,8,15,10,1,18,13,13,0,9],1,1),([2,8,15,10,1,18,13,13,0,14],1,1),([2,8,15,10,1,18,13,17,10,14],0,1),([2,8,15,10,1,18,18,3,1,4],1,1),([2,8,15,10,1,18,18,7,11,4],0,1),([2,8,15,10,1,18,18,7,11,9],0,1),([2,8,15,10,6,4,4,3,11,4],0,1),([2,8,15,10,6,4,4,3,11,9],0,1),([2,8,15,10,6,4,4,8,1,4],1,1),([2,8,15,10,6,4,8,13,10,14],0,1),([2,8,15,10,6,4,8,18,0,9],1,1),([2,8,15,10,6,4,8,18,0,14],1,1),([2,8,15,10,6,8,14,3,1,4],1,1),([2,8,15,10,6,8,14,7,11,4],0,1),([2,8,15,10,6,8,14,7,11,9],0,1),([2,8,15,10,6,8,18,13,0,9],1,1),([2,8,15,10,6,8,18,13,0,14],1,1),([2,8,15,10,6,8,18,17,10,14],0,1),([2,8,15,14,11,13,13,13,0,9],1,1),([2,8,15,14,11,13,13,13,0,14],1,1),([2,8,15,14,11,13,13,17,10,14],0,1),([2,8,15,14,11,13,18,3,1,4],1,1),([2,8,15,14,11,13,18,7,11,4],0,1),([2,8,15,14,11,13,18,7,11,9],0,1),([2,8,15,14,11,18,3,13,10,14],0,1),([2,8,15,14,11,18,3,18,0,9],1,1),([2,8,15,14,11,18,3,18,0,14],1,1),([2,8,15,14,11,18,8,3,11,4],0,1),([2,8,15,14,11,18,8,3,11,9],0,1),([2,8,15,14,11,18,8,8,1,4],1,1),([2,8,15,14,16,3,14,3,1,4],1,1),([2,8,15,14,16,3,14,7,11,4],0,1),([2,8,15,14,16,3,14,7,11,9],0,1),([2,8,15,14,16,3,18,13,0,9],1,1),([2,8,15,14,16,3,18,13,0,14],1,1),([2,8,15,14,16,3,18,17,10,14],0,1),([2,8,15,14,16,8,4,3,11,4],0,1),([2,8,15,14,16,8,4,3,11,9],0,1),([2,8,15,14,16,8,4,8,1,4],1,1),([2,8,15,14,16,8,8,13,10,14],0,1),([2,8,15,14,16,8,8,18,0,9],1,1),([2,8,15,14,16,8,8,18,0,14],1,1)]

def savedSixRows : List EndpointRow := [([6,14,0,10,11,13,13,13,0,9],1,1),([6,14,0,10,11,13,13,13,0,14],1,1),([6,14,0,10,11,13,13,17,10,14],0,1),([6,14,0,10,11,13,18,3,1,4],1,1),([6,14,0,10,11,13,18,7,11,4],0,1),([6,14,0,10,11,13,18,7,11,9],0,1),([6,14,0,10,11,18,3,13,10,14],0,1),([6,14,0,10,11,18,3,18,0,9],1,1),([6,14,0,10,11,18,3,18,0,14],1,1),([6,14,0,10,11,18,8,3,11,4],0,1),([6,14,0,10,11,18,8,3,11,9],0,1),([6,14,0,10,11,18,8,8,1,4],1,1),([6,14,0,10,16,3,14,3,1,4],1,1),([6,14,0,10,16,3,14,7,11,4],0,1),([6,14,0,10,16,3,14,7,11,9],0,1),([6,14,0,10,16,3,18,13,0,9],1,1),([6,14,0,10,16,3,18,13,0,14],1,1),([6,14,0,10,16,3,18,17,10,14],0,1),([6,14,0,10,16,8,4,3,11,4],0,1),([6,14,0,10,16,8,4,3,11,9],0,1),([6,14,0,10,16,8,4,8,1,4],1,1),([6,14,0,10,16,8,8,13,10,14],0,1),([6,14,0,10,16,8,8,18,0,9],1,1),([6,14,0,10,16,8,8,18,0,14],1,1),([6,14,0,15,1,14,3,13,10,14],0,1),([6,14,0,15,1,14,3,18,0,9],1,1),([6,14,0,15,1,14,3,18,0,14],1,1),([6,14,0,15,1,14,8,3,11,4],0,1),([6,14,0,15,1,14,8,3,11,9],0,1),([6,14,0,15,1,14,8,8,1,4],1,1),([6,14,0,15,1,18,13,13,0,9],1,1),([6,14,0,15,1,18,13,13,0,14],1,1),([6,14,0,15,1,18,13,17,10,14],0,1),([6,14,0,15,1,18,18,3,1,4],1,1),([6,14,0,15,1,18,18,7,11,4],0,1),([6,14,0,15,1,18,18,7,11,9],0,1),([6,14,0,15,6,4,4,3,11,4],0,1),([6,14,0,15,6,4,4,3,11,9],0,1),([6,14,0,15,6,4,4,8,1,4],1,1),([6,14,0,15,6,4,8,13,10,14],0,1),([6,14,0,15,6,4,8,18,0,9],1,1),([6,14,0,15,6,4,8,18,0,14],1,1),([6,14,0,15,6,8,14,3,1,4],1,1),([6,14,0,15,6,8,14,7,11,4],0,1),([6,14,0,15,6,8,14,7,11,9],0,1),([6,14,0,15,6,8,18,13,0,9],1,1),([6,14,0,15,6,8,18,13,0,14],1,1),([6,14,0,15,6,8,18,17,10,14],0,1),([6,14,5,0,12,3,14,3,1,4],1,1),([6,14,5,0,12,3,14,7,11,4],0,1),([6,14,5,0,12,3,14,7,11,9],0,1),([6,14,5,0,12,3,18,13,0,9],1,1),([6,14,5,0,12,3,18,13,0,14],1,1),([6,14,5,0,12,3,18,17,10,14],0,1),([6,14,5,0,12,8,4,3,11,4],0,1),([6,14,5,0,12,8,4,3,11,9],0,1),([6,14,5,0,12,8,4,8,1,4],1,1),([6,14,5,0,12,8,8,13,10,14],0,1),([6,14,5,0,12,8,8,18,0,9],1,1),([6,14,5,0,12,8,8,18,0,14],1,1),([6,14,5,0,16,13,13,13,0,9],1,1),([6,14,5,0,16,13,13,13,0,14],1,1),([6,14,5,0,16,13,13,17,10,14],0,1),([6,14,5,0,16,13,18,3,1,4],1,1),([6,14,5,0,16,13,18,7,11,4],0,1),([6,14,5,0,16,13,18,7,11,9],0,1),([6,14,5,0,16,18,3,13,10,14],0,1),([6,14,5,0,16,18,3,18,0,9],1,1),([6,14,5,0,16,18,3,18,0,14],1,1),([6,14,5,0,16,18,8,3,11,4],0,1),([6,14,5,0,16,18,8,3,11,9],0,1),([6,14,5,0,16,18,8,8,1,4],1,1),([6,14,5,5,2,4,4,3,11,4],0,1),([6,14,5,5,2,4,4,3,11,9],0,1),([6,14,5,5,2,4,4,8,1,4],1,1),([6,14,5,5,2,4,8,13,10,14],0,1),([6,14,5,5,2,4,8,18,0,9],1,1),([6,14,5,5,2,4,8,18,0,14],1,1),([6,14,5,5,2,8,14,3,1,4],1,1),([6,14,5,5,2,8,14,7,11,4],0,1),([6,14,5,5,2,8,14,7,11,9],0,1),([6,14,5,5,2,8,18,13,0,9],1,1),([6,14,5,5,2,8,18,13,0,14],1,1),([6,14,5,5,2,8,18,17,10,14],0,1),([6,14,5,5,6,14,3,13,10,14],0,1),([6,14,5,5,6,14,3,18,0,9],1,1),([6,14,5,5,6,14,3,18,0,14],1,1),([6,14,5,5,6,14,8,3,11,4],0,1),([6,14,5,5,6,14,8,3,11,9],0,1),([6,14,5,5,6,14,8,8,1,4],1,1),([6,14,5,5,6,18,13,13,0,9],1,1),([6,14,5,5,6,18,13,13,0,14],1,1),([6,14,5,5,6,18,13,17,10,14],0,1),([6,14,5,5,6,18,18,3,1,4],1,1),([6,14,5,5,6,18,18,7,11,4],0,1),([6,14,5,5,6,18,18,7,11,9],0,1),([6,18,10,10,1,14,3,13,10,14],0,1),([6,18,10,10,1,14,3,18,0,9],1,1),([6,18,10,10,1,14,3,18,0,14],1,1),([6,18,10,10,1,14,8,3,11,4],0,1),([6,18,10,10,1,14,8,3,11,9],0,1),([6,18,10,10,1,14,8,8,1,4],1,1),([6,18,10,10,1,18,13,13,0,9],1,1),([6,18,10,10,1,18,13,13,0,14],1,1),([6,18,10,10,1,18,13,17,10,14],0,1),([6,18,10,10,1,18,18,3,1,4],1,1),([6,18,10,10,1,18,18,7,11,4],0,1),([6,18,10,10,1,18,18,7,11,9],0,1),([6,18,10,10,6,4,4,3,11,4],0,1),([6,18,10,10,6,4,4,3,11,9],0,1),([6,18,10,10,6,4,4,8,1,4],1,1),([6,18,10,10,6,4,8,13,10,14],0,1),([6,18,10,10,6,4,8,18,0,9],1,1),([6,18,10,10,6,4,8,18,0,14],1,1),([6,18,10,10,6,8,14,3,1,4],1,1),([6,18,10,10,6,8,14,7,11,4],0,1),([6,18,10,10,6,8,14,7,11,9],0,1),([6,18,10,10,6,8,18,13,0,9],1,1),([6,18,10,10,6,8,18,13,0,14],1,1),([6,18,10,10,6,8,18,17,10,14],0,1),([6,18,10,14,11,13,13,13,0,9],1,1),([6,18,10,14,11,13,13,13,0,14],1,1),([6,18,10,14,11,13,13,17,10,14],0,1),([6,18,10,14,11,13,18,3,1,4],1,1),([6,18,10,14,11,13,18,7,11,4],0,1),([6,18,10,14,11,13,18,7,11,9],0,1),([6,18,10,14,11,18,3,13,10,14],0,1),([6,18,10,14,11,18,3,18,0,9],1,1),([6,18,10,14,11,18,3,18,0,14],1,1),([6,18,10,14,11,18,8,3,11,4],0,1),([6,18,10,14,11,18,8,3,11,9],0,1),([6,18,10,14,11,18,8,8,1,4],1,1),([6,18,10,14,16,3,14,3,1,4],1,1),([6,18,10,14,16,3,14,7,11,4],0,1),([6,18,10,14,16,3,14,7,11,9],0,1),([6,18,10,14,16,3,18,13,0,9],1,1),([6,18,10,14,16,3,18,13,0,14],1,1),([6,18,10,14,16,3,18,17,10,14],0,1),([6,18,10,14,16,8,4,3,11,4],0,1),([6,18,10,14,16,8,4,3,11,9],0,1),([6,18,10,14,16,8,4,8,1,4],1,1),([6,18,10,14,16,8,8,13,10,14],0,1),([6,18,10,14,16,8,8,18,0,9],1,1),([6,18,10,14,16,8,8,18,0,14],1,1),([6,18,15,0,2,4,4,3,11,4],0,1),([6,18,15,0,2,4,4,3,11,9],0,1),([6,18,15,0,2,4,4,8,1,4],1,1),([6,18,15,0,2,4,8,13,10,14],0,1),([6,18,15,0,2,4,8,18,0,9],1,1),([6,18,15,0,2,4,8,18,0,14],1,1),([6,18,15,0,2,8,14,3,1,4],1,1),([6,18,15,0,2,8,14,7,11,4],0,1),([6,18,15,0,2,8,14,7,11,9],0,1),([6,18,15,0,2,8,18,13,0,9],1,1),([6,18,15,0,2,8,18,13,0,14],1,1),([6,18,15,0,2,8,18,17,10,14],0,1),([6,18,15,0,6,14,3,13,10,14],0,1),([6,18,15,0,6,14,3,18,0,9],1,1),([6,18,15,0,6,14,3,18,0,14],1,1),([6,18,15,0,6,14,8,3,11,4],0,1),([6,18,15,0,6,14,8,3,11,9],0,1),([6,18,15,0,6,14,8,8,1,4],1,1),([6,18,15,0,6,18,13,13,0,9],1,1),([6,18,15,0,6,18,13,13,0,14],1,1),([6,18,15,0,6,18,13,17,10,14],0,1),([6,18,15,0,6,18,18,3,1,4],1,1),([6,18,15,0,6,18,18,7,11,4],0,1),([6,18,15,0,6,18,18,7,11,9],0,1),([6,18,15,4,12,3,14,3,1,4],1,1),([6,18,15,4,12,3,14,7,11,4],0,1),([6,18,15,4,12,3,14,7,11,9],0,1),([6,18,15,4,12,3,18,13,0,9],1,1),([6,18,15,4,12,3,18,13,0,14],1,1),([6,18,15,4,12,3,18,17,10,14],0,1),([6,18,15,4,12,8,4,3,11,4],0,1),([6,18,15,4,12,8,4,3,11,9],0,1),([6,18,15,4,12,8,4,8,1,4],1,1),([6,18,15,4,12,8,8,13,10,14],0,1),([6,18,15,4,12,8,8,18,0,9],1,1),([6,18,15,4,12,8,8,18,0,14],1,1),([6,18,15,4,16,13,13,13,0,9],1,1),([6,18,15,4,16,13,13,13,0,14],1,1),([6,18,15,4,16,13,13,17,10,14],0,1),([6,18,15,4,16,13,18,3,1,4],1,1),([6,18,15,4,16,13,18,7,11,4],0,1),([6,18,15,4,16,13,18,7,11,9],0,1),([6,18,15,4,16,18,3,13,10,14],0,1),([6,18,15,4,16,18,3,18,0,9],1,1),([6,18,15,4,16,18,3,18,0,14],1,1),([6,18,15,4,16,18,8,3,11,4],0,1),([6,18,15,4,16,18,8,3,11,9],0,1),([6,18,15,4,16,18,8,8,1,4],1,1)]

def savedRawRows : List EndpointRow := savedTwoRows++savedSixRows

def savedOutputs : List EndpointRow := [([2,4,5,10,16,8,8,13,10,14],0,1),([2,8,15,10,6,4,8,13,10,14],0,1),([6,14,0,10,16,8,8,13,10,14],0,1)]

theorem saved_two_raw_coverage :
    ∀ result, result∈invWithPorts savedTarget [2] 0 0 7 → result∈savedTwoRows := by
  exact inv_with_ports_cover savedTarget [2] 0 0 7 (fun result => result∈savedTwoRows)
    (by intro result hResult; exact saved_node_50754 result hResult)
    (by
      intro result hResult
      have hEmpty : result∈([] : List EndpointRow) := saved_node_50755 result hResult
      exact False.elim (List.not_mem_nil hEmpty))

theorem saved_six_raw_coverage :
    ∀ result, result∈invWithPorts savedTarget [6] 0 0 7 → result∈savedSixRows := by
  exact inv_with_ports_cover savedTarget [6] 0 0 7 (fun result => result∈savedSixRows)
    (by
      intro result hResult
      have hEmpty : result∈([] : List EndpointRow) := saved_node_50756 result hResult
      exact False.elim (List.not_mem_nil hEmpty))
    (by intro result hResult; exact saved_node_50771 result hResult)

theorem saved_raw_coverage (result : EndpointRow)
    (hResult : result∈invWithPorts savedTarget [2] 0 0 7 ++
      invWithPorts savedTarget [6] 0 0 7) : result∈savedRawRows := by
  rcases List.mem_append.mp hResult with hTwo | hSix
  · exact List.mem_append.mpr (Or.inl (saved_two_raw_coverage result hTwo))
  · exact List.mem_append.mpr (Or.inr (saved_six_raw_coverage result hSix))

theorem saved_terminal_filter :
    savedRawRows.filter (fun result => terminal16ExactPrefixPossible result.1 2 result.2.1)=savedOutputs := by
  decide +kernel

theorem saved_query537_coverage (result : EndpointRow)
    (hResult : result∈invWithPorts savedTarget [2] 0 0 7 ++
      invWithPorts savedTarget [6] 0 0 7)
    (hTerminal : terminal16ExactPrefixPossible result.1 2 result.2.1=true) :
    result∈savedOutputs := by
  have hFiltered : result∈savedRawRows.filter
      (fun entry => terminal16ExactPrefixPossible entry.1 2 entry.2.1) :=
    List.mem_filter.mpr ⟨saved_raw_coverage result hResult,hTerminal⟩
  rw [saved_terminal_filter] at hFiltered
  exact hFiltered


#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_3471
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_3472
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_3488
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_3489
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_12634
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_12635
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_12637
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_12638
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_12644
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_12645
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_12647
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_12648
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_12653
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_12654
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_12660
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_12661
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_12665
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_12666
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50661
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50662
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50658
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50659
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50663
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50664
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50667
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50668
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50670
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50671
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50675
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50676
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50678
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50679
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50682
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50683
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50685
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50686
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50660
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50665
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50669
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50672
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50677
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50680
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50684
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50687
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50691
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50692
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50694
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50695
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50698
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50699
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50701
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50702
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50666
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50673
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50681
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50688
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50693
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50696
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50700
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50703
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50707
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50708
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50710
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50711
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50714
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50715
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50717
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50718
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50674
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50689
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50697
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50704
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50709
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50712
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50716
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50719
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50723
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50724
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50726
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50727
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50730
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50731
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50733
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50734
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50690
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50705
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50713
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50720
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50725
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50728
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50732
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50735
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50739
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50740
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50742
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50743
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50746
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50747
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50749
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50750
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50706
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50721
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50729
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50736
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50741
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50744
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50748
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50751
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50757
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50758
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50760
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50761
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50764
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50765
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50767
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50768
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50722
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50737
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50745
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50752
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50759
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50762
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50766
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50769
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50738
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50753
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50763
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50770
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50754
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50755
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50756
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_50771
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_two_raw_coverage
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_six_raw_coverage
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_raw_coverage
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_terminal_filter
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_query537_coverage
end PhaseThirteenQuery537Coverage
end UniformCapLeftTailDynamics
