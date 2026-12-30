import P196.UniformCapLeftTailDynamics.RootEightCarryAnnotatedFilteredDAGCoverage
import P196.UniformCapLeftTailDynamics.RootEightClosingSavedEndpointRestrictionLocal03
import P196.UniformCapLeftTailDynamics.RootEightClosingSavedPairThirtySevenEndpointOne
import P196.UniformCapLeftTailDynamics.RootEightPhaseElevenQuery1768Cells
import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenQuery2174Cells02
import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenQuery2174Cells03
import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenQuery2475Cells01
import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenQuery2475Cells02
import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenQuery2475Cells03

/-! Complete original saved-node coverage, preserving all root branches, edge order, endpoint pairs and raw alternatives. No inverse is evaluated by a certificate. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open CarryAnnotatedPrefixInverse CarryAnnotatedDAGCoverage
open CarryAnnotatedFilteredDAGCoverage TerminalSixteenExactReversePrefixBounds
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseElevenQuery2819EmptyCoverage

def saved_rows_28641 : List EndpointRow := []

theorem saved_node_28641 :
    PlainNodeCoverage [4,3,14] [] 0 0 0 0 5 saved_rows_28641 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [3,14] [] 0 0
        (fun result => result∈saved_rows_28641) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 4 [3,14] [] 0 0 0 0 5
    [] (fun result => result∈saved_rows_28641)
    UniformCapLeftTailDynamics.Q7Query2475Cells02.cell_086 hChildren result hResult

def saved_rows_28642 : List EndpointRow := []

theorem saved_node_28642 :
    PlainNodeCoverage [4,3,14] [] 0 0 0 1 6 saved_rows_28642 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [3,14] [] 0 0
        (fun result => result∈saved_rows_28642) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 4 [3,14] [] 0 0 0 1 6
    [] (fun result => result∈saved_rows_28642)
    UniformCapLeftTailDynamics.Q7Query2475Cells02.cell_087 hChildren result hResult

def saved_rows_28651 : List EndpointRow := []

theorem saved_node_28651 :
    PlainNodeCoverage [4,3,14] [] 1 0 1 0 5 saved_rows_28651 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [3,14] [] 1 0
        (fun result => result∈saved_rows_28651) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 4 [3,14] [] 1 0 1 0 5
    [] (fun result => result∈saved_rows_28651)
    UniformCapLeftTailDynamics.Q7Query2475Cells02.cell_084 hChildren result hResult

def saved_rows_28652 : List EndpointRow := []

theorem saved_node_28652 :
    PlainNodeCoverage [4,3,14] [] 1 0 1 1 6 saved_rows_28652 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [3,14] [] 1 0
        (fun result => result∈saved_rows_28652) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 4 [3,14] [] 1 0 1 1 6
    [] (fun result => result∈saved_rows_28652)
    UniformCapLeftTailDynamics.Q7Query2475Cells02.cell_085 hChildren result hResult

def saved_rows_28654 : List EndpointRow := []

theorem saved_node_28654 :
    PlainNodeCoverage [4,3,14] [] 1 0 0 0 5 saved_rows_28654 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [3,14] [] 1 0
        (fun result => result∈saved_rows_28654) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 4 [3,14] [] 1 0 0 0 5
    [] (fun result => result∈saved_rows_28654)
    UniformCapLeftTailDynamics.Q7Query2475Cells02.cell_088 hChildren result hResult

def saved_rows_28655 : List EndpointRow := []

theorem saved_node_28655 :
    PlainNodeCoverage [4,3,14] [] 1 0 0 1 6 saved_rows_28655 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [3,14] [] 1 0
        (fun result => result∈saved_rows_28655) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 4 [3,14] [] 1 0 0 1 6
    [] (fun result => result∈saved_rows_28655)
    UniformCapLeftTailDynamics.Q7Query2475Cells02.cell_089 hChildren result hResult

def saved_rows_28665 : List EndpointRow := []

theorem saved_node_28665 :
    PlainNodeCoverage [4,3,14] [] 0 0 1 0 5 saved_rows_28665 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [3,14] [] 0 0
        (fun result => result∈saved_rows_28665) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 4 [3,14] [] 0 0 1 0 5
    [] (fun result => result∈saved_rows_28665)
    UniformCapLeftTailDynamics.Q7Query2475Cells02.cell_082 hChildren result hResult

def saved_rows_28666 : List EndpointRow := []

theorem saved_node_28666 :
    PlainNodeCoverage [4,3,14] [] 0 0 1 1 6 saved_rows_28666 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [3,14] [] 0 0
        (fun result => result∈saved_rows_28666) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 4 [3,14] [] 0 0 1 1 6
    [] (fun result => result∈saved_rows_28666)
    UniformCapLeftTailDynamics.Q7Query2475Cells02.cell_083 hChildren result hResult

def saved_rows_28643 : List EndpointRow := []

theorem saved_node_28643 :
    PlainNodeCoverage [15,4,3,14] [] 1 1 0 0 9 saved_rows_28643 := by
  have hChildren : ∀ e, e∈[(2,0,0),(2,0,1)] →
      PrefixTransitionCover [4,3,14] [] 1 1
        (fun result => result∈saved_rows_28643) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_28641 := saved_node_28641 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_28642 := saved_node_28642 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 15 [4,3,14] [] 1 1 0 0 9
    [(2,0,0),(2,0,1)] (fun result => result∈saved_rows_28643)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0281 hChildren result hResult

def saved_rows_28653 : List EndpointRow := []

theorem saved_node_28653 :
    PlainNodeCoverage [15,4,3,14] [] 0 1 1 0 9 saved_rows_28653 := by
  have hChildren : ∀ e, e∈[(12,1,0),(12,1,1)] →
      PrefixTransitionCover [4,3,14] [] 0 1
        (fun result => result∈saved_rows_28653) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_28651 := saved_node_28651 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_28652 := saved_node_28652 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 15 [4,3,14] [] 0 1 1 0 9
    [(12,1,0),(12,1,1)] (fun result => result∈saved_rows_28653)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0271 hChildren result hResult

def saved_rows_28656 : List EndpointRow := []

theorem saved_node_28656 :
    PlainNodeCoverage [15,4,3,14] [] 1 1 1 0 9 saved_rows_28656 := by
  have hChildren : ∀ e, e∈[(12,0,0),(12,0,1)] →
      PrefixTransitionCover [4,3,14] [] 1 1
        (fun result => result∈saved_rows_28656) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_28654 := saved_node_28654 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_28655 := saved_node_28655 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 15 [4,3,14] [] 1 1 1 0 9
    [(12,0,0),(12,0,1)] (fun result => result∈saved_rows_28656)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0284 hChildren result hResult

def saved_rows_28667 : List EndpointRow := []

theorem saved_node_28667 :
    PlainNodeCoverage [15,4,3,14] [] 0 1 0 0 9 saved_rows_28667 := by
  have hChildren : ∀ e, e∈[(2,1,0),(2,1,1)] →
      PrefixTransitionCover [4,3,14] [] 0 1
        (fun result => result∈saved_rows_28667) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_28665 := saved_node_28665 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_28666 := saved_node_28666 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 15 [4,3,14] [] 0 1 0 0 9
    [(2,1,0),(2,1,1)] (fun result => result∈saved_rows_28667)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0269 hChildren result hResult

def saved_rows_28638 : List EndpointRow := []

theorem saved_node_28638 :
    PlainNodeCoverage [5,15,4,3,14] [] 1 0 0 0 6 saved_rows_28638 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [15,4,3,14] [] 1 0
        (fun result => result∈saved_rows_28638) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,4,3,14] [] 1 0 0 0 6
    [] (fun result => result∈saved_rows_28638)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_003 hChildren result hResult

def saved_rows_28639 : List EndpointRow := []

theorem saved_node_28639 :
    PlainNodeCoverage [5,15,4,3,14] [] 1 0 0 1 7 saved_rows_28639 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [15,4,3,14] [] 1 0
        (fun result => result∈saved_rows_28639) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,4,3,14] [] 1 0 0 1 7
    [] (fun result => result∈saved_rows_28639)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_004 hChildren result hResult

def saved_rows_28644 : List EndpointRow := []

theorem saved_node_28644 :
    PlainNodeCoverage [5,15,4,3,14] [] 1 1 1 0 5 saved_rows_28644 := by
  have hChildren : ∀ e, e∈[(14,0,0)] →
      PrefixTransitionCover [15,4,3,14] [] 1 1
        (fun result => result∈saved_rows_28644) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl
    intro child hChild
    have hMember : child∈saved_rows_28643 := saved_node_28643 child hChild
    exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,4,3,14] [] 1 1 1 0 5
    [(14,0,0)] (fun result => result∈saved_rows_28644)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_008 hChildren result hResult

def saved_rows_28645 : List EndpointRow := []

theorem saved_node_28645 :
    PlainNodeCoverage [5,15,4,3,14] [] 1 1 1 1 6 saved_rows_28645 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [15,4,3,14] [] 1 1
        (fun result => result∈saved_rows_28645) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,4,3,14] [] 1 1 1 1 6
    [] (fun result => result∈saved_rows_28645)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_009 hChildren result hResult

def saved_rows_28648 : List EndpointRow := []

theorem saved_node_28648 :
    PlainNodeCoverage [5,15,4,3,14] [] 0 0 0 0 6 saved_rows_28648 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [15,4,3,14] [] 0 0
        (fun result => result∈saved_rows_28648) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,4,3,14] [] 0 0 0 0 6
    [] (fun result => result∈saved_rows_28648)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_011 hChildren result hResult

def saved_rows_28649 : List EndpointRow := []

theorem saved_node_28649 :
    PlainNodeCoverage [5,15,4,3,14] [] 0 0 0 1 7 saved_rows_28649 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [15,4,3,14] [] 0 0
        (fun result => result∈saved_rows_28649) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,4,3,14] [] 0 0 0 1 7
    [] (fun result => result∈saved_rows_28649)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_012 hChildren result hResult

def saved_rows_28657 : List EndpointRow := []

theorem saved_node_28657 :
    PlainNodeCoverage [5,15,4,3,14] [] 0 1 1 0 5 saved_rows_28657 := by
  have hChildren : ∀ e, e∈[(9,1,0),(14,1,0)] →
      PrefixTransitionCover [15,4,3,14] [] 0 1
        (fun result => result∈saved_rows_28657) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_28653 := saved_node_28653 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_28656 := saved_node_28656 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,4,3,14] [] 0 1 1 0 5
    [(9,1,0),(14,1,0)] (fun result => result∈saved_rows_28657)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_018 hChildren result hResult

def saved_rows_28658 : List EndpointRow := []

theorem saved_node_28658 :
    PlainNodeCoverage [5,15,4,3,14] [] 0 1 1 1 6 saved_rows_28658 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [15,4,3,14] [] 0 1
        (fun result => result∈saved_rows_28658) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,4,3,14] [] 0 1 1 1 6
    [] (fun result => result∈saved_rows_28658)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_019 hChildren result hResult

def saved_rows_28662 : List EndpointRow := []

theorem saved_node_28662 :
    PlainNodeCoverage [5,15,4,3,14] [] 1 0 1 0 6 saved_rows_28662 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [15,4,3,14] [] 1 0
        (fun result => result∈saved_rows_28662) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,4,3,14] [] 1 0 1 0 6
    [] (fun result => result∈saved_rows_28662)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_021 hChildren result hResult

def saved_rows_28663 : List EndpointRow := []

theorem saved_node_28663 :
    PlainNodeCoverage [5,15,4,3,14] [] 1 0 1 1 7 saved_rows_28663 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [15,4,3,14] [] 1 0
        (fun result => result∈saved_rows_28663) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,4,3,14] [] 1 0 1 1 7
    [] (fun result => result∈saved_rows_28663)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_022 hChildren result hResult

def saved_rows_28668 : List EndpointRow := []

theorem saved_node_28668 :
    PlainNodeCoverage [5,15,4,3,14] [] 1 1 0 0 5 saved_rows_28668 := by
  have hChildren : ∀ e, e∈[(4,0,0),(9,0,0)] →
      PrefixTransitionCover [15,4,3,14] [] 1 1
        (fun result => result∈saved_rows_28668) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_28667 := saved_node_28667 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_28643 := saved_node_28643 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,4,3,14] [] 1 1 0 0 5
    [(4,0,0),(9,0,0)] (fun result => result∈saved_rows_28668)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_025 hChildren result hResult

def saved_rows_28669 : List EndpointRow := []

theorem saved_node_28669 :
    PlainNodeCoverage [5,15,4,3,14] [] 1 1 0 1 6 saved_rows_28669 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [15,4,3,14] [] 1 1
        (fun result => result∈saved_rows_28669) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,4,3,14] [] 1 1 0 1 6
    [] (fun result => result∈saved_rows_28669)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_026 hChildren result hResult

def saved_rows_28672 : List EndpointRow := []

theorem saved_node_28672 :
    PlainNodeCoverage [5,15,4,3,14] [] 0 0 1 0 6 saved_rows_28672 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [15,4,3,14] [] 0 0
        (fun result => result∈saved_rows_28672) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,4,3,14] [] 0 0 1 0 6
    [] (fun result => result∈saved_rows_28672)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_027 hChildren result hResult

def saved_rows_28673 : List EndpointRow := []

theorem saved_node_28673 :
    PlainNodeCoverage [5,15,4,3,14] [] 0 0 1 1 7 saved_rows_28673 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [15,4,3,14] [] 0 0
        (fun result => result∈saved_rows_28673) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,4,3,14] [] 0 0 1 1 7
    [] (fun result => result∈saved_rows_28673)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_028 hChildren result hResult

def saved_rows_28675 : List EndpointRow := []

theorem saved_node_28675 :
    PlainNodeCoverage [5,15,4,3,14] [] 0 1 0 0 5 saved_rows_28675 := by
  have hChildren : ∀ e, e∈[(4,1,0)] →
      PrefixTransitionCover [15,4,3,14] [] 0 1
        (fun result => result∈saved_rows_28675) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl
    intro child hChild
    have hMember : child∈saved_rows_28653 := saved_node_28653 child hChild
    exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,4,3,14] [] 0 1 0 0 5
    [(4,1,0)] (fun result => result∈saved_rows_28675)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_029 hChildren result hResult

def saved_rows_28676 : List EndpointRow := []

theorem saved_node_28676 :
    PlainNodeCoverage [5,15,4,3,14] [] 0 1 0 1 6 saved_rows_28676 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [15,4,3,14] [] 0 1
        (fun result => result∈saved_rows_28676) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,4,3,14] [] 0 1 0 1 6
    [] (fun result => result∈saved_rows_28676)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_030 hChildren result hResult

def saved_rows_28640 : List EndpointRow := []

theorem saved_node_28640 :
    PlainNodeCoverage [13,5,15,4,3,14] [] 0 0 1 0 7 saved_rows_28640 := by
  have hChildren : ∀ e, e∈[(13,0,0),(13,0,1)] →
      PrefixTransitionCover [5,15,4,3,14] [] 0 0
        (fun result => result∈saved_rows_28640) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_28638 := saved_node_28638 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_28639 := saved_node_28639 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,4,3,14] [] 0 0 1 0 7
    [(13,0,0),(13,0,1)] (fun result => result∈saved_rows_28640)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_005 hChildren result hResult

def saved_rows_28646 : List EndpointRow := []

theorem saved_node_28646 :
    PlainNodeCoverage [13,5,15,4,3,14] [] 0 0 1 1 8 saved_rows_28646 := by
  have hChildren : ∀ e, e∈[(17,1,0),(17,1,1)] →
      PrefixTransitionCover [5,15,4,3,14] [] 0 0
        (fun result => result∈saved_rows_28646) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_28644 := saved_node_28644 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_28645 := saved_node_28645 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,4,3,14] [] 0 0 1 1 8
    [(17,1,0),(17,1,1)] (fun result => result∈saved_rows_28646)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_010 hChildren result hResult

def saved_rows_28650 : List EndpointRow := []

theorem saved_node_28650 :
    PlainNodeCoverage [13,5,15,4,3,14] [] 0 1 0 0 6 saved_rows_28650 := by
  have hChildren : ∀ e, e∈[(3,0,0),(3,0,1)] →
      PrefixTransitionCover [5,15,4,3,14] [] 0 1
        (fun result => result∈saved_rows_28650) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_28648 := saved_node_28648 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_28649 := saved_node_28649 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,4,3,14] [] 0 1 0 0 6
    [(3,0,0),(3,0,1)] (fun result => result∈saved_rows_28650)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_013 hChildren result hResult

def saved_rows_28659 : List EndpointRow := []

theorem saved_node_28659 :
    PlainNodeCoverage [13,5,15,4,3,14] [] 0 1 0 1 7 saved_rows_28659 := by
  have hChildren : ∀ e, e∈[(7,1,0),(7,1,1)] →
      PrefixTransitionCover [5,15,4,3,14] [] 0 1
        (fun result => result∈saved_rows_28659) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_28657 := saved_node_28657 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_28658 := saved_node_28658 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,4,3,14] [] 0 1 0 1 7
    [(7,1,0),(7,1,1)] (fun result => result∈saved_rows_28659)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_020 hChildren result hResult

def saved_rows_28664 : List EndpointRow := []

theorem saved_node_28664 :
    PlainNodeCoverage [13,5,15,4,3,14] [] 1 0 1 0 7 saved_rows_28664 := by
  have hChildren : ∀ e, e∈[(12,1,0),(12,1,1)] →
      PrefixTransitionCover [5,15,4,3,14] [] 1 0
        (fun result => result∈saved_rows_28664) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_28662 := saved_node_28662 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_28663 := saved_node_28663 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,4,3,14] [] 1 0 1 0 7
    [(12,1,0),(12,1,1)] (fun result => result∈saved_rows_28664)
    UniformCapLeftTailDynamics.Q7Query2174Cells02.cell_076 hChildren result hResult

def saved_rows_28670 : List EndpointRow := []

theorem saved_node_28670 :
    PlainNodeCoverage [13,5,15,4,3,14] [] 1 0 1 1 8 saved_rows_28670 := by
  have hChildren : ∀ e, e∈[(17,0,0),(17,0,1)] →
      PrefixTransitionCover [5,15,4,3,14] [] 1 0
        (fun result => result∈saved_rows_28670) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_28668 := saved_node_28668 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_28669 := saved_node_28669 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,4,3,14] [] 1 0 1 1 8
    [(17,0,0),(17,0,1)] (fun result => result∈saved_rows_28670)
    UniformCapLeftTailDynamics.Q7Query2174Cells02.cell_089 hChildren result hResult

def saved_rows_28674 : List EndpointRow := []

theorem saved_node_28674 :
    PlainNodeCoverage [13,5,15,4,3,14] [] 1 1 0 0 6 saved_rows_28674 := by
  have hChildren : ∀ e, e∈[(2,1,0),(2,1,1)] →
      PrefixTransitionCover [5,15,4,3,14] [] 1 1
        (fun result => result∈saved_rows_28674) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_28672 := saved_node_28672 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_28673 := saved_node_28673 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,4,3,14] [] 1 1 0 0 6
    [(2,1,0),(2,1,1)] (fun result => result∈saved_rows_28674)
    UniformCapLeftTailDynamics.Q7Query2174Cells02.cell_095 hChildren result hResult

def saved_rows_28677 : List EndpointRow := []

theorem saved_node_28677 :
    PlainNodeCoverage [13,5,15,4,3,14] [] 1 1 0 1 7 saved_rows_28677 := by
  have hChildren : ∀ e, e∈[(7,0,0),(7,0,1)] →
      PrefixTransitionCover [5,15,4,3,14] [] 1 1
        (fun result => result∈saved_rows_28677) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_28675 := saved_node_28675 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_28676 := saved_node_28676 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,4,3,14] [] 1 1 0 1 7
    [(7,0,0),(7,0,1)] (fun result => result∈saved_rows_28677)
    UniformCapLeftTailDynamics.Q7Query2174Cells02.cell_100 hChildren result hResult

def saved_rows_28681 : List EndpointRow := []

theorem saved_node_28681 :
    PlainNodeCoverage [13,5,15,4,3,14] [] 0 0 0 0 7 saved_rows_28681 := by
  have hChildren : ∀ e, e∈[(3,0,0),(3,0,1)] →
      PrefixTransitionCover [5,15,4,3,14] [] 0 0
        (fun result => result∈saved_rows_28681) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_28648 := saved_node_28648 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_28649 := saved_node_28649 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,4,3,14] [] 0 0 0 0 7
    [(3,0,0),(3,0,1)] (fun result => result∈saved_rows_28681)
    UniformCapLeftTailDynamics.Q7Query2174Cells03.cell_196 hChildren result hResult

def saved_rows_28682 : List EndpointRow := []

theorem saved_node_28682 :
    PlainNodeCoverage [13,5,15,4,3,14] [] 0 0 0 1 8 saved_rows_28682 := by
  have hChildren : ∀ e, e∈[(7,1,0),(7,1,1)] →
      PrefixTransitionCover [5,15,4,3,14] [] 0 0
        (fun result => result∈saved_rows_28682) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_28657 := saved_node_28657 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_28658 := saved_node_28658 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,4,3,14] [] 0 0 0 1 8
    [(7,1,0),(7,1,1)] (fun result => result∈saved_rows_28682)
    UniformCapLeftTailDynamics.Q7Query2174Cells03.cell_211 hChildren result hResult

def saved_rows_28684 : List EndpointRow := []

theorem saved_node_28684 :
    PlainNodeCoverage [13,5,15,4,3,14] [] 0 1 1 0 6 saved_rows_28684 := by
  have hChildren : ∀ e, e∈[(13,0,0),(13,0,1)] →
      PrefixTransitionCover [5,15,4,3,14] [] 0 1
        (fun result => result∈saved_rows_28684) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_28638 := saved_node_28638 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_28639 := saved_node_28639 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,4,3,14] [] 0 1 1 0 6
    [(13,0,0),(13,0,1)] (fun result => result∈saved_rows_28684)
    UniformCapLeftTailDynamics.Q7Query2174Cells03.cell_219 hChildren result hResult

def saved_rows_28685 : List EndpointRow := []

theorem saved_node_28685 :
    PlainNodeCoverage [13,5,15,4,3,14] [] 0 1 1 1 7 saved_rows_28685 := by
  have hChildren : ∀ e, e∈[(17,1,0),(17,1,1)] →
      PrefixTransitionCover [5,15,4,3,14] [] 0 1
        (fun result => result∈saved_rows_28685) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_28644 := saved_node_28644 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_28645 := saved_node_28645 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,4,3,14] [] 0 1 1 1 7
    [(17,1,0),(17,1,1)] (fun result => result∈saved_rows_28685)
    UniformCapLeftTailDynamics.Q7Query2174Cells03.cell_226 hChildren result hResult

def saved_rows_28688 : List EndpointRow := []

theorem saved_node_28688 :
    PlainNodeCoverage [13,5,15,4,3,14] [] 1 0 0 0 7 saved_rows_28688 := by
  have hChildren : ∀ e, e∈[(2,1,0),(2,1,1)] →
      PrefixTransitionCover [5,15,4,3,14] [] 1 0
        (fun result => result∈saved_rows_28688) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_28672 := saved_node_28672 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_28673 := saved_node_28673 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,4,3,14] [] 1 0 0 0 7
    [(2,1,0),(2,1,1)] (fun result => result∈saved_rows_28688)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_031 hChildren result hResult

def saved_rows_28689 : List EndpointRow := []

theorem saved_node_28689 :
    PlainNodeCoverage [13,5,15,4,3,14] [] 1 0 0 1 8 saved_rows_28689 := by
  have hChildren : ∀ e, e∈[(7,0,0),(7,0,1)] →
      PrefixTransitionCover [5,15,4,3,14] [] 1 0
        (fun result => result∈saved_rows_28689) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_28675 := saved_node_28675 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_28676 := saved_node_28676 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,4,3,14] [] 1 0 0 1 8
    [(7,0,0),(7,0,1)] (fun result => result∈saved_rows_28689)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_032 hChildren result hResult

def saved_rows_28691 : List EndpointRow := []

theorem saved_node_28691 :
    PlainNodeCoverage [13,5,15,4,3,14] [] 1 1 1 0 6 saved_rows_28691 := by
  have hChildren : ∀ e, e∈[(12,1,0),(12,1,1)] →
      PrefixTransitionCover [5,15,4,3,14] [] 1 1
        (fun result => result∈saved_rows_28691) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_28662 := saved_node_28662 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_28663 := saved_node_28663 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,4,3,14] [] 1 1 1 0 6
    [(12,1,0),(12,1,1)] (fun result => result∈saved_rows_28691)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_033 hChildren result hResult

def saved_rows_28692 : List EndpointRow := []

theorem saved_node_28692 :
    PlainNodeCoverage [13,5,15,4,3,14] [] 1 1 1 1 7 saved_rows_28692 := by
  have hChildren : ∀ e, e∈[(17,0,0),(17,0,1)] →
      PrefixTransitionCover [5,15,4,3,14] [] 1 1
        (fun result => result∈saved_rows_28692) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_28668 := saved_node_28668 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_28669 := saved_node_28669 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,4,3,14] [] 1 1 1 1 7
    [(17,0,0),(17,0,1)] (fun result => result∈saved_rows_28692)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_034 hChildren result hResult

def saved_rows_28647 : List EndpointRow := []

theorem saved_node_28647 :
    PlainNodeCoverage [10,13,5,15,4,3,14] [] 0 0 0 0 3 saved_rows_28647 := by
  have hChildren : ∀ e, e∈[(3,1,0),(3,1,1)] →
      PrefixTransitionCover [13,5,15,4,3,14] [] 0 0
        (fun result => result∈saved_rows_28647) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_28640 := saved_node_28640 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_28646 := saved_node_28646 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [13,5,15,4,3,14] [] 0 0 0 0 3
    [(3,1,0),(3,1,1)] (fun result => result∈saved_rows_28647)
    UniformCapLeftTailDynamics.Q7Query2475Cells01.cell_036 hChildren result hResult

def saved_rows_28660 : List EndpointRow := []

theorem saved_node_28660 :
    PlainNodeCoverage [10,13,5,15,4,3,14] [] 0 0 0 1 4 saved_rows_28660 := by
  have hChildren : ∀ e, e∈[(8,0,0),(8,0,1)] →
      PrefixTransitionCover [13,5,15,4,3,14] [] 0 0
        (fun result => result∈saved_rows_28660) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_28650 := saved_node_28650 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_28659 := saved_node_28659 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [13,5,15,4,3,14] [] 0 0 0 1 4
    [(8,0,0),(8,0,1)] (fun result => result∈saved_rows_28660)
    UniformCapLeftTailDynamics.Q7Query2475Cells01.cell_039 hChildren result hResult

def saved_rows_28671 : List EndpointRow := []

theorem saved_node_28671 :
    PlainNodeCoverage [10,13,5,15,4,3,14] [] 0 1 1 0 2 saved_rows_28671 := by
  have hChildren : ∀ e, e∈[(13,1,0),(13,1,1)] →
      PrefixTransitionCover [13,5,15,4,3,14] [] 0 1
        (fun result => result∈saved_rows_28671) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_28664 := saved_node_28664 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_28670 := saved_node_28670 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [13,5,15,4,3,14] [] 0 1 1 0 2
    [(13,1,0),(13,1,1)] (fun result => result∈saved_rows_28671)
    UniformCapLeftTailDynamics.Q7Query2475Cells01.cell_042 hChildren result hResult

def saved_rows_28678 : List EndpointRow := []

theorem saved_node_28678 :
    PlainNodeCoverage [10,13,5,15,4,3,14] [] 0 1 1 1 3 saved_rows_28678 := by
  have hChildren : ∀ e, e∈[(18,0,0),(18,0,1)] →
      PrefixTransitionCover [13,5,15,4,3,14] [] 0 1
        (fun result => result∈saved_rows_28678) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_28674 := saved_node_28674 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_28677 := saved_node_28677 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [13,5,15,4,3,14] [] 0 1 1 1 3
    [(18,0,0),(18,0,1)] (fun result => result∈saved_rows_28678)
    UniformCapLeftTailDynamics.Q7Query2475Cells01.cell_045 hChildren result hResult

def saved_rows_28683 : List EndpointRow := []

theorem saved_node_28683 :
    PlainNodeCoverage [10,13,5,15,4,3,14] [] 1 0 0 0 3 saved_rows_28683 := by
  have hChildren : ∀ e, e∈[(3,0,0),(3,0,1)] →
      PrefixTransitionCover [13,5,15,4,3,14] [] 1 0
        (fun result => result∈saved_rows_28683) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_28681 := saved_node_28681 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_28682 := saved_node_28682 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [13,5,15,4,3,14] [] 1 0 0 0 3
    [(3,0,0),(3,0,1)] (fun result => result∈saved_rows_28683)
    UniformCapLeftTailDynamics.Q7Query2475Cells01.cell_029 hChildren result hResult

def saved_rows_28686 : List EndpointRow := []

theorem saved_node_28686 :
    PlainNodeCoverage [10,13,5,15,4,3,14] [] 1 0 0 1 4 saved_rows_28686 := by
  have hChildren : ∀ e, e∈[(7,1,0),(7,1,1)] →
      PrefixTransitionCover [13,5,15,4,3,14] [] 1 0
        (fun result => result∈saved_rows_28686) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_28684 := saved_node_28684 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_28685 := saved_node_28685 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [13,5,15,4,3,14] [] 1 0 0 1 4
    [(7,1,0),(7,1,1)] (fun result => result∈saved_rows_28686)
    UniformCapLeftTailDynamics.Q7Query2475Cells01.cell_030 hChildren result hResult

def saved_rows_28690 : List EndpointRow := []

theorem saved_node_28690 :
    PlainNodeCoverage [10,13,5,15,4,3,14] [] 1 1 1 0 2 saved_rows_28690 := by
  have hChildren : ∀ e, e∈[(13,0,0),(13,0,1)] →
      PrefixTransitionCover [13,5,15,4,3,14] [] 1 1
        (fun result => result∈saved_rows_28690) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_28688 := saved_node_28688 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_28689 := saved_node_28689 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [13,5,15,4,3,14] [] 1 1 1 0 2
    [(13,0,0),(13,0,1)] (fun result => result∈saved_rows_28690)
    UniformCapLeftTailDynamics.Q7Query2475Cells01.cell_031 hChildren result hResult

def saved_rows_28693 : List EndpointRow := []

theorem saved_node_28693 :
    PlainNodeCoverage [10,13,5,15,4,3,14] [] 1 1 1 1 3 saved_rows_28693 := by
  have hChildren : ∀ e, e∈[(17,1,0),(17,1,1)] →
      PrefixTransitionCover [13,5,15,4,3,14] [] 1 1
        (fun result => result∈saved_rows_28693) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_28691 := saved_node_28691 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_28692 := saved_node_28692 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [13,5,15,4,3,14] [] 1 1 1 1 3
    [(17,1,0),(17,1,1)] (fun result => result∈saved_rows_28693)
    UniformCapLeftTailDynamics.Q7Query2475Cells01.cell_032 hChildren result hResult

def saved_rows_28661 : List EndpointRow := []

theorem saved_node_28661 :
    PlainNodeCoverage [10,10,13,5,15,4,3,14] [] 1 0 0 0 7 saved_rows_28661 := by
  have hChildren : ∀ e, e∈[(1,0,0),(1,0,1)] →
      PrefixTransitionCover [10,13,5,15,4,3,14] [] 1 0
        (fun result => result∈saved_rows_28661) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_28647 := saved_node_28647 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_28660 := saved_node_28660 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [10,13,5,15,4,3,14] [] 1 0 0 0 7
    [(1,0,0),(1,0,1)] (fun result => result∈saved_rows_28661)
    UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1264 hChildren result hResult

def saved_rows_28679 : List EndpointRow := []

theorem saved_node_28679 :
    PlainNodeCoverage [10,10,13,5,15,4,3,14] [] 1 0 0 1 8 saved_rows_28679 := by
  have hChildren : ∀ e, e∈[(5,1,0),(5,1,1)] →
      PrefixTransitionCover [10,13,5,15,4,3,14] [] 1 0
        (fun result => result∈saved_rows_28679) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_28671 := saved_node_28671 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_28678 := saved_node_28678 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [10,13,5,15,4,3,14] [] 1 0 0 1 8
    [(5,1,0),(5,1,1)] (fun result => result∈saved_rows_28679)
    UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1265 hChildren result hResult

def saved_rows_28687 : List EndpointRow := []

theorem saved_node_28687 :
    PlainNodeCoverage [10,10,13,5,15,4,3,14] [] 1 1 1 0 6 saved_rows_28687 := by
  have hChildren : ∀ e, e∈[(11,0,0),(11,0,1)] →
      PrefixTransitionCover [10,13,5,15,4,3,14] [] 1 1
        (fun result => result∈saved_rows_28687) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_28683 := saved_node_28683 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_28686 := saved_node_28686 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [10,13,5,15,4,3,14] [] 1 1 1 0 6
    [(11,0,0),(11,0,1)] (fun result => result∈saved_rows_28687)
    UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1267 hChildren result hResult

def saved_rows_28694 : List EndpointRow := []

theorem saved_node_28694 :
    PlainNodeCoverage [10,10,13,5,15,4,3,14] [] 1 1 1 1 7 saved_rows_28694 := by
  have hChildren : ∀ e, e∈[(15,1,0),(15,1,1)] →
      PrefixTransitionCover [10,13,5,15,4,3,14] [] 1 1
        (fun result => result∈saved_rows_28694) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_28690 := saved_node_28690 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_28693 := saved_node_28693 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [10,13,5,15,4,3,14] [] 1 1 1 1 7
    [(15,1,0),(15,1,1)] (fun result => result∈saved_rows_28694)
    UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1268 hChildren result hResult

def saved_rows_28680 : List EndpointRow := []

theorem saved_node_28680 :
    PlainNodeCoverage [7,10,10,13,5,15,4,3,14] [] 1 0 1 0 0 saved_rows_28680 := by
  have hChildren : ∀ e, e∈[(13,0,0),(13,0,1)] →
      PrefixTransitionCover [10,10,13,5,15,4,3,14] [] 1 0
        (fun result => result∈saved_rows_28680) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_28661 := saved_node_28661 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_28679 := saved_node_28679 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 7 [10,10,13,5,15,4,3,14] [] 1 0 1 0 0
    [(13,0,0),(13,0,1)] (fun result => result∈saved_rows_28680)
    UniformCapLeftTailDynamics.Q7Query2475Cells03.cell_178 hChildren result hResult

def saved_rows_28695 : List EndpointRow := []

theorem saved_node_28695 :
    PlainNodeCoverage [7,10,10,13,5,15,4,3,14] [] 1 0 1 1 1 saved_rows_28695 := by
  have hChildren : ∀ e, e∈[(17,1,0),(17,1,1)] →
      PrefixTransitionCover [10,10,13,5,15,4,3,14] [] 1 0
        (fun result => result∈saved_rows_28695) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_28687 := saved_node_28687 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_28694 := saved_node_28694 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 7 [10,10,13,5,15,4,3,14] [] 1 0 1 1 1
    [(17,1,0),(17,1,1)] (fun result => result∈saved_rows_28695)
    UniformCapLeftTailDynamics.Q7Query2475Cells03.cell_179 hChildren result hResult

def saved_rows_28696 : List EndpointRow := []

theorem saved_node_28696 :
    PlainNodeCoverage [2,7,10,10,13,5,15,4,3,14] [] 1 0 1 0 2 saved_rows_28696 := by
  have hChildren : ∀ e, e∈[(9,1,0),(9,1,1)] →
      PrefixTransitionCover [7,10,10,13,5,15,4,3,14] [] 1 0
        (fun result => result∈saved_rows_28696) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_28680 := saved_node_28680 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_28695 := saved_node_28695 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 2 [7,10,10,13,5,15,4,3,14] [] 1 0 1 0 2
    [(9,1,0),(9,1,1)] (fun result => result∈saved_rows_28696)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_035 hChildren result hResult

def saved_rows_28697 : List EndpointRow := []

theorem saved_node_28697 :
    PlainNodeCoverage [2,7,10,10,13,5,15,4,3,14] [] 1 0 1 1 3 saved_rows_28697 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [7,10,10,13,5,15,4,3,14] [] 1 0
        (fun result => result∈saved_rows_28697) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 2 [7,10,10,13,5,15,4,3,14] [] 1 0 1 1 3
    [] (fun result => result∈saved_rows_28697)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_036 hChildren result hResult

def savedTarget : List Nat := [2,7,10,10,13,5,15,4,3,14]

def savedRawRows : List EndpointRow := []

theorem saved_raw_coverage :
    ∀ result, result∈invWithPorts savedTarget [] 1 1 2 → result∈savedRawRows := by
  exact inv_with_ports_cover savedTarget [] 1 1 2 (fun result => result∈savedRawRows)
    (by intro result hResult; exact saved_node_28696 result hResult)
    (by intro result hResult; exact saved_node_28697 result hResult)

theorem saved_query2819_impossible (result : EndpointRow)
    (hResult : result∈invWithPorts savedTarget [] 1 1 2) : False := by
  exact List.not_mem_nil (saved_raw_coverage result hResult)


#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28641
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28642
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28651
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28652
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28654
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28655
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28665
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28666
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28643
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28653
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28656
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28667
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28638
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28639
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28644
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28645
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28648
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28649
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28657
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28658
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28662
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28663
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28668
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28669
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28672
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28673
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28675
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28676
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28640
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28646
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28650
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28659
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28664
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28670
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28674
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28677
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28681
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28682
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28684
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28685
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28688
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28689
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28691
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28692
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28647
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28660
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28671
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28678
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28683
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28686
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28690
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28693
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28661
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28679
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28687
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28694
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28680
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28695
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28696
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_node_28697
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_raw_coverage
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2819EmptyCoverage.saved_query2819_impossible
end PhaseElevenQuery2819EmptyCoverage
end UniformCapLeftTailDynamics
