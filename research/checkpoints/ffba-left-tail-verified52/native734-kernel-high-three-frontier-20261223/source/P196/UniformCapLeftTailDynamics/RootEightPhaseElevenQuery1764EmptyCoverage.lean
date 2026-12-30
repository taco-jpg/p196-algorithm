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
namespace PhaseElevenQuery1764EmptyCoverage

def saved_rows_11949 : List EndpointRow := []

theorem saved_node_11949 :
    PlainNodeCoverage [4,3,9] [] 0 0 0 0 5 saved_rows_11949 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [3,9] [] 0 0
        (fun result => result∈saved_rows_11949) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 4 [3,9] [] 0 0 0 0 5
    [] (fun result => result∈saved_rows_11949)
    UniformCapLeftTailDynamics.Q7Query2475Cells02.cell_086 hChildren result hResult

def saved_rows_11950 : List EndpointRow := []

theorem saved_node_11950 :
    PlainNodeCoverage [4,3,9] [] 0 0 0 1 6 saved_rows_11950 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [3,9] [] 0 0
        (fun result => result∈saved_rows_11950) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 4 [3,9] [] 0 0 0 1 6
    [] (fun result => result∈saved_rows_11950)
    UniformCapLeftTailDynamics.Q7Query2475Cells02.cell_087 hChildren result hResult

def saved_rows_11959 : List EndpointRow := []

theorem saved_node_11959 :
    PlainNodeCoverage [4,3,9] [] 1 0 1 0 5 saved_rows_11959 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [3,9] [] 1 0
        (fun result => result∈saved_rows_11959) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 4 [3,9] [] 1 0 1 0 5
    [] (fun result => result∈saved_rows_11959)
    UniformCapLeftTailDynamics.Q7Query2475Cells02.cell_084 hChildren result hResult

def saved_rows_11960 : List EndpointRow := []

theorem saved_node_11960 :
    PlainNodeCoverage [4,3,9] [] 1 0 1 1 6 saved_rows_11960 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [3,9] [] 1 0
        (fun result => result∈saved_rows_11960) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 4 [3,9] [] 1 0 1 1 6
    [] (fun result => result∈saved_rows_11960)
    UniformCapLeftTailDynamics.Q7Query2475Cells02.cell_085 hChildren result hResult

def saved_rows_11962 : List EndpointRow := []

theorem saved_node_11962 :
    PlainNodeCoverage [4,3,9] [] 1 0 0 0 5 saved_rows_11962 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [3,9] [] 1 0
        (fun result => result∈saved_rows_11962) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 4 [3,9] [] 1 0 0 0 5
    [] (fun result => result∈saved_rows_11962)
    UniformCapLeftTailDynamics.Q7Query2475Cells02.cell_088 hChildren result hResult

def saved_rows_11963 : List EndpointRow := []

theorem saved_node_11963 :
    PlainNodeCoverage [4,3,9] [] 1 0 0 1 6 saved_rows_11963 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [3,9] [] 1 0
        (fun result => result∈saved_rows_11963) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 4 [3,9] [] 1 0 0 1 6
    [] (fun result => result∈saved_rows_11963)
    UniformCapLeftTailDynamics.Q7Query2475Cells02.cell_089 hChildren result hResult

def saved_rows_11973 : List EndpointRow := []

theorem saved_node_11973 :
    PlainNodeCoverage [4,3,9] [] 0 0 1 0 5 saved_rows_11973 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [3,9] [] 0 0
        (fun result => result∈saved_rows_11973) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 4 [3,9] [] 0 0 1 0 5
    [] (fun result => result∈saved_rows_11973)
    UniformCapLeftTailDynamics.Q7Query2475Cells02.cell_082 hChildren result hResult

def saved_rows_11974 : List EndpointRow := []

theorem saved_node_11974 :
    PlainNodeCoverage [4,3,9] [] 0 0 1 1 6 saved_rows_11974 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [3,9] [] 0 0
        (fun result => result∈saved_rows_11974) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 4 [3,9] [] 0 0 1 1 6
    [] (fun result => result∈saved_rows_11974)
    UniformCapLeftTailDynamics.Q7Query2475Cells02.cell_083 hChildren result hResult

def saved_rows_11951 : List EndpointRow := []

theorem saved_node_11951 :
    PlainNodeCoverage [15,4,3,9] [] 1 1 0 0 9 saved_rows_11951 := by
  have hChildren : ∀ e, e∈[(2,0,0),(2,0,1)] →
      PrefixTransitionCover [4,3,9] [] 1 1
        (fun result => result∈saved_rows_11951) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_11949 := saved_node_11949 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_11950 := saved_node_11950 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 15 [4,3,9] [] 1 1 0 0 9
    [(2,0,0),(2,0,1)] (fun result => result∈saved_rows_11951)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0281 hChildren result hResult

def saved_rows_11961 : List EndpointRow := []

theorem saved_node_11961 :
    PlainNodeCoverage [15,4,3,9] [] 0 1 1 0 9 saved_rows_11961 := by
  have hChildren : ∀ e, e∈[(12,1,0),(12,1,1)] →
      PrefixTransitionCover [4,3,9] [] 0 1
        (fun result => result∈saved_rows_11961) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_11959 := saved_node_11959 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_11960 := saved_node_11960 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 15 [4,3,9] [] 0 1 1 0 9
    [(12,1,0),(12,1,1)] (fun result => result∈saved_rows_11961)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0271 hChildren result hResult

def saved_rows_11964 : List EndpointRow := []

theorem saved_node_11964 :
    PlainNodeCoverage [15,4,3,9] [] 1 1 1 0 9 saved_rows_11964 := by
  have hChildren : ∀ e, e∈[(12,0,0),(12,0,1)] →
      PrefixTransitionCover [4,3,9] [] 1 1
        (fun result => result∈saved_rows_11964) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_11962 := saved_node_11962 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_11963 := saved_node_11963 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 15 [4,3,9] [] 1 1 1 0 9
    [(12,0,0),(12,0,1)] (fun result => result∈saved_rows_11964)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0284 hChildren result hResult

def saved_rows_11975 : List EndpointRow := []

theorem saved_node_11975 :
    PlainNodeCoverage [15,4,3,9] [] 0 1 0 0 9 saved_rows_11975 := by
  have hChildren : ∀ e, e∈[(2,1,0),(2,1,1)] →
      PrefixTransitionCover [4,3,9] [] 0 1
        (fun result => result∈saved_rows_11975) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_11973 := saved_node_11973 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_11974 := saved_node_11974 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 15 [4,3,9] [] 0 1 0 0 9
    [(2,1,0),(2,1,1)] (fun result => result∈saved_rows_11975)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0269 hChildren result hResult

def saved_rows_11946 : List EndpointRow := []

theorem saved_node_11946 :
    PlainNodeCoverage [5,15,4,3,9] [] 1 0 0 0 6 saved_rows_11946 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [15,4,3,9] [] 1 0
        (fun result => result∈saved_rows_11946) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,4,3,9] [] 1 0 0 0 6
    [] (fun result => result∈saved_rows_11946)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_003 hChildren result hResult

def saved_rows_11947 : List EndpointRow := []

theorem saved_node_11947 :
    PlainNodeCoverage [5,15,4,3,9] [] 1 0 0 1 7 saved_rows_11947 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [15,4,3,9] [] 1 0
        (fun result => result∈saved_rows_11947) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,4,3,9] [] 1 0 0 1 7
    [] (fun result => result∈saved_rows_11947)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_004 hChildren result hResult

def saved_rows_11952 : List EndpointRow := []

theorem saved_node_11952 :
    PlainNodeCoverage [5,15,4,3,9] [] 1 1 1 0 5 saved_rows_11952 := by
  have hChildren : ∀ e, e∈[(14,0,0)] →
      PrefixTransitionCover [15,4,3,9] [] 1 1
        (fun result => result∈saved_rows_11952) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl
    intro child hChild
    have hMember : child∈saved_rows_11951 := saved_node_11951 child hChild
    exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,4,3,9] [] 1 1 1 0 5
    [(14,0,0)] (fun result => result∈saved_rows_11952)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_008 hChildren result hResult

def saved_rows_11953 : List EndpointRow := []

theorem saved_node_11953 :
    PlainNodeCoverage [5,15,4,3,9] [] 1 1 1 1 6 saved_rows_11953 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [15,4,3,9] [] 1 1
        (fun result => result∈saved_rows_11953) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,4,3,9] [] 1 1 1 1 6
    [] (fun result => result∈saved_rows_11953)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_009 hChildren result hResult

def saved_rows_11956 : List EndpointRow := []

theorem saved_node_11956 :
    PlainNodeCoverage [5,15,4,3,9] [] 0 0 0 0 6 saved_rows_11956 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [15,4,3,9] [] 0 0
        (fun result => result∈saved_rows_11956) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,4,3,9] [] 0 0 0 0 6
    [] (fun result => result∈saved_rows_11956)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_011 hChildren result hResult

def saved_rows_11957 : List EndpointRow := []

theorem saved_node_11957 :
    PlainNodeCoverage [5,15,4,3,9] [] 0 0 0 1 7 saved_rows_11957 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [15,4,3,9] [] 0 0
        (fun result => result∈saved_rows_11957) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,4,3,9] [] 0 0 0 1 7
    [] (fun result => result∈saved_rows_11957)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_012 hChildren result hResult

def saved_rows_11965 : List EndpointRow := []

theorem saved_node_11965 :
    PlainNodeCoverage [5,15,4,3,9] [] 0 1 1 0 5 saved_rows_11965 := by
  have hChildren : ∀ e, e∈[(9,1,0),(14,1,0)] →
      PrefixTransitionCover [15,4,3,9] [] 0 1
        (fun result => result∈saved_rows_11965) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_11961 := saved_node_11961 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_11964 := saved_node_11964 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,4,3,9] [] 0 1 1 0 5
    [(9,1,0),(14,1,0)] (fun result => result∈saved_rows_11965)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_018 hChildren result hResult

def saved_rows_11966 : List EndpointRow := []

theorem saved_node_11966 :
    PlainNodeCoverage [5,15,4,3,9] [] 0 1 1 1 6 saved_rows_11966 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [15,4,3,9] [] 0 1
        (fun result => result∈saved_rows_11966) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,4,3,9] [] 0 1 1 1 6
    [] (fun result => result∈saved_rows_11966)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_019 hChildren result hResult

def saved_rows_11970 : List EndpointRow := []

theorem saved_node_11970 :
    PlainNodeCoverage [5,15,4,3,9] [] 1 0 1 0 6 saved_rows_11970 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [15,4,3,9] [] 1 0
        (fun result => result∈saved_rows_11970) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,4,3,9] [] 1 0 1 0 6
    [] (fun result => result∈saved_rows_11970)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_021 hChildren result hResult

def saved_rows_11971 : List EndpointRow := []

theorem saved_node_11971 :
    PlainNodeCoverage [5,15,4,3,9] [] 1 0 1 1 7 saved_rows_11971 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [15,4,3,9] [] 1 0
        (fun result => result∈saved_rows_11971) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,4,3,9] [] 1 0 1 1 7
    [] (fun result => result∈saved_rows_11971)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_022 hChildren result hResult

def saved_rows_11976 : List EndpointRow := []

theorem saved_node_11976 :
    PlainNodeCoverage [5,15,4,3,9] [] 1 1 0 0 5 saved_rows_11976 := by
  have hChildren : ∀ e, e∈[(4,0,0),(9,0,0)] →
      PrefixTransitionCover [15,4,3,9] [] 1 1
        (fun result => result∈saved_rows_11976) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_11975 := saved_node_11975 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_11951 := saved_node_11951 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,4,3,9] [] 1 1 0 0 5
    [(4,0,0),(9,0,0)] (fun result => result∈saved_rows_11976)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_025 hChildren result hResult

def saved_rows_11977 : List EndpointRow := []

theorem saved_node_11977 :
    PlainNodeCoverage [5,15,4,3,9] [] 1 1 0 1 6 saved_rows_11977 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [15,4,3,9] [] 1 1
        (fun result => result∈saved_rows_11977) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,4,3,9] [] 1 1 0 1 6
    [] (fun result => result∈saved_rows_11977)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_026 hChildren result hResult

def saved_rows_11980 : List EndpointRow := []

theorem saved_node_11980 :
    PlainNodeCoverage [5,15,4,3,9] [] 0 0 1 0 6 saved_rows_11980 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [15,4,3,9] [] 0 0
        (fun result => result∈saved_rows_11980) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,4,3,9] [] 0 0 1 0 6
    [] (fun result => result∈saved_rows_11980)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_027 hChildren result hResult

def saved_rows_11981 : List EndpointRow := []

theorem saved_node_11981 :
    PlainNodeCoverage [5,15,4,3,9] [] 0 0 1 1 7 saved_rows_11981 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [15,4,3,9] [] 0 0
        (fun result => result∈saved_rows_11981) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,4,3,9] [] 0 0 1 1 7
    [] (fun result => result∈saved_rows_11981)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_028 hChildren result hResult

def saved_rows_11983 : List EndpointRow := []

theorem saved_node_11983 :
    PlainNodeCoverage [5,15,4,3,9] [] 0 1 0 0 5 saved_rows_11983 := by
  have hChildren : ∀ e, e∈[(4,1,0)] →
      PrefixTransitionCover [15,4,3,9] [] 0 1
        (fun result => result∈saved_rows_11983) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl
    intro child hChild
    have hMember : child∈saved_rows_11961 := saved_node_11961 child hChild
    exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,4,3,9] [] 0 1 0 0 5
    [(4,1,0)] (fun result => result∈saved_rows_11983)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_029 hChildren result hResult

def saved_rows_11984 : List EndpointRow := []

theorem saved_node_11984 :
    PlainNodeCoverage [5,15,4,3,9] [] 0 1 0 1 6 saved_rows_11984 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [15,4,3,9] [] 0 1
        (fun result => result∈saved_rows_11984) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,4,3,9] [] 0 1 0 1 6
    [] (fun result => result∈saved_rows_11984)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_030 hChildren result hResult

def saved_rows_11948 : List EndpointRow := []

theorem saved_node_11948 :
    PlainNodeCoverage [13,5,15,4,3,9] [] 0 0 1 0 7 saved_rows_11948 := by
  have hChildren : ∀ e, e∈[(13,0,0),(13,0,1)] →
      PrefixTransitionCover [5,15,4,3,9] [] 0 0
        (fun result => result∈saved_rows_11948) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_11946 := saved_node_11946 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_11947 := saved_node_11947 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,4,3,9] [] 0 0 1 0 7
    [(13,0,0),(13,0,1)] (fun result => result∈saved_rows_11948)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_005 hChildren result hResult

def saved_rows_11954 : List EndpointRow := []

theorem saved_node_11954 :
    PlainNodeCoverage [13,5,15,4,3,9] [] 0 0 1 1 8 saved_rows_11954 := by
  have hChildren : ∀ e, e∈[(17,1,0),(17,1,1)] →
      PrefixTransitionCover [5,15,4,3,9] [] 0 0
        (fun result => result∈saved_rows_11954) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_11952 := saved_node_11952 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_11953 := saved_node_11953 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,4,3,9] [] 0 0 1 1 8
    [(17,1,0),(17,1,1)] (fun result => result∈saved_rows_11954)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_010 hChildren result hResult

def saved_rows_11958 : List EndpointRow := []

theorem saved_node_11958 :
    PlainNodeCoverage [13,5,15,4,3,9] [] 0 1 0 0 6 saved_rows_11958 := by
  have hChildren : ∀ e, e∈[(3,0,0),(3,0,1)] →
      PrefixTransitionCover [5,15,4,3,9] [] 0 1
        (fun result => result∈saved_rows_11958) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_11956 := saved_node_11956 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_11957 := saved_node_11957 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,4,3,9] [] 0 1 0 0 6
    [(3,0,0),(3,0,1)] (fun result => result∈saved_rows_11958)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_013 hChildren result hResult

def saved_rows_11967 : List EndpointRow := []

theorem saved_node_11967 :
    PlainNodeCoverage [13,5,15,4,3,9] [] 0 1 0 1 7 saved_rows_11967 := by
  have hChildren : ∀ e, e∈[(7,1,0),(7,1,1)] →
      PrefixTransitionCover [5,15,4,3,9] [] 0 1
        (fun result => result∈saved_rows_11967) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_11965 := saved_node_11965 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_11966 := saved_node_11966 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,4,3,9] [] 0 1 0 1 7
    [(7,1,0),(7,1,1)] (fun result => result∈saved_rows_11967)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_020 hChildren result hResult

def saved_rows_11972 : List EndpointRow := []

theorem saved_node_11972 :
    PlainNodeCoverage [13,5,15,4,3,9] [] 1 0 1 0 7 saved_rows_11972 := by
  have hChildren : ∀ e, e∈[(12,1,0),(12,1,1)] →
      PrefixTransitionCover [5,15,4,3,9] [] 1 0
        (fun result => result∈saved_rows_11972) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_11970 := saved_node_11970 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_11971 := saved_node_11971 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,4,3,9] [] 1 0 1 0 7
    [(12,1,0),(12,1,1)] (fun result => result∈saved_rows_11972)
    UniformCapLeftTailDynamics.Q7Query2174Cells02.cell_076 hChildren result hResult

def saved_rows_11978 : List EndpointRow := []

theorem saved_node_11978 :
    PlainNodeCoverage [13,5,15,4,3,9] [] 1 0 1 1 8 saved_rows_11978 := by
  have hChildren : ∀ e, e∈[(17,0,0),(17,0,1)] →
      PrefixTransitionCover [5,15,4,3,9] [] 1 0
        (fun result => result∈saved_rows_11978) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_11976 := saved_node_11976 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_11977 := saved_node_11977 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,4,3,9] [] 1 0 1 1 8
    [(17,0,0),(17,0,1)] (fun result => result∈saved_rows_11978)
    UniformCapLeftTailDynamics.Q7Query2174Cells02.cell_089 hChildren result hResult

def saved_rows_11982 : List EndpointRow := []

theorem saved_node_11982 :
    PlainNodeCoverage [13,5,15,4,3,9] [] 1 1 0 0 6 saved_rows_11982 := by
  have hChildren : ∀ e, e∈[(2,1,0),(2,1,1)] →
      PrefixTransitionCover [5,15,4,3,9] [] 1 1
        (fun result => result∈saved_rows_11982) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_11980 := saved_node_11980 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_11981 := saved_node_11981 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,4,3,9] [] 1 1 0 0 6
    [(2,1,0),(2,1,1)] (fun result => result∈saved_rows_11982)
    UniformCapLeftTailDynamics.Q7Query2174Cells02.cell_095 hChildren result hResult

def saved_rows_11985 : List EndpointRow := []

theorem saved_node_11985 :
    PlainNodeCoverage [13,5,15,4,3,9] [] 1 1 0 1 7 saved_rows_11985 := by
  have hChildren : ∀ e, e∈[(7,0,0),(7,0,1)] →
      PrefixTransitionCover [5,15,4,3,9] [] 1 1
        (fun result => result∈saved_rows_11985) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_11983 := saved_node_11983 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_11984 := saved_node_11984 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,4,3,9] [] 1 1 0 1 7
    [(7,0,0),(7,0,1)] (fun result => result∈saved_rows_11985)
    UniformCapLeftTailDynamics.Q7Query2174Cells02.cell_100 hChildren result hResult

def saved_rows_11989 : List EndpointRow := []

theorem saved_node_11989 :
    PlainNodeCoverage [13,5,15,4,3,9] [] 0 0 0 0 7 saved_rows_11989 := by
  have hChildren : ∀ e, e∈[(3,0,0),(3,0,1)] →
      PrefixTransitionCover [5,15,4,3,9] [] 0 0
        (fun result => result∈saved_rows_11989) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_11956 := saved_node_11956 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_11957 := saved_node_11957 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,4,3,9] [] 0 0 0 0 7
    [(3,0,0),(3,0,1)] (fun result => result∈saved_rows_11989)
    UniformCapLeftTailDynamics.Q7Query2174Cells03.cell_196 hChildren result hResult

def saved_rows_11990 : List EndpointRow := []

theorem saved_node_11990 :
    PlainNodeCoverage [13,5,15,4,3,9] [] 0 0 0 1 8 saved_rows_11990 := by
  have hChildren : ∀ e, e∈[(7,1,0),(7,1,1)] →
      PrefixTransitionCover [5,15,4,3,9] [] 0 0
        (fun result => result∈saved_rows_11990) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_11965 := saved_node_11965 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_11966 := saved_node_11966 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,4,3,9] [] 0 0 0 1 8
    [(7,1,0),(7,1,1)] (fun result => result∈saved_rows_11990)
    UniformCapLeftTailDynamics.Q7Query2174Cells03.cell_211 hChildren result hResult

def saved_rows_11992 : List EndpointRow := []

theorem saved_node_11992 :
    PlainNodeCoverage [13,5,15,4,3,9] [] 0 1 1 0 6 saved_rows_11992 := by
  have hChildren : ∀ e, e∈[(13,0,0),(13,0,1)] →
      PrefixTransitionCover [5,15,4,3,9] [] 0 1
        (fun result => result∈saved_rows_11992) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_11946 := saved_node_11946 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_11947 := saved_node_11947 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,4,3,9] [] 0 1 1 0 6
    [(13,0,0),(13,0,1)] (fun result => result∈saved_rows_11992)
    UniformCapLeftTailDynamics.Q7Query2174Cells03.cell_219 hChildren result hResult

def saved_rows_11993 : List EndpointRow := []

theorem saved_node_11993 :
    PlainNodeCoverage [13,5,15,4,3,9] [] 0 1 1 1 7 saved_rows_11993 := by
  have hChildren : ∀ e, e∈[(17,1,0),(17,1,1)] →
      PrefixTransitionCover [5,15,4,3,9] [] 0 1
        (fun result => result∈saved_rows_11993) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_11952 := saved_node_11952 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_11953 := saved_node_11953 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,4,3,9] [] 0 1 1 1 7
    [(17,1,0),(17,1,1)] (fun result => result∈saved_rows_11993)
    UniformCapLeftTailDynamics.Q7Query2174Cells03.cell_226 hChildren result hResult

def saved_rows_11996 : List EndpointRow := []

theorem saved_node_11996 :
    PlainNodeCoverage [13,5,15,4,3,9] [] 1 0 0 0 7 saved_rows_11996 := by
  have hChildren : ∀ e, e∈[(2,1,0),(2,1,1)] →
      PrefixTransitionCover [5,15,4,3,9] [] 1 0
        (fun result => result∈saved_rows_11996) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_11980 := saved_node_11980 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_11981 := saved_node_11981 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,4,3,9] [] 1 0 0 0 7
    [(2,1,0),(2,1,1)] (fun result => result∈saved_rows_11996)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_031 hChildren result hResult

def saved_rows_11997 : List EndpointRow := []

theorem saved_node_11997 :
    PlainNodeCoverage [13,5,15,4,3,9] [] 1 0 0 1 8 saved_rows_11997 := by
  have hChildren : ∀ e, e∈[(7,0,0),(7,0,1)] →
      PrefixTransitionCover [5,15,4,3,9] [] 1 0
        (fun result => result∈saved_rows_11997) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_11983 := saved_node_11983 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_11984 := saved_node_11984 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,4,3,9] [] 1 0 0 1 8
    [(7,0,0),(7,0,1)] (fun result => result∈saved_rows_11997)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_032 hChildren result hResult

def saved_rows_11999 : List EndpointRow := []

theorem saved_node_11999 :
    PlainNodeCoverage [13,5,15,4,3,9] [] 1 1 1 0 6 saved_rows_11999 := by
  have hChildren : ∀ e, e∈[(12,1,0),(12,1,1)] →
      PrefixTransitionCover [5,15,4,3,9] [] 1 1
        (fun result => result∈saved_rows_11999) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_11970 := saved_node_11970 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_11971 := saved_node_11971 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,4,3,9] [] 1 1 1 0 6
    [(12,1,0),(12,1,1)] (fun result => result∈saved_rows_11999)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_033 hChildren result hResult

def saved_rows_12000 : List EndpointRow := []

theorem saved_node_12000 :
    PlainNodeCoverage [13,5,15,4,3,9] [] 1 1 1 1 7 saved_rows_12000 := by
  have hChildren : ∀ e, e∈[(17,0,0),(17,0,1)] →
      PrefixTransitionCover [5,15,4,3,9] [] 1 1
        (fun result => result∈saved_rows_12000) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_11976 := saved_node_11976 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_11977 := saved_node_11977 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,4,3,9] [] 1 1 1 1 7
    [(17,0,0),(17,0,1)] (fun result => result∈saved_rows_12000)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_034 hChildren result hResult

def saved_rows_11955 : List EndpointRow := []

theorem saved_node_11955 :
    PlainNodeCoverage [10,13,5,15,4,3,9] [] 0 0 0 0 3 saved_rows_11955 := by
  have hChildren : ∀ e, e∈[(3,1,0),(3,1,1)] →
      PrefixTransitionCover [13,5,15,4,3,9] [] 0 0
        (fun result => result∈saved_rows_11955) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_11948 := saved_node_11948 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_11954 := saved_node_11954 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [13,5,15,4,3,9] [] 0 0 0 0 3
    [(3,1,0),(3,1,1)] (fun result => result∈saved_rows_11955)
    UniformCapLeftTailDynamics.Q7Query2475Cells01.cell_036 hChildren result hResult

def saved_rows_11968 : List EndpointRow := []

theorem saved_node_11968 :
    PlainNodeCoverage [10,13,5,15,4,3,9] [] 0 0 0 1 4 saved_rows_11968 := by
  have hChildren : ∀ e, e∈[(8,0,0),(8,0,1)] →
      PrefixTransitionCover [13,5,15,4,3,9] [] 0 0
        (fun result => result∈saved_rows_11968) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_11958 := saved_node_11958 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_11967 := saved_node_11967 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [13,5,15,4,3,9] [] 0 0 0 1 4
    [(8,0,0),(8,0,1)] (fun result => result∈saved_rows_11968)
    UniformCapLeftTailDynamics.Q7Query2475Cells01.cell_039 hChildren result hResult

def saved_rows_11979 : List EndpointRow := []

theorem saved_node_11979 :
    PlainNodeCoverage [10,13,5,15,4,3,9] [] 0 1 1 0 2 saved_rows_11979 := by
  have hChildren : ∀ e, e∈[(13,1,0),(13,1,1)] →
      PrefixTransitionCover [13,5,15,4,3,9] [] 0 1
        (fun result => result∈saved_rows_11979) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_11972 := saved_node_11972 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_11978 := saved_node_11978 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [13,5,15,4,3,9] [] 0 1 1 0 2
    [(13,1,0),(13,1,1)] (fun result => result∈saved_rows_11979)
    UniformCapLeftTailDynamics.Q7Query2475Cells01.cell_042 hChildren result hResult

def saved_rows_11986 : List EndpointRow := []

theorem saved_node_11986 :
    PlainNodeCoverage [10,13,5,15,4,3,9] [] 0 1 1 1 3 saved_rows_11986 := by
  have hChildren : ∀ e, e∈[(18,0,0),(18,0,1)] →
      PrefixTransitionCover [13,5,15,4,3,9] [] 0 1
        (fun result => result∈saved_rows_11986) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_11982 := saved_node_11982 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_11985 := saved_node_11985 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [13,5,15,4,3,9] [] 0 1 1 1 3
    [(18,0,0),(18,0,1)] (fun result => result∈saved_rows_11986)
    UniformCapLeftTailDynamics.Q7Query2475Cells01.cell_045 hChildren result hResult

def saved_rows_11991 : List EndpointRow := []

theorem saved_node_11991 :
    PlainNodeCoverage [10,13,5,15,4,3,9] [] 1 0 0 0 3 saved_rows_11991 := by
  have hChildren : ∀ e, e∈[(3,0,0),(3,0,1)] →
      PrefixTransitionCover [13,5,15,4,3,9] [] 1 0
        (fun result => result∈saved_rows_11991) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_11989 := saved_node_11989 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_11990 := saved_node_11990 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [13,5,15,4,3,9] [] 1 0 0 0 3
    [(3,0,0),(3,0,1)] (fun result => result∈saved_rows_11991)
    UniformCapLeftTailDynamics.Q7Query2475Cells01.cell_029 hChildren result hResult

def saved_rows_11994 : List EndpointRow := []

theorem saved_node_11994 :
    PlainNodeCoverage [10,13,5,15,4,3,9] [] 1 0 0 1 4 saved_rows_11994 := by
  have hChildren : ∀ e, e∈[(7,1,0),(7,1,1)] →
      PrefixTransitionCover [13,5,15,4,3,9] [] 1 0
        (fun result => result∈saved_rows_11994) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_11992 := saved_node_11992 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_11993 := saved_node_11993 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [13,5,15,4,3,9] [] 1 0 0 1 4
    [(7,1,0),(7,1,1)] (fun result => result∈saved_rows_11994)
    UniformCapLeftTailDynamics.Q7Query2475Cells01.cell_030 hChildren result hResult

def saved_rows_11998 : List EndpointRow := []

theorem saved_node_11998 :
    PlainNodeCoverage [10,13,5,15,4,3,9] [] 1 1 1 0 2 saved_rows_11998 := by
  have hChildren : ∀ e, e∈[(13,0,0),(13,0,1)] →
      PrefixTransitionCover [13,5,15,4,3,9] [] 1 1
        (fun result => result∈saved_rows_11998) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_11996 := saved_node_11996 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_11997 := saved_node_11997 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [13,5,15,4,3,9] [] 1 1 1 0 2
    [(13,0,0),(13,0,1)] (fun result => result∈saved_rows_11998)
    UniformCapLeftTailDynamics.Q7Query2475Cells01.cell_031 hChildren result hResult

def saved_rows_12001 : List EndpointRow := []

theorem saved_node_12001 :
    PlainNodeCoverage [10,13,5,15,4,3,9] [] 1 1 1 1 3 saved_rows_12001 := by
  have hChildren : ∀ e, e∈[(17,1,0),(17,1,1)] →
      PrefixTransitionCover [13,5,15,4,3,9] [] 1 1
        (fun result => result∈saved_rows_12001) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_11999 := saved_node_11999 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_12000 := saved_node_12000 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [13,5,15,4,3,9] [] 1 1 1 1 3
    [(17,1,0),(17,1,1)] (fun result => result∈saved_rows_12001)
    UniformCapLeftTailDynamics.Q7Query2475Cells01.cell_032 hChildren result hResult

def saved_rows_11969 : List EndpointRow := []

theorem saved_node_11969 :
    PlainNodeCoverage [10,10,13,5,15,4,3,9] [] 1 0 0 0 7 saved_rows_11969 := by
  have hChildren : ∀ e, e∈[(1,0,0),(1,0,1)] →
      PrefixTransitionCover [10,13,5,15,4,3,9] [] 1 0
        (fun result => result∈saved_rows_11969) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_11955 := saved_node_11955 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_11968 := saved_node_11968 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [10,13,5,15,4,3,9] [] 1 0 0 0 7
    [(1,0,0),(1,0,1)] (fun result => result∈saved_rows_11969)
    UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1264 hChildren result hResult

def saved_rows_11987 : List EndpointRow := []

theorem saved_node_11987 :
    PlainNodeCoverage [10,10,13,5,15,4,3,9] [] 1 0 0 1 8 saved_rows_11987 := by
  have hChildren : ∀ e, e∈[(5,1,0),(5,1,1)] →
      PrefixTransitionCover [10,13,5,15,4,3,9] [] 1 0
        (fun result => result∈saved_rows_11987) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_11979 := saved_node_11979 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_11986 := saved_node_11986 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [10,13,5,15,4,3,9] [] 1 0 0 1 8
    [(5,1,0),(5,1,1)] (fun result => result∈saved_rows_11987)
    UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1265 hChildren result hResult

def saved_rows_11995 : List EndpointRow := []

theorem saved_node_11995 :
    PlainNodeCoverage [10,10,13,5,15,4,3,9] [] 1 1 1 0 6 saved_rows_11995 := by
  have hChildren : ∀ e, e∈[(11,0,0),(11,0,1)] →
      PrefixTransitionCover [10,13,5,15,4,3,9] [] 1 1
        (fun result => result∈saved_rows_11995) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_11991 := saved_node_11991 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_11994 := saved_node_11994 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [10,13,5,15,4,3,9] [] 1 1 1 0 6
    [(11,0,0),(11,0,1)] (fun result => result∈saved_rows_11995)
    UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1267 hChildren result hResult

def saved_rows_12002 : List EndpointRow := []

theorem saved_node_12002 :
    PlainNodeCoverage [10,10,13,5,15,4,3,9] [] 1 1 1 1 7 saved_rows_12002 := by
  have hChildren : ∀ e, e∈[(15,1,0),(15,1,1)] →
      PrefixTransitionCover [10,13,5,15,4,3,9] [] 1 1
        (fun result => result∈saved_rows_12002) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_11998 := saved_node_11998 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_12001 := saved_node_12001 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [10,13,5,15,4,3,9] [] 1 1 1 1 7
    [(15,1,0),(15,1,1)] (fun result => result∈saved_rows_12002)
    UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1268 hChildren result hResult

def saved_rows_11988 : List EndpointRow := []

theorem saved_node_11988 :
    PlainNodeCoverage [7,10,10,13,5,15,4,3,9] [] 1 0 1 0 0 saved_rows_11988 := by
  have hChildren : ∀ e, e∈[(13,0,0),(13,0,1)] →
      PrefixTransitionCover [10,10,13,5,15,4,3,9] [] 1 0
        (fun result => result∈saved_rows_11988) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_11969 := saved_node_11969 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_11987 := saved_node_11987 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 7 [10,10,13,5,15,4,3,9] [] 1 0 1 0 0
    [(13,0,0),(13,0,1)] (fun result => result∈saved_rows_11988)
    UniformCapLeftTailDynamics.Q7Query2475Cells03.cell_178 hChildren result hResult

def saved_rows_12003 : List EndpointRow := []

theorem saved_node_12003 :
    PlainNodeCoverage [7,10,10,13,5,15,4,3,9] [] 1 0 1 1 1 saved_rows_12003 := by
  have hChildren : ∀ e, e∈[(17,1,0),(17,1,1)] →
      PrefixTransitionCover [10,10,13,5,15,4,3,9] [] 1 0
        (fun result => result∈saved_rows_12003) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_11995 := saved_node_11995 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_12002 := saved_node_12002 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 7 [10,10,13,5,15,4,3,9] [] 1 0 1 1 1
    [(17,1,0),(17,1,1)] (fun result => result∈saved_rows_12003)
    UniformCapLeftTailDynamics.Q7Query2475Cells03.cell_179 hChildren result hResult

def saved_rows_12004 : List EndpointRow := []

theorem saved_node_12004 :
    PlainNodeCoverage [2,7,10,10,13,5,15,4,3,9] [] 1 0 1 0 2 saved_rows_12004 := by
  have hChildren : ∀ e, e∈[(9,1,0),(9,1,1)] →
      PrefixTransitionCover [7,10,10,13,5,15,4,3,9] [] 1 0
        (fun result => result∈saved_rows_12004) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_11988 := saved_node_11988 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_12003 := saved_node_12003 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 2 [7,10,10,13,5,15,4,3,9] [] 1 0 1 0 2
    [(9,1,0),(9,1,1)] (fun result => result∈saved_rows_12004)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_035 hChildren result hResult

def saved_rows_12005 : List EndpointRow := []

theorem saved_node_12005 :
    PlainNodeCoverage [2,7,10,10,13,5,15,4,3,9] [] 1 0 1 1 3 saved_rows_12005 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [7,10,10,13,5,15,4,3,9] [] 1 0
        (fun result => result∈saved_rows_12005) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 2 [7,10,10,13,5,15,4,3,9] [] 1 0 1 1 3
    [] (fun result => result∈saved_rows_12005)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_036 hChildren result hResult

def savedTarget : List Nat := [2,7,10,10,13,5,15,4,3,9]

def savedRawRows : List EndpointRow := []

theorem saved_raw_coverage :
    ∀ result, result∈invWithPorts savedTarget [] 1 1 2 → result∈savedRawRows := by
  exact inv_with_ports_cover savedTarget [] 1 1 2 (fun result => result∈savedRawRows)
    (by intro result hResult; exact saved_node_12004 result hResult)
    (by intro result hResult; exact saved_node_12005 result hResult)

theorem saved_query1764_impossible (result : EndpointRow)
    (hResult : result∈invWithPorts savedTarget [] 1 1 2) : False := by
  exact List.not_mem_nil (saved_raw_coverage result hResult)


#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_11949
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_11950
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_11959
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_11960
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_11962
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_11963
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_11973
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_11974
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_11951
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_11961
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_11964
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_11975
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_11946
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_11947
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_11952
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_11953
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_11956
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_11957
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_11965
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_11966
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_11970
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_11971
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_11976
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_11977
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_11980
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_11981
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_11983
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_11984
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_11948
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_11954
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_11958
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_11967
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_11972
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_11978
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_11982
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_11985
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_11989
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_11990
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_11992
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_11993
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_11996
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_11997
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_11999
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_12000
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_11955
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_11968
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_11979
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_11986
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_11991
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_11994
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_11998
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_12001
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_11969
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_11987
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_11995
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_12002
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_11988
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_12003
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_12004
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_node_12005
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_raw_coverage
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery1764EmptyCoverage.saved_query1764_impossible
end PhaseElevenQuery1764EmptyCoverage
end UniformCapLeftTailDynamics
