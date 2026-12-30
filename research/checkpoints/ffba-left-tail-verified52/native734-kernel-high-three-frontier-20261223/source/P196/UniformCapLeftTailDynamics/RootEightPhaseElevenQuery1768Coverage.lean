import P196.UniformCapLeftTailDynamics.RootEightCarryAnnotatedFilteredDAGCoverage
import P196.UniformCapLeftTailDynamics.RootEightClosingSavedEndpointRestrictionLocal03
import P196.UniformCapLeftTailDynamics.RootEightClosingSavedEndpointRestrictionLocal05
import P196.UniformCapLeftTailDynamics.RootEightClosingSavedPairThirtySevenEndpointOne
import P196.UniformCapLeftTailDynamics.RootEightPhaseElevenQuery1768Cells
import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenQuery2174Cells02
import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenQuery2174Cells03
import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenQuery2475Cells01
import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenQuery2475Cells03

/-! Complete original saved DAG coverage. Node IDs, edge order, endpoint ports, and multiplicity are retained. Closed row-list inclusion, the finite terminal filter, and new one-cell equalities are isolated; no recursive inverse is reduced by a certificate. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open CarryAnnotatedPrefixInverse CarryAnnotatedDAGCoverage
open CarryAnnotatedFilteredDAGCoverage TerminalSixteenExactReversePrefixBounds
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace Q11Query1768Coverage

def saved_rows_8 : List EndpointRow := [([],1,0)]

theorem saved_node_8 :
    PlainNodeCoverage [] [] 0 1 1 0 9 saved_rows_8 := by
  exact plain_node_nil [] 0 1 1 0 9 saved_rows_8 (by decide)

def saved_rows_9 : List EndpointRow := [([],1,0)]

theorem saved_node_9 :
    PlainNodeCoverage [] [] 1 1 1 0 9 saved_rows_9 := by
  exact plain_node_nil [] 1 1 1 0 9 saved_rows_9 (by decide)

def saved_rows_10 : List EndpointRow := [([],0,0)]

theorem saved_node_10 :
    PlainNodeCoverage [] [] 0 1 0 0 9 saved_rows_10 := by
  exact plain_node_nil [] 0 1 0 0 9 saved_rows_10 (by decide)

def saved_rows_11 : List EndpointRow := [([],0,0)]

theorem saved_node_11 :
    PlainNodeCoverage [] [] 1 1 0 0 9 saved_rows_11 := by
  exact plain_node_nil [] 1 1 0 0 9 saved_rows_11 (by decide)

def saved_rows_10958 : List EndpointRow := [([9],1,0),([14],1,0)]

theorem saved_node_10958 :
    PlainNodeCoverage [9] [] 0 1 1 0 9 saved_rows_10958 := by
  have hChildren : ∀ e, e∈[(9,1,0),(14,1,0)] →
      PrefixTransitionCover [] [] 0 1
        (fun result => result∈saved_rows_10958) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_8 := saved_node_8 child hChild
      have hLift : ((saved_rows_8).map (prependEndpoint 9)).all
          (fun result => decide (result∈saved_rows_10958))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 9 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_9 := saved_node_9 child hChild
      have hLift : ((saved_rows_9).map (prependEndpoint 14)).all
          (fun result => decide (result∈saved_rows_10958))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 14 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 9 [] [] 0 1 1 0 9
    [(9,1,0),(14,1,0)] (fun result => result∈saved_rows_10958)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0550 hChildren result hResult

def saved_rows_10959 : List EndpointRow := [([14],0,0)]

theorem saved_node_10959 :
    PlainNodeCoverage [9] [] 1 1 1 0 9 saved_rows_10959 := by
  have hChildren : ∀ e, e∈[(14,0,0)] →
      PrefixTransitionCover [] [] 1 1
        (fun result => result∈saved_rows_10959) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl
    intro child hChild
    have hMember : child∈saved_rows_11 := saved_node_11 child hChild
    have hLift : ((saved_rows_11).map (prependEndpoint 14)).all
        (fun result => decide (result∈saved_rows_10959))=true := by decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 14 child)
      (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 9 [] [] 1 1 1 0 9
    [(14,0,0)] (fun result => result∈saved_rows_10959)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0562 hChildren result hResult

def saved_rows_10967 : List EndpointRow := [([4],0,0),([9],0,0)]

theorem saved_node_10967 :
    PlainNodeCoverage [9] [] 1 1 0 0 9 saved_rows_10967 := by
  have hChildren : ∀ e, e∈[(4,0,0),(9,0,0)] →
      PrefixTransitionCover [] [] 1 1
        (fun result => result∈saved_rows_10967) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_10 := saved_node_10 child hChild
      have hLift : ((saved_rows_10).map (prependEndpoint 4)).all
          (fun result => decide (result∈saved_rows_10967))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 4 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_11 := saved_node_11 child hChild
      have hLift : ((saved_rows_11).map (prependEndpoint 9)).all
          (fun result => decide (result∈saved_rows_10967))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 9 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 9 [] [] 1 1 0 0 9
    [(4,0,0),(9,0,0)] (fun result => result∈saved_rows_10967)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0559 hChildren result hResult

def saved_rows_10983 : List EndpointRow := [([4],1,0)]

theorem saved_node_10983 :
    PlainNodeCoverage [9] [] 0 1 0 0 9 saved_rows_10983 := by
  have hChildren : ∀ e, e∈[(4,1,0)] →
      PrefixTransitionCover [] [] 0 1
        (fun result => result∈saved_rows_10983) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl
    intro child hChild
    have hMember : child∈saved_rows_8 := saved_node_8 child hChild
    have hLift : ((saved_rows_8).map (prependEndpoint 4)).all
        (fun result => decide (result∈saved_rows_10983))=true := by decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 4 child)
      (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 9 [] [] 0 1 0 0 9
    [(4,1,0)] (fun result => result∈saved_rows_10983)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal05.localEdges_0547 hChildren result hResult

def saved_rows_11892 : List EndpointRow := [([14,4],0,0),([14,9],0,0)]

theorem saved_node_11892 :
    PlainNodeCoverage [3,9] [] 1 1 1 0 3 saved_rows_11892 := by
  have hChildren : ∀ e, e∈[(14,0,0)] →
      PrefixTransitionCover [9] [] 1 1
        (fun result => result∈saved_rows_11892) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl
    intro child hChild
    have hMember : child∈saved_rows_10967 := saved_node_10967 child hChild
    have hLift : ((saved_rows_10967).map (prependEndpoint 14)).all
        (fun result => decide (result∈saved_rows_11892))=true := by decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 14 child)
      (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [9] [] 1 1 1 0 3
    [(14,0,0)] (fun result => result∈saved_rows_11892)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_000 hChildren result hResult

def saved_rows_11893 : List EndpointRow := []

theorem saved_node_11893 :
    PlainNodeCoverage [3,9] [] 1 1 1 1 4 saved_rows_11893 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [9] [] 1 1
        (fun result => result∈saved_rows_11893) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [9] [] 1 1 1 1 4
    [] (fun result => result∈saved_rows_11893)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_001 hChildren result hResult

def saved_rows_11895 : List EndpointRow := [([4,4],1,0),([9,4],0,0),([9,9],0,0)]

theorem saved_node_11895 :
    PlainNodeCoverage [3,9] [] 1 1 0 0 3 saved_rows_11895 := by
  have hChildren : ∀ e, e∈[(4,0,0),(9,0,0)] →
      PrefixTransitionCover [9] [] 1 1
        (fun result => result∈saved_rows_11895) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_10983 := saved_node_10983 child hChild
      have hLift : ((saved_rows_10983).map (prependEndpoint 4)).all
          (fun result => decide (result∈saved_rows_11895))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 4 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_10967 := saved_node_10967 child hChild
      have hLift : ((saved_rows_10967).map (prependEndpoint 9)).all
          (fun result => decide (result∈saved_rows_11895))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 9 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [9] [] 1 1 0 0 3
    [(4,0,0),(9,0,0)] (fun result => result∈saved_rows_11895)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0381 hChildren result hResult

def saved_rows_11896 : List EndpointRow := []

theorem saved_node_11896 :
    PlainNodeCoverage [3,9] [] 1 1 0 1 4 saved_rows_11896 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [9] [] 1 1
        (fun result => result∈saved_rows_11896) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [9] [] 1 1 0 1 4
    [] (fun result => result∈saved_rows_11896)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_002 hChildren result hResult

def saved_rows_11902 : List EndpointRow := [([4,9],1,0),([4,14],1,0)]

theorem saved_node_11902 :
    PlainNodeCoverage [3,9] [] 0 1 0 0 3 saved_rows_11902 := by
  have hChildren : ∀ e, e∈[(4,1,0)] →
      PrefixTransitionCover [9] [] 0 1
        (fun result => result∈saved_rows_11902) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl
    intro child hChild
    have hMember : child∈saved_rows_10958 := saved_node_10958 child hChild
    have hLift : ((saved_rows_10958).map (prependEndpoint 4)).all
        (fun result => decide (result∈saved_rows_11902))=true := by decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 4 child)
      (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [9] [] 0 1 0 0 3
    [(4,1,0)] (fun result => result∈saved_rows_11902)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0357 hChildren result hResult

def saved_rows_11903 : List EndpointRow := []

theorem saved_node_11903 :
    PlainNodeCoverage [3,9] [] 0 1 0 1 4 saved_rows_11903 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [9] [] 0 1
        (fun result => result∈saved_rows_11903) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [9] [] 0 1 0 1 4
    [] (fun result => result∈saved_rows_11903)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0360 hChildren result hResult

def saved_rows_11911 : List EndpointRow := [([9,9],1,0),([9,14],1,0),([14,14],0,0)]

theorem saved_node_11911 :
    PlainNodeCoverage [3,9] [] 0 1 1 0 3 saved_rows_11911 := by
  have hChildren : ∀ e, e∈[(9,1,0),(14,1,0)] →
      PrefixTransitionCover [9] [] 0 1
        (fun result => result∈saved_rows_11911) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_10958 := saved_node_10958 child hChild
      have hLift : ((saved_rows_10958).map (prependEndpoint 9)).all
          (fun result => decide (result∈saved_rows_11911))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 9 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_10959 := saved_node_10959 child hChild
      have hLift : ((saved_rows_10959).map (prependEndpoint 14)).all
          (fun result => decide (result∈saved_rows_11911))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 14 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [9] [] 0 1 1 0 3
    [(9,1,0),(14,1,0)] (fun result => result∈saved_rows_11911)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0362 hChildren result hResult

def saved_rows_11912 : List EndpointRow := []

theorem saved_node_11912 :
    PlainNodeCoverage [3,9] [] 0 1 1 1 4 saved_rows_11912 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [9] [] 0 1
        (fun result => result∈saved_rows_11912) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [9] [] 0 1 1 1 4
    [] (fun result => result∈saved_rows_11912)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0365 hChildren result hResult

def saved_rows_12245 : List EndpointRow := []

theorem saved_node_12245 :
    PlainNodeCoverage [3,9] [] 0 0 0 0 4 saved_rows_12245 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [9] [] 0 0
        (fun result => result∈saved_rows_12245) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [9] [] 0 0 0 0 4
    [] (fun result => result∈saved_rows_12245)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0346 hChildren result hResult

def saved_rows_12246 : List EndpointRow := []

theorem saved_node_12246 :
    PlainNodeCoverage [3,9] [] 0 0 0 1 5 saved_rows_12246 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [9] [] 0 0
        (fun result => result∈saved_rows_12246) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [9] [] 0 0 0 1 5
    [] (fun result => result∈saved_rows_12246)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0350 hChildren result hResult

def saved_rows_12257 : List EndpointRow := []

theorem saved_node_12257 :
    PlainNodeCoverage [3,9] [] 1 0 1 0 4 saved_rows_12257 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [9] [] 1 0
        (fun result => result∈saved_rows_12257) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [9] [] 1 0 1 0 4
    [] (fun result => result∈saved_rows_12257)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0375 hChildren result hResult

def saved_rows_12258 : List EndpointRow := []

theorem saved_node_12258 :
    PlainNodeCoverage [3,9] [] 1 0 1 1 5 saved_rows_12258 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [9] [] 1 0
        (fun result => result∈saved_rows_12258) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [9] [] 1 0 1 1 5
    [] (fun result => result∈saved_rows_12258)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0379 hChildren result hResult

def saved_rows_12262 : List EndpointRow := []

theorem saved_node_12262 :
    PlainNodeCoverage [3,9] [] 0 0 1 0 4 saved_rows_12262 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [9] [] 0 0
        (fun result => result∈saved_rows_12262) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [9] [] 0 0 1 0 4
    [] (fun result => result∈saved_rows_12262)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0352 hChildren result hResult

def saved_rows_12263 : List EndpointRow := []

theorem saved_node_12263 :
    PlainNodeCoverage [3,9] [] 0 0 1 1 5 saved_rows_12263 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [9] [] 0 0
        (fun result => result∈saved_rows_12263) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [9] [] 0 0 1 1 5
    [] (fun result => result∈saved_rows_12263)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0355 hChildren result hResult

def saved_rows_12275 : List EndpointRow := []

theorem saved_node_12275 :
    PlainNodeCoverage [3,9] [] 1 0 0 0 4 saved_rows_12275 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [9] [] 1 0
        (fun result => result∈saved_rows_12275) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [9] [] 1 0 0 0 4
    [] (fun result => result∈saved_rows_12275)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0368 hChildren result hResult

def saved_rows_12276 : List EndpointRow := []

theorem saved_node_12276 :
    PlainNodeCoverage [3,9] [] 1 0 0 1 5 saved_rows_12276 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [9] [] 1 0
        (fun result => result∈saved_rows_12276) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [9] [] 1 0 0 1 5
    [] (fun result => result∈saved_rows_12276)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0372 hChildren result hResult

def saved_rows_12247 : List EndpointRow := []

theorem saved_node_12247 :
    PlainNodeCoverage [9,3,9] [] 0 0 0 0 5 saved_rows_12247 := by
  have hChildren : ∀ e, e∈[(2,0,0),(2,0,1)] →
      PrefixTransitionCover [3,9] [] 0 0
        (fun result => result∈saved_rows_12247) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_12245 := saved_node_12245 child hChild
      have hLift : ((saved_rows_12245).map (prependEndpoint 2)).all
          (fun result => decide (result∈saved_rows_12247))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 2 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_12246 := saved_node_12246 child hChild
      have hLift : ((saved_rows_12246).map (prependEndpoint 2)).all
          (fun result => decide (result∈saved_rows_12247))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 2 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 9 [3,9] [] 0 0 0 0 5
    [(2,0,0),(2,0,1)] (fun result => result∈saved_rows_12247)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_006 hChildren result hResult

def saved_rows_12248 : List EndpointRow := [([6,9,9],1,0),([6,9,14],1,0),([6,14,14],0,0)]

theorem saved_node_12248 :
    PlainNodeCoverage [9,3,9] [] 0 0 0 1 6 saved_rows_12248 := by
  have hChildren : ∀ e, e∈[(6,1,0),(6,1,1)] →
      PrefixTransitionCover [3,9] [] 0 0
        (fun result => result∈saved_rows_12248) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_11911 := saved_node_11911 child hChild
      have hLift : ((saved_rows_11911).map (prependEndpoint 6)).all
          (fun result => decide (result∈saved_rows_12248))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 6 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_11912 := saved_node_11912 child hChild
      have hLift : ((saved_rows_11912).map (prependEndpoint 6)).all
          (fun result => decide (result∈saved_rows_12248))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 6 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 9 [3,9] [] 0 0 0 1 6
    [(6,1,0),(6,1,1)] (fun result => result∈saved_rows_12248)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_007 hChildren result hResult

def saved_rows_12259 : List EndpointRow := []

theorem saved_node_12259 :
    PlainNodeCoverage [9,3,9] [] 1 0 1 0 5 saved_rows_12259 := by
  have hChildren : ∀ e, e∈[(11,1,0),(11,1,1)] →
      PrefixTransitionCover [3,9] [] 1 0
        (fun result => result∈saved_rows_12259) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_12257 := saved_node_12257 child hChild
      have hLift : ((saved_rows_12257).map (prependEndpoint 11)).all
          (fun result => decide (result∈saved_rows_12259))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 11 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_12258 := saved_node_12258 child hChild
      have hLift : ((saved_rows_12258).map (prependEndpoint 11)).all
          (fun result => decide (result∈saved_rows_12259))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 11 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 9 [3,9] [] 1 0 1 0 5
    [(11,1,0),(11,1,1)] (fun result => result∈saved_rows_12259)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_014 hChildren result hResult

def saved_rows_12260 : List EndpointRow := [([16,4,4],1,0),([16,9,4],0,0),([16,9,9],0,0)]

theorem saved_node_12260 :
    PlainNodeCoverage [9,3,9] [] 1 0 1 1 6 saved_rows_12260 := by
  have hChildren : ∀ e, e∈[(16,0,0),(16,0,1)] →
      PrefixTransitionCover [3,9] [] 1 0
        (fun result => result∈saved_rows_12260) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_11895 := saved_node_11895 child hChild
      have hLift : ((saved_rows_11895).map (prependEndpoint 16)).all
          (fun result => decide (result∈saved_rows_12260))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 16 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_11896 := saved_node_11896 child hChild
      have hLift : ((saved_rows_11896).map (prependEndpoint 16)).all
          (fun result => decide (result∈saved_rows_12260))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 16 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 9 [3,9] [] 1 0 1 1 6
    [(16,0,0),(16,0,1)] (fun result => result∈saved_rows_12260)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_015 hChildren result hResult

def saved_rows_12264 : List EndpointRow := []

theorem saved_node_12264 :
    PlainNodeCoverage [9,3,9] [] 1 0 0 0 5 saved_rows_12264 := by
  have hChildren : ∀ e, e∈[(1,1,0),(1,1,1)] →
      PrefixTransitionCover [3,9] [] 1 0
        (fun result => result∈saved_rows_12264) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_12262 := saved_node_12262 child hChild
      have hLift : ((saved_rows_12262).map (prependEndpoint 1)).all
          (fun result => decide (result∈saved_rows_12264))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 1 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_12263 := saved_node_12263 child hChild
      have hLift : ((saved_rows_12263).map (prependEndpoint 1)).all
          (fun result => decide (result∈saved_rows_12264))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 1 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 9 [3,9] [] 1 0 0 0 5
    [(1,1,0),(1,1,1)] (fun result => result∈saved_rows_12264)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_016 hChildren result hResult

def saved_rows_12265 : List EndpointRow := [([6,4,9],1,0),([6,4,14],1,0)]

theorem saved_node_12265 :
    PlainNodeCoverage [9,3,9] [] 1 0 0 1 6 saved_rows_12265 := by
  have hChildren : ∀ e, e∈[(6,0,0),(6,0,1)] →
      PrefixTransitionCover [3,9] [] 1 0
        (fun result => result∈saved_rows_12265) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_11902 := saved_node_11902 child hChild
      have hLift : ((saved_rows_11902).map (prependEndpoint 6)).all
          (fun result => decide (result∈saved_rows_12265))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 6 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_11903 := saved_node_11903 child hChild
      have hLift : ((saved_rows_11903).map (prependEndpoint 6)).all
          (fun result => decide (result∈saved_rows_12265))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 6 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 9 [3,9] [] 1 0 0 1 6
    [(6,0,0),(6,0,1)] (fun result => result∈saved_rows_12265)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_017 hChildren result hResult

def saved_rows_12277 : List EndpointRow := []

theorem saved_node_12277 :
    PlainNodeCoverage [9,3,9] [] 0 0 1 0 5 saved_rows_12277 := by
  have hChildren : ∀ e, e∈[(12,0,0),(12,0,1)] →
      PrefixTransitionCover [3,9] [] 0 0
        (fun result => result∈saved_rows_12277) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_12275 := saved_node_12275 child hChild
      have hLift : ((saved_rows_12275).map (prependEndpoint 12)).all
          (fun result => decide (result∈saved_rows_12277))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 12 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_12276 := saved_node_12276 child hChild
      have hLift : ((saved_rows_12276).map (prependEndpoint 12)).all
          (fun result => decide (result∈saved_rows_12277))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 12 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 9 [3,9] [] 0 0 1 0 5
    [(12,0,0),(12,0,1)] (fun result => result∈saved_rows_12277)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_023 hChildren result hResult

def saved_rows_12278 : List EndpointRow := [([16,14,4],0,0),([16,14,9],0,0)]

theorem saved_node_12278 :
    PlainNodeCoverage [9,3,9] [] 0 0 1 1 6 saved_rows_12278 := by
  have hChildren : ∀ e, e∈[(16,1,0),(16,1,1)] →
      PrefixTransitionCover [3,9] [] 0 0
        (fun result => result∈saved_rows_12278) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_11892 := saved_node_11892 child hChild
      have hLift : ((saved_rows_11892).map (prependEndpoint 16)).all
          (fun result => decide (result∈saved_rows_12278))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 16 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_11893 := saved_node_11893 child hChild
      have hLift : ((saved_rows_11893).map (prependEndpoint 16)).all
          (fun result => decide (result∈saved_rows_12278))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 16 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 9 [3,9] [] 0 0 1 1 6
    [(16,1,0),(16,1,1)] (fun result => result∈saved_rows_12278)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_024 hChildren result hResult

def saved_rows_12249 : List EndpointRow := [([2,6,9,9],1,0),([2,6,9,14],1,0),([2,6,14,14],0,0)]

theorem saved_node_12249 :
    PlainNodeCoverage [15,9,3,9] [] 1 1 0 0 9 saved_rows_12249 := by
  have hChildren : ∀ e, e∈[(2,0,0),(2,0,1)] →
      PrefixTransitionCover [9,3,9] [] 1 1
        (fun result => result∈saved_rows_12249) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_12247 := saved_node_12247 child hChild
      have hLift : ((saved_rows_12247).map (prependEndpoint 2)).all
          (fun result => decide (result∈saved_rows_12249))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 2 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_12248 := saved_node_12248 child hChild
      have hLift : ((saved_rows_12248).map (prependEndpoint 2)).all
          (fun result => decide (result∈saved_rows_12249))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 2 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 15 [9,3,9] [] 1 1 0 0 9
    [(2,0,0),(2,0,1)] (fun result => result∈saved_rows_12249)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0281 hChildren result hResult

def saved_rows_12261 : List EndpointRow := [([12,16,4,4],1,0),([12,16,9,4],0,0),([12,16,9,9],0,0)]

theorem saved_node_12261 :
    PlainNodeCoverage [15,9,3,9] [] 0 1 1 0 9 saved_rows_12261 := by
  have hChildren : ∀ e, e∈[(12,1,0),(12,1,1)] →
      PrefixTransitionCover [9,3,9] [] 0 1
        (fun result => result∈saved_rows_12261) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_12259 := saved_node_12259 child hChild
      have hLift : ((saved_rows_12259).map (prependEndpoint 12)).all
          (fun result => decide (result∈saved_rows_12261))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 12 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_12260 := saved_node_12260 child hChild
      have hLift : ((saved_rows_12260).map (prependEndpoint 12)).all
          (fun result => decide (result∈saved_rows_12261))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 12 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 15 [9,3,9] [] 0 1 1 0 9
    [(12,1,0),(12,1,1)] (fun result => result∈saved_rows_12261)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0271 hChildren result hResult

def saved_rows_12266 : List EndpointRow := [([12,6,4,9],1,0),([12,6,4,14],1,0)]

theorem saved_node_12266 :
    PlainNodeCoverage [15,9,3,9] [] 1 1 1 0 9 saved_rows_12266 := by
  have hChildren : ∀ e, e∈[(12,0,0),(12,0,1)] →
      PrefixTransitionCover [9,3,9] [] 1 1
        (fun result => result∈saved_rows_12266) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_12264 := saved_node_12264 child hChild
      have hLift : ((saved_rows_12264).map (prependEndpoint 12)).all
          (fun result => decide (result∈saved_rows_12266))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 12 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_12265 := saved_node_12265 child hChild
      have hLift : ((saved_rows_12265).map (prependEndpoint 12)).all
          (fun result => decide (result∈saved_rows_12266))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 12 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 15 [9,3,9] [] 1 1 1 0 9
    [(12,0,0),(12,0,1)] (fun result => result∈saved_rows_12266)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0284 hChildren result hResult

def saved_rows_12279 : List EndpointRow := [([2,16,14,4],0,0),([2,16,14,9],0,0)]

theorem saved_node_12279 :
    PlainNodeCoverage [15,9,3,9] [] 0 1 0 0 9 saved_rows_12279 := by
  have hChildren : ∀ e, e∈[(2,1,0),(2,1,1)] →
      PrefixTransitionCover [9,3,9] [] 0 1
        (fun result => result∈saved_rows_12279) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_12277 := saved_node_12277 child hChild
      have hLift : ((saved_rows_12277).map (prependEndpoint 2)).all
          (fun result => decide (result∈saved_rows_12279))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 2 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_12278 := saved_node_12278 child hChild
      have hLift : ((saved_rows_12278).map (prependEndpoint 2)).all
          (fun result => decide (result∈saved_rows_12279))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 2 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 15 [9,3,9] [] 0 1 0 0 9
    [(2,1,0),(2,1,1)] (fun result => result∈saved_rows_12279)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0269 hChildren result hResult

def saved_rows_12242 : List EndpointRow := []

theorem saved_node_12242 :
    PlainNodeCoverage [5,15,9,3,9] [] 1 0 0 0 6 saved_rows_12242 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [15,9,3,9] [] 1 0
        (fun result => result∈saved_rows_12242) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,9,3,9] [] 1 0 0 0 6
    [] (fun result => result∈saved_rows_12242)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_003 hChildren result hResult

def saved_rows_12243 : List EndpointRow := []

theorem saved_node_12243 :
    PlainNodeCoverage [5,15,9,3,9] [] 1 0 0 1 7 saved_rows_12243 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [15,9,3,9] [] 1 0
        (fun result => result∈saved_rows_12243) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,9,3,9] [] 1 0 0 1 7
    [] (fun result => result∈saved_rows_12243)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_004 hChildren result hResult

def saved_rows_12250 : List EndpointRow := [([14,2,6,9,9],1,0),([14,2,6,9,14],1,0),([14,2,6,14,14],0,0)]

theorem saved_node_12250 :
    PlainNodeCoverage [5,15,9,3,9] [] 1 1 1 0 5 saved_rows_12250 := by
  have hChildren : ∀ e, e∈[(14,0,0)] →
      PrefixTransitionCover [15,9,3,9] [] 1 1
        (fun result => result∈saved_rows_12250) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl
    intro child hChild
    have hMember : child∈saved_rows_12249 := saved_node_12249 child hChild
    have hLift : ((saved_rows_12249).map (prependEndpoint 14)).all
        (fun result => decide (result∈saved_rows_12250))=true := by decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 14 child)
      (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,9,3,9] [] 1 1 1 0 5
    [(14,0,0)] (fun result => result∈saved_rows_12250)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_008 hChildren result hResult

def saved_rows_12251 : List EndpointRow := []

theorem saved_node_12251 :
    PlainNodeCoverage [5,15,9,3,9] [] 1 1 1 1 6 saved_rows_12251 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [15,9,3,9] [] 1 1
        (fun result => result∈saved_rows_12251) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,9,3,9] [] 1 1 1 1 6
    [] (fun result => result∈saved_rows_12251)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_009 hChildren result hResult

def saved_rows_12254 : List EndpointRow := []

theorem saved_node_12254 :
    PlainNodeCoverage [5,15,9,3,9] [] 0 0 0 0 6 saved_rows_12254 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [15,9,3,9] [] 0 0
        (fun result => result∈saved_rows_12254) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,9,3,9] [] 0 0 0 0 6
    [] (fun result => result∈saved_rows_12254)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_011 hChildren result hResult

def saved_rows_12255 : List EndpointRow := []

theorem saved_node_12255 :
    PlainNodeCoverage [5,15,9,3,9] [] 0 0 0 1 7 saved_rows_12255 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [15,9,3,9] [] 0 0
        (fun result => result∈saved_rows_12255) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,9,3,9] [] 0 0 0 1 7
    [] (fun result => result∈saved_rows_12255)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_012 hChildren result hResult

def saved_rows_12267 : List EndpointRow := [([9,12,16,4,4],1,0),([9,12,16,9,4],0,0),([9,12,16,9,9],0,0),([14,12,6,4,9],1,0),([14,12,6,4,14],1,0)]

theorem saved_node_12267 :
    PlainNodeCoverage [5,15,9,3,9] [] 0 1 1 0 5 saved_rows_12267 := by
  have hChildren : ∀ e, e∈[(9,1,0),(14,1,0)] →
      PrefixTransitionCover [15,9,3,9] [] 0 1
        (fun result => result∈saved_rows_12267) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_12261 := saved_node_12261 child hChild
      have hLift : ((saved_rows_12261).map (prependEndpoint 9)).all
          (fun result => decide (result∈saved_rows_12267))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 9 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_12266 := saved_node_12266 child hChild
      have hLift : ((saved_rows_12266).map (prependEndpoint 14)).all
          (fun result => decide (result∈saved_rows_12267))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 14 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,9,3,9] [] 0 1 1 0 5
    [(9,1,0),(14,1,0)] (fun result => result∈saved_rows_12267)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_018 hChildren result hResult

def saved_rows_12268 : List EndpointRow := []

theorem saved_node_12268 :
    PlainNodeCoverage [5,15,9,3,9] [] 0 1 1 1 6 saved_rows_12268 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [15,9,3,9] [] 0 1
        (fun result => result∈saved_rows_12268) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,9,3,9] [] 0 1 1 1 6
    [] (fun result => result∈saved_rows_12268)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_019 hChildren result hResult

def saved_rows_12272 : List EndpointRow := []

theorem saved_node_12272 :
    PlainNodeCoverage [5,15,9,3,9] [] 1 0 1 0 6 saved_rows_12272 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [15,9,3,9] [] 1 0
        (fun result => result∈saved_rows_12272) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,9,3,9] [] 1 0 1 0 6
    [] (fun result => result∈saved_rows_12272)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_021 hChildren result hResult

def saved_rows_12273 : List EndpointRow := []

theorem saved_node_12273 :
    PlainNodeCoverage [5,15,9,3,9] [] 1 0 1 1 7 saved_rows_12273 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [15,9,3,9] [] 1 0
        (fun result => result∈saved_rows_12273) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,9,3,9] [] 1 0 1 1 7
    [] (fun result => result∈saved_rows_12273)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_022 hChildren result hResult

def saved_rows_12280 : List EndpointRow := [([4,2,16,14,4],0,0),([4,2,16,14,9],0,0),([9,2,6,9,9],1,0),([9,2,6,9,14],1,0),([9,2,6,14,14],0,0)]

theorem saved_node_12280 :
    PlainNodeCoverage [5,15,9,3,9] [] 1 1 0 0 5 saved_rows_12280 := by
  have hChildren : ∀ e, e∈[(4,0,0),(9,0,0)] →
      PrefixTransitionCover [15,9,3,9] [] 1 1
        (fun result => result∈saved_rows_12280) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_12279 := saved_node_12279 child hChild
      have hLift : ((saved_rows_12279).map (prependEndpoint 4)).all
          (fun result => decide (result∈saved_rows_12280))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 4 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_12249 := saved_node_12249 child hChild
      have hLift : ((saved_rows_12249).map (prependEndpoint 9)).all
          (fun result => decide (result∈saved_rows_12280))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 9 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,9,3,9] [] 1 1 0 0 5
    [(4,0,0),(9,0,0)] (fun result => result∈saved_rows_12280)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_025 hChildren result hResult

def saved_rows_12281 : List EndpointRow := []

theorem saved_node_12281 :
    PlainNodeCoverage [5,15,9,3,9] [] 1 1 0 1 6 saved_rows_12281 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [15,9,3,9] [] 1 1
        (fun result => result∈saved_rows_12281) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,9,3,9] [] 1 1 0 1 6
    [] (fun result => result∈saved_rows_12281)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_026 hChildren result hResult

def saved_rows_12284 : List EndpointRow := []

theorem saved_node_12284 :
    PlainNodeCoverage [5,15,9,3,9] [] 0 0 1 0 6 saved_rows_12284 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [15,9,3,9] [] 0 0
        (fun result => result∈saved_rows_12284) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,9,3,9] [] 0 0 1 0 6
    [] (fun result => result∈saved_rows_12284)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_027 hChildren result hResult

def saved_rows_12285 : List EndpointRow := []

theorem saved_node_12285 :
    PlainNodeCoverage [5,15,9,3,9] [] 0 0 1 1 7 saved_rows_12285 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [15,9,3,9] [] 0 0
        (fun result => result∈saved_rows_12285) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,9,3,9] [] 0 0 1 1 7
    [] (fun result => result∈saved_rows_12285)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_028 hChildren result hResult

def saved_rows_12287 : List EndpointRow := [([4,12,16,4,4],1,0),([4,12,16,9,4],0,0),([4,12,16,9,9],0,0)]

theorem saved_node_12287 :
    PlainNodeCoverage [5,15,9,3,9] [] 0 1 0 0 5 saved_rows_12287 := by
  have hChildren : ∀ e, e∈[(4,1,0)] →
      PrefixTransitionCover [15,9,3,9] [] 0 1
        (fun result => result∈saved_rows_12287) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl
    intro child hChild
    have hMember : child∈saved_rows_12261 := saved_node_12261 child hChild
    have hLift : ((saved_rows_12261).map (prependEndpoint 4)).all
        (fun result => decide (result∈saved_rows_12287))=true := by decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 4 child)
      (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,9,3,9] [] 0 1 0 0 5
    [(4,1,0)] (fun result => result∈saved_rows_12287)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_029 hChildren result hResult

def saved_rows_12288 : List EndpointRow := []

theorem saved_node_12288 :
    PlainNodeCoverage [5,15,9,3,9] [] 0 1 0 1 6 saved_rows_12288 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [15,9,3,9] [] 0 1
        (fun result => result∈saved_rows_12288) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [15,9,3,9] [] 0 1 0 1 6
    [] (fun result => result∈saved_rows_12288)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_030 hChildren result hResult

def saved_rows_12244 : List EndpointRow := []

theorem saved_node_12244 :
    PlainNodeCoverage [13,5,15,9,3,9] [] 0 0 1 0 7 saved_rows_12244 := by
  have hChildren : ∀ e, e∈[(13,0,0),(13,0,1)] →
      PrefixTransitionCover [5,15,9,3,9] [] 0 0
        (fun result => result∈saved_rows_12244) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_12242 := saved_node_12242 child hChild
      have hLift : ((saved_rows_12242).map (prependEndpoint 13)).all
          (fun result => decide (result∈saved_rows_12244))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 13 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_12243 := saved_node_12243 child hChild
      have hLift : ((saved_rows_12243).map (prependEndpoint 13)).all
          (fun result => decide (result∈saved_rows_12244))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 13 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,9,3,9] [] 0 0 1 0 7
    [(13,0,0),(13,0,1)] (fun result => result∈saved_rows_12244)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_005 hChildren result hResult

def saved_rows_12252 : List EndpointRow := [([17,14,2,6,9,9],1,0),([17,14,2,6,9,14],1,0),([17,14,2,6,14,14],0,0)]

theorem saved_node_12252 :
    PlainNodeCoverage [13,5,15,9,3,9] [] 0 0 1 1 8 saved_rows_12252 := by
  have hChildren : ∀ e, e∈[(17,1,0),(17,1,1)] →
      PrefixTransitionCover [5,15,9,3,9] [] 0 0
        (fun result => result∈saved_rows_12252) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_12250 := saved_node_12250 child hChild
      have hLift : ((saved_rows_12250).map (prependEndpoint 17)).all
          (fun result => decide (result∈saved_rows_12252))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 17 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_12251 := saved_node_12251 child hChild
      have hLift : ((saved_rows_12251).map (prependEndpoint 17)).all
          (fun result => decide (result∈saved_rows_12252))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 17 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,9,3,9] [] 0 0 1 1 8
    [(17,1,0),(17,1,1)] (fun result => result∈saved_rows_12252)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_010 hChildren result hResult

def saved_rows_12256 : List EndpointRow := []

theorem saved_node_12256 :
    PlainNodeCoverage [13,5,15,9,3,9] [] 0 1 0 0 6 saved_rows_12256 := by
  have hChildren : ∀ e, e∈[(3,0,0),(3,0,1)] →
      PrefixTransitionCover [5,15,9,3,9] [] 0 1
        (fun result => result∈saved_rows_12256) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_12254 := saved_node_12254 child hChild
      have hLift : ((saved_rows_12254).map (prependEndpoint 3)).all
          (fun result => decide (result∈saved_rows_12256))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 3 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_12255 := saved_node_12255 child hChild
      have hLift : ((saved_rows_12255).map (prependEndpoint 3)).all
          (fun result => decide (result∈saved_rows_12256))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 3 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,9,3,9] [] 0 1 0 0 6
    [(3,0,0),(3,0,1)] (fun result => result∈saved_rows_12256)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_013 hChildren result hResult

def saved_rows_12269 : List EndpointRow := [([7,9,12,16,4,4],1,0),([7,9,12,16,9,4],0,0),([7,9,12,16,9,9],0,0),([7,14,12,6,4,9],1,0),([7,14,12,6,4,14],1,0)]

theorem saved_node_12269 :
    PlainNodeCoverage [13,5,15,9,3,9] [] 0 1 0 1 7 saved_rows_12269 := by
  have hChildren : ∀ e, e∈[(7,1,0),(7,1,1)] →
      PrefixTransitionCover [5,15,9,3,9] [] 0 1
        (fun result => result∈saved_rows_12269) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_12267 := saved_node_12267 child hChild
      have hLift : ((saved_rows_12267).map (prependEndpoint 7)).all
          (fun result => decide (result∈saved_rows_12269))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 7 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_12268 := saved_node_12268 child hChild
      have hLift : ((saved_rows_12268).map (prependEndpoint 7)).all
          (fun result => decide (result∈saved_rows_12269))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 7 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,9,3,9] [] 0 1 0 1 7
    [(7,1,0),(7,1,1)] (fun result => result∈saved_rows_12269)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_020 hChildren result hResult

def saved_rows_12274 : List EndpointRow := []

theorem saved_node_12274 :
    PlainNodeCoverage [13,5,15,9,3,9] [] 1 0 1 0 7 saved_rows_12274 := by
  have hChildren : ∀ e, e∈[(12,1,0),(12,1,1)] →
      PrefixTransitionCover [5,15,9,3,9] [] 1 0
        (fun result => result∈saved_rows_12274) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_12272 := saved_node_12272 child hChild
      have hLift : ((saved_rows_12272).map (prependEndpoint 12)).all
          (fun result => decide (result∈saved_rows_12274))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 12 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_12273 := saved_node_12273 child hChild
      have hLift : ((saved_rows_12273).map (prependEndpoint 12)).all
          (fun result => decide (result∈saved_rows_12274))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 12 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,9,3,9] [] 1 0 1 0 7
    [(12,1,0),(12,1,1)] (fun result => result∈saved_rows_12274)
    UniformCapLeftTailDynamics.Q7Query2174Cells02.cell_076 hChildren result hResult

def saved_rows_12282 : List EndpointRow := [([17,4,2,16,14,4],0,0),([17,4,2,16,14,9],0,0),([17,9,2,6,9,9],1,0),([17,9,2,6,9,14],1,0),([17,9,2,6,14,14],0,0)]

theorem saved_node_12282 :
    PlainNodeCoverage [13,5,15,9,3,9] [] 1 0 1 1 8 saved_rows_12282 := by
  have hChildren : ∀ e, e∈[(17,0,0),(17,0,1)] →
      PrefixTransitionCover [5,15,9,3,9] [] 1 0
        (fun result => result∈saved_rows_12282) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_12280 := saved_node_12280 child hChild
      have hLift : ((saved_rows_12280).map (prependEndpoint 17)).all
          (fun result => decide (result∈saved_rows_12282))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 17 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_12281 := saved_node_12281 child hChild
      have hLift : ((saved_rows_12281).map (prependEndpoint 17)).all
          (fun result => decide (result∈saved_rows_12282))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 17 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,9,3,9] [] 1 0 1 1 8
    [(17,0,0),(17,0,1)] (fun result => result∈saved_rows_12282)
    UniformCapLeftTailDynamics.Q7Query2174Cells02.cell_089 hChildren result hResult

def saved_rows_12286 : List EndpointRow := []

theorem saved_node_12286 :
    PlainNodeCoverage [13,5,15,9,3,9] [] 1 1 0 0 6 saved_rows_12286 := by
  have hChildren : ∀ e, e∈[(2,1,0),(2,1,1)] →
      PrefixTransitionCover [5,15,9,3,9] [] 1 1
        (fun result => result∈saved_rows_12286) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_12284 := saved_node_12284 child hChild
      have hLift : ((saved_rows_12284).map (prependEndpoint 2)).all
          (fun result => decide (result∈saved_rows_12286))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 2 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_12285 := saved_node_12285 child hChild
      have hLift : ((saved_rows_12285).map (prependEndpoint 2)).all
          (fun result => decide (result∈saved_rows_12286))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 2 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,9,3,9] [] 1 1 0 0 6
    [(2,1,0),(2,1,1)] (fun result => result∈saved_rows_12286)
    UniformCapLeftTailDynamics.Q7Query2174Cells02.cell_095 hChildren result hResult

def saved_rows_12289 : List EndpointRow := [([7,4,12,16,4,4],1,0),([7,4,12,16,9,4],0,0),([7,4,12,16,9,9],0,0)]

theorem saved_node_12289 :
    PlainNodeCoverage [13,5,15,9,3,9] [] 1 1 0 1 7 saved_rows_12289 := by
  have hChildren : ∀ e, e∈[(7,0,0),(7,0,1)] →
      PrefixTransitionCover [5,15,9,3,9] [] 1 1
        (fun result => result∈saved_rows_12289) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_12287 := saved_node_12287 child hChild
      have hLift : ((saved_rows_12287).map (prependEndpoint 7)).all
          (fun result => decide (result∈saved_rows_12289))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 7 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_12288 := saved_node_12288 child hChild
      have hLift : ((saved_rows_12288).map (prependEndpoint 7)).all
          (fun result => decide (result∈saved_rows_12289))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 7 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,9,3,9] [] 1 1 0 1 7
    [(7,0,0),(7,0,1)] (fun result => result∈saved_rows_12289)
    UniformCapLeftTailDynamics.Q7Query2174Cells02.cell_100 hChildren result hResult

def saved_rows_12293 : List EndpointRow := []

theorem saved_node_12293 :
    PlainNodeCoverage [13,5,15,9,3,9] [] 0 0 0 0 7 saved_rows_12293 := by
  have hChildren : ∀ e, e∈[(3,0,0),(3,0,1)] →
      PrefixTransitionCover [5,15,9,3,9] [] 0 0
        (fun result => result∈saved_rows_12293) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_12254 := saved_node_12254 child hChild
      have hLift : ((saved_rows_12254).map (prependEndpoint 3)).all
          (fun result => decide (result∈saved_rows_12293))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 3 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_12255 := saved_node_12255 child hChild
      have hLift : ((saved_rows_12255).map (prependEndpoint 3)).all
          (fun result => decide (result∈saved_rows_12293))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 3 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,9,3,9] [] 0 0 0 0 7
    [(3,0,0),(3,0,1)] (fun result => result∈saved_rows_12293)
    UniformCapLeftTailDynamics.Q7Query2174Cells03.cell_196 hChildren result hResult

def saved_rows_12294 : List EndpointRow := [([7,9,12,16,4,4],1,0),([7,9,12,16,9,4],0,0),([7,9,12,16,9,9],0,0),([7,14,12,6,4,9],1,0),([7,14,12,6,4,14],1,0)]

theorem saved_node_12294 :
    PlainNodeCoverage [13,5,15,9,3,9] [] 0 0 0 1 8 saved_rows_12294 := by
  have hChildren : ∀ e, e∈[(7,1,0),(7,1,1)] →
      PrefixTransitionCover [5,15,9,3,9] [] 0 0
        (fun result => result∈saved_rows_12294) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_12267 := saved_node_12267 child hChild
      have hLift : ((saved_rows_12267).map (prependEndpoint 7)).all
          (fun result => decide (result∈saved_rows_12294))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 7 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_12268 := saved_node_12268 child hChild
      have hLift : ((saved_rows_12268).map (prependEndpoint 7)).all
          (fun result => decide (result∈saved_rows_12294))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 7 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,9,3,9] [] 0 0 0 1 8
    [(7,1,0),(7,1,1)] (fun result => result∈saved_rows_12294)
    UniformCapLeftTailDynamics.Q7Query2174Cells03.cell_211 hChildren result hResult

def saved_rows_12296 : List EndpointRow := []

theorem saved_node_12296 :
    PlainNodeCoverage [13,5,15,9,3,9] [] 0 1 1 0 6 saved_rows_12296 := by
  have hChildren : ∀ e, e∈[(13,0,0),(13,0,1)] →
      PrefixTransitionCover [5,15,9,3,9] [] 0 1
        (fun result => result∈saved_rows_12296) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_12242 := saved_node_12242 child hChild
      have hLift : ((saved_rows_12242).map (prependEndpoint 13)).all
          (fun result => decide (result∈saved_rows_12296))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 13 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_12243 := saved_node_12243 child hChild
      have hLift : ((saved_rows_12243).map (prependEndpoint 13)).all
          (fun result => decide (result∈saved_rows_12296))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 13 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,9,3,9] [] 0 1 1 0 6
    [(13,0,0),(13,0,1)] (fun result => result∈saved_rows_12296)
    UniformCapLeftTailDynamics.Q7Query2174Cells03.cell_219 hChildren result hResult

def saved_rows_12297 : List EndpointRow := [([17,14,2,6,9,9],1,0),([17,14,2,6,9,14],1,0),([17,14,2,6,14,14],0,0)]

theorem saved_node_12297 :
    PlainNodeCoverage [13,5,15,9,3,9] [] 0 1 1 1 7 saved_rows_12297 := by
  have hChildren : ∀ e, e∈[(17,1,0),(17,1,1)] →
      PrefixTransitionCover [5,15,9,3,9] [] 0 1
        (fun result => result∈saved_rows_12297) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_12250 := saved_node_12250 child hChild
      have hLift : ((saved_rows_12250).map (prependEndpoint 17)).all
          (fun result => decide (result∈saved_rows_12297))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 17 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_12251 := saved_node_12251 child hChild
      have hLift : ((saved_rows_12251).map (prependEndpoint 17)).all
          (fun result => decide (result∈saved_rows_12297))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 17 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,9,3,9] [] 0 1 1 1 7
    [(17,1,0),(17,1,1)] (fun result => result∈saved_rows_12297)
    UniformCapLeftTailDynamics.Q7Query2174Cells03.cell_226 hChildren result hResult

def saved_rows_12300 : List EndpointRow := []

theorem saved_node_12300 :
    PlainNodeCoverage [13,5,15,9,3,9] [] 1 0 0 0 7 saved_rows_12300 := by
  have hChildren : ∀ e, e∈[(2,1,0),(2,1,1)] →
      PrefixTransitionCover [5,15,9,3,9] [] 1 0
        (fun result => result∈saved_rows_12300) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_12284 := saved_node_12284 child hChild
      have hLift : ((saved_rows_12284).map (prependEndpoint 2)).all
          (fun result => decide (result∈saved_rows_12300))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 2 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_12285 := saved_node_12285 child hChild
      have hLift : ((saved_rows_12285).map (prependEndpoint 2)).all
          (fun result => decide (result∈saved_rows_12300))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 2 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,9,3,9] [] 1 0 0 0 7
    [(2,1,0),(2,1,1)] (fun result => result∈saved_rows_12300)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_031 hChildren result hResult

def saved_rows_12301 : List EndpointRow := [([7,4,12,16,4,4],1,0),([7,4,12,16,9,4],0,0),([7,4,12,16,9,9],0,0)]

theorem saved_node_12301 :
    PlainNodeCoverage [13,5,15,9,3,9] [] 1 0 0 1 8 saved_rows_12301 := by
  have hChildren : ∀ e, e∈[(7,0,0),(7,0,1)] →
      PrefixTransitionCover [5,15,9,3,9] [] 1 0
        (fun result => result∈saved_rows_12301) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_12287 := saved_node_12287 child hChild
      have hLift : ((saved_rows_12287).map (prependEndpoint 7)).all
          (fun result => decide (result∈saved_rows_12301))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 7 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_12288 := saved_node_12288 child hChild
      have hLift : ((saved_rows_12288).map (prependEndpoint 7)).all
          (fun result => decide (result∈saved_rows_12301))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 7 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,9,3,9] [] 1 0 0 1 8
    [(7,0,0),(7,0,1)] (fun result => result∈saved_rows_12301)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_032 hChildren result hResult

def saved_rows_12303 : List EndpointRow := []

theorem saved_node_12303 :
    PlainNodeCoverage [13,5,15,9,3,9] [] 1 1 1 0 6 saved_rows_12303 := by
  have hChildren : ∀ e, e∈[(12,1,0),(12,1,1)] →
      PrefixTransitionCover [5,15,9,3,9] [] 1 1
        (fun result => result∈saved_rows_12303) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_12272 := saved_node_12272 child hChild
      have hLift : ((saved_rows_12272).map (prependEndpoint 12)).all
          (fun result => decide (result∈saved_rows_12303))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 12 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_12273 := saved_node_12273 child hChild
      have hLift : ((saved_rows_12273).map (prependEndpoint 12)).all
          (fun result => decide (result∈saved_rows_12303))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 12 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,9,3,9] [] 1 1 1 0 6
    [(12,1,0),(12,1,1)] (fun result => result∈saved_rows_12303)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_033 hChildren result hResult

def saved_rows_12304 : List EndpointRow := [([17,4,2,16,14,4],0,0),([17,4,2,16,14,9],0,0),([17,9,2,6,9,9],1,0),([17,9,2,6,9,14],1,0),([17,9,2,6,14,14],0,0)]

theorem saved_node_12304 :
    PlainNodeCoverage [13,5,15,9,3,9] [] 1 1 1 1 7 saved_rows_12304 := by
  have hChildren : ∀ e, e∈[(17,0,0),(17,0,1)] →
      PrefixTransitionCover [5,15,9,3,9] [] 1 1
        (fun result => result∈saved_rows_12304) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_12280 := saved_node_12280 child hChild
      have hLift : ((saved_rows_12280).map (prependEndpoint 17)).all
          (fun result => decide (result∈saved_rows_12304))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 17 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_12281 := saved_node_12281 child hChild
      have hLift : ((saved_rows_12281).map (prependEndpoint 17)).all
          (fun result => decide (result∈saved_rows_12304))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 17 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [5,15,9,3,9] [] 1 1 1 1 7
    [(17,0,0),(17,0,1)] (fun result => result∈saved_rows_12304)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_034 hChildren result hResult

def saved_rows_12253 : List EndpointRow := [([3,17,14,2,6,9,9],1,0),([3,17,14,2,6,9,14],1,0),([3,17,14,2,6,14,14],0,0)]

theorem saved_node_12253 :
    PlainNodeCoverage [10,13,5,15,9,3,9] [] 0 0 0 0 3 saved_rows_12253 := by
  have hChildren : ∀ e, e∈[(3,1,0),(3,1,1)] →
      PrefixTransitionCover [13,5,15,9,3,9] [] 0 0
        (fun result => result∈saved_rows_12253) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_12244 := saved_node_12244 child hChild
      have hLift : ((saved_rows_12244).map (prependEndpoint 3)).all
          (fun result => decide (result∈saved_rows_12253))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 3 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_12252 := saved_node_12252 child hChild
      have hLift : ((saved_rows_12252).map (prependEndpoint 3)).all
          (fun result => decide (result∈saved_rows_12253))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 3 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [13,5,15,9,3,9] [] 0 0 0 0 3
    [(3,1,0),(3,1,1)] (fun result => result∈saved_rows_12253)
    UniformCapLeftTailDynamics.Q7Query2475Cells01.cell_036 hChildren result hResult

def saved_rows_12270 : List EndpointRow := [([8,7,9,12,16,4,4],1,0),([8,7,9,12,16,9,4],0,0),([8,7,9,12,16,9,9],0,0),([8,7,14,12,6,4,9],1,0),([8,7,14,12,6,4,14],1,0)]

theorem saved_node_12270 :
    PlainNodeCoverage [10,13,5,15,9,3,9] [] 0 0 0 1 4 saved_rows_12270 := by
  have hChildren : ∀ e, e∈[(8,0,0),(8,0,1)] →
      PrefixTransitionCover [13,5,15,9,3,9] [] 0 0
        (fun result => result∈saved_rows_12270) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_12256 := saved_node_12256 child hChild
      have hLift : ((saved_rows_12256).map (prependEndpoint 8)).all
          (fun result => decide (result∈saved_rows_12270))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 8 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_12269 := saved_node_12269 child hChild
      have hLift : ((saved_rows_12269).map (prependEndpoint 8)).all
          (fun result => decide (result∈saved_rows_12270))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 8 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [13,5,15,9,3,9] [] 0 0 0 1 4
    [(8,0,0),(8,0,1)] (fun result => result∈saved_rows_12270)
    UniformCapLeftTailDynamics.Q7Query2475Cells01.cell_039 hChildren result hResult

def saved_rows_12283 : List EndpointRow := [([13,17,4,2,16,14,4],0,0),([13,17,4,2,16,14,9],0,0),([13,17,9,2,6,9,9],1,0),([13,17,9,2,6,9,14],1,0),([13,17,9,2,6,14,14],0,0)]

theorem saved_node_12283 :
    PlainNodeCoverage [10,13,5,15,9,3,9] [] 0 1 1 0 2 saved_rows_12283 := by
  have hChildren : ∀ e, e∈[(13,1,0),(13,1,1)] →
      PrefixTransitionCover [13,5,15,9,3,9] [] 0 1
        (fun result => result∈saved_rows_12283) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_12274 := saved_node_12274 child hChild
      have hLift : ((saved_rows_12274).map (prependEndpoint 13)).all
          (fun result => decide (result∈saved_rows_12283))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 13 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_12282 := saved_node_12282 child hChild
      have hLift : ((saved_rows_12282).map (prependEndpoint 13)).all
          (fun result => decide (result∈saved_rows_12283))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 13 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [13,5,15,9,3,9] [] 0 1 1 0 2
    [(13,1,0),(13,1,1)] (fun result => result∈saved_rows_12283)
    UniformCapLeftTailDynamics.Q7Query2475Cells01.cell_042 hChildren result hResult

def saved_rows_12290 : List EndpointRow := [([18,7,4,12,16,4,4],1,0),([18,7,4,12,16,9,4],0,0),([18,7,4,12,16,9,9],0,0)]

theorem saved_node_12290 :
    PlainNodeCoverage [10,13,5,15,9,3,9] [] 0 1 1 1 3 saved_rows_12290 := by
  have hChildren : ∀ e, e∈[(18,0,0),(18,0,1)] →
      PrefixTransitionCover [13,5,15,9,3,9] [] 0 1
        (fun result => result∈saved_rows_12290) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_12286 := saved_node_12286 child hChild
      have hLift : ((saved_rows_12286).map (prependEndpoint 18)).all
          (fun result => decide (result∈saved_rows_12290))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 18 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_12289 := saved_node_12289 child hChild
      have hLift : ((saved_rows_12289).map (prependEndpoint 18)).all
          (fun result => decide (result∈saved_rows_12290))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 18 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [13,5,15,9,3,9] [] 0 1 1 1 3
    [(18,0,0),(18,0,1)] (fun result => result∈saved_rows_12290)
    UniformCapLeftTailDynamics.Q7Query2475Cells01.cell_045 hChildren result hResult

def saved_rows_12295 : List EndpointRow := [([3,7,9,12,16,4,4],1,0),([3,7,9,12,16,9,4],0,0),([3,7,9,12,16,9,9],0,0),([3,7,14,12,6,4,9],1,0),([3,7,14,12,6,4,14],1,0)]

theorem saved_node_12295 :
    PlainNodeCoverage [10,13,5,15,9,3,9] [] 1 0 0 0 3 saved_rows_12295 := by
  have hChildren : ∀ e, e∈[(3,0,0),(3,0,1)] →
      PrefixTransitionCover [13,5,15,9,3,9] [] 1 0
        (fun result => result∈saved_rows_12295) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_12293 := saved_node_12293 child hChild
      have hLift : ((saved_rows_12293).map (prependEndpoint 3)).all
          (fun result => decide (result∈saved_rows_12295))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 3 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_12294 := saved_node_12294 child hChild
      have hLift : ((saved_rows_12294).map (prependEndpoint 3)).all
          (fun result => decide (result∈saved_rows_12295))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 3 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [13,5,15,9,3,9] [] 1 0 0 0 3
    [(3,0,0),(3,0,1)] (fun result => result∈saved_rows_12295)
    UniformCapLeftTailDynamics.Q7Query2475Cells01.cell_029 hChildren result hResult

def saved_rows_12298 : List EndpointRow := [([7,17,14,2,6,9,9],1,0),([7,17,14,2,6,9,14],1,0),([7,17,14,2,6,14,14],0,0)]

theorem saved_node_12298 :
    PlainNodeCoverage [10,13,5,15,9,3,9] [] 1 0 0 1 4 saved_rows_12298 := by
  have hChildren : ∀ e, e∈[(7,1,0),(7,1,1)] →
      PrefixTransitionCover [13,5,15,9,3,9] [] 1 0
        (fun result => result∈saved_rows_12298) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_12296 := saved_node_12296 child hChild
      have hLift : ((saved_rows_12296).map (prependEndpoint 7)).all
          (fun result => decide (result∈saved_rows_12298))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 7 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_12297 := saved_node_12297 child hChild
      have hLift : ((saved_rows_12297).map (prependEndpoint 7)).all
          (fun result => decide (result∈saved_rows_12298))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 7 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [13,5,15,9,3,9] [] 1 0 0 1 4
    [(7,1,0),(7,1,1)] (fun result => result∈saved_rows_12298)
    UniformCapLeftTailDynamics.Q7Query2475Cells01.cell_030 hChildren result hResult

def saved_rows_12302 : List EndpointRow := [([13,7,4,12,16,4,4],1,0),([13,7,4,12,16,9,4],0,0),([13,7,4,12,16,9,9],0,0)]

theorem saved_node_12302 :
    PlainNodeCoverage [10,13,5,15,9,3,9] [] 1 1 1 0 2 saved_rows_12302 := by
  have hChildren : ∀ e, e∈[(13,0,0),(13,0,1)] →
      PrefixTransitionCover [13,5,15,9,3,9] [] 1 1
        (fun result => result∈saved_rows_12302) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_12300 := saved_node_12300 child hChild
      have hLift : ((saved_rows_12300).map (prependEndpoint 13)).all
          (fun result => decide (result∈saved_rows_12302))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 13 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_12301 := saved_node_12301 child hChild
      have hLift : ((saved_rows_12301).map (prependEndpoint 13)).all
          (fun result => decide (result∈saved_rows_12302))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 13 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [13,5,15,9,3,9] [] 1 1 1 0 2
    [(13,0,0),(13,0,1)] (fun result => result∈saved_rows_12302)
    UniformCapLeftTailDynamics.Q7Query2475Cells01.cell_031 hChildren result hResult

def saved_rows_12305 : List EndpointRow := [([17,17,4,2,16,14,4],0,0),([17,17,4,2,16,14,9],0,0),([17,17,9,2,6,9,9],1,0),([17,17,9,2,6,9,14],1,0),([17,17,9,2,6,14,14],0,0)]

theorem saved_node_12305 :
    PlainNodeCoverage [10,13,5,15,9,3,9] [] 1 1 1 1 3 saved_rows_12305 := by
  have hChildren : ∀ e, e∈[(17,1,0),(17,1,1)] →
      PrefixTransitionCover [13,5,15,9,3,9] [] 1 1
        (fun result => result∈saved_rows_12305) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_12303 := saved_node_12303 child hChild
      have hLift : ((saved_rows_12303).map (prependEndpoint 17)).all
          (fun result => decide (result∈saved_rows_12305))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 17 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_12304 := saved_node_12304 child hChild
      have hLift : ((saved_rows_12304).map (prependEndpoint 17)).all
          (fun result => decide (result∈saved_rows_12305))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 17 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [13,5,15,9,3,9] [] 1 1 1 1 3
    [(17,1,0),(17,1,1)] (fun result => result∈saved_rows_12305)
    UniformCapLeftTailDynamics.Q7Query2475Cells01.cell_032 hChildren result hResult

def saved_rows_12271 : List EndpointRow := [([1,3,17,14,2,6,9,9],1,0),([1,3,17,14,2,6,9,14],1,0),([1,3,17,14,2,6,14,14],0,0),([1,8,7,9,12,16,4,4],1,0),([1,8,7,9,12,16,9,4],0,0),([1,8,7,9,12,16,9,9],0,0),([1,8,7,14,12,6,4,9],1,0),([1,8,7,14,12,6,4,14],1,0)]

theorem saved_node_12271 :
    PlainNodeCoverage [10,10,13,5,15,9,3,9] [] 1 0 0 0 7 saved_rows_12271 := by
  have hChildren : ∀ e, e∈[(1,0,0),(1,0,1)] →
      PrefixTransitionCover [10,13,5,15,9,3,9] [] 1 0
        (fun result => result∈saved_rows_12271) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_12253 := saved_node_12253 child hChild
      have hLift : ((saved_rows_12253).map (prependEndpoint 1)).all
          (fun result => decide (result∈saved_rows_12271))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 1 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_12270 := saved_node_12270 child hChild
      have hLift : ((saved_rows_12270).map (prependEndpoint 1)).all
          (fun result => decide (result∈saved_rows_12271))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 1 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [10,13,5,15,9,3,9] [] 1 0 0 0 7
    [(1,0,0),(1,0,1)] (fun result => result∈saved_rows_12271)
    UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1264 hChildren result hResult

def saved_rows_12291 : List EndpointRow := [([5,13,17,4,2,16,14,4],0,0),([5,13,17,4,2,16,14,9],0,0),([5,13,17,9,2,6,9,9],1,0),([5,13,17,9,2,6,9,14],1,0),([5,13,17,9,2,6,14,14],0,0),([5,18,7,4,12,16,4,4],1,0),([5,18,7,4,12,16,9,4],0,0),([5,18,7,4,12,16,9,9],0,0)]

theorem saved_node_12291 :
    PlainNodeCoverage [10,10,13,5,15,9,3,9] [] 1 0 0 1 8 saved_rows_12291 := by
  have hChildren : ∀ e, e∈[(5,1,0),(5,1,1)] →
      PrefixTransitionCover [10,13,5,15,9,3,9] [] 1 0
        (fun result => result∈saved_rows_12291) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_12283 := saved_node_12283 child hChild
      have hLift : ((saved_rows_12283).map (prependEndpoint 5)).all
          (fun result => decide (result∈saved_rows_12291))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 5 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_12290 := saved_node_12290 child hChild
      have hLift : ((saved_rows_12290).map (prependEndpoint 5)).all
          (fun result => decide (result∈saved_rows_12291))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 5 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [10,13,5,15,9,3,9] [] 1 0 0 1 8
    [(5,1,0),(5,1,1)] (fun result => result∈saved_rows_12291)
    UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1265 hChildren result hResult

def saved_rows_12299 : List EndpointRow := [([11,3,7,9,12,16,4,4],1,0),([11,3,7,9,12,16,9,4],0,0),([11,3,7,9,12,16,9,9],0,0),([11,3,7,14,12,6,4,9],1,0),([11,3,7,14,12,6,4,14],1,0),([11,7,17,14,2,6,9,9],1,0),([11,7,17,14,2,6,9,14],1,0),([11,7,17,14,2,6,14,14],0,0)]

theorem saved_node_12299 :
    PlainNodeCoverage [10,10,13,5,15,9,3,9] [] 1 1 1 0 6 saved_rows_12299 := by
  have hChildren : ∀ e, e∈[(11,0,0),(11,0,1)] →
      PrefixTransitionCover [10,13,5,15,9,3,9] [] 1 1
        (fun result => result∈saved_rows_12299) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_12295 := saved_node_12295 child hChild
      have hLift : ((saved_rows_12295).map (prependEndpoint 11)).all
          (fun result => decide (result∈saved_rows_12299))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 11 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_12298 := saved_node_12298 child hChild
      have hLift : ((saved_rows_12298).map (prependEndpoint 11)).all
          (fun result => decide (result∈saved_rows_12299))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 11 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [10,13,5,15,9,3,9] [] 1 1 1 0 6
    [(11,0,0),(11,0,1)] (fun result => result∈saved_rows_12299)
    UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1267 hChildren result hResult

def saved_rows_12306 : List EndpointRow := [([15,13,7,4,12,16,4,4],1,0),([15,13,7,4,12,16,9,4],0,0),([15,13,7,4,12,16,9,9],0,0),([15,17,17,4,2,16,14,4],0,0),([15,17,17,4,2,16,14,9],0,0),([15,17,17,9,2,6,9,9],1,0),([15,17,17,9,2,6,9,14],1,0),([15,17,17,9,2,6,14,14],0,0)]

theorem saved_node_12306 :
    PlainNodeCoverage [10,10,13,5,15,9,3,9] [] 1 1 1 1 7 saved_rows_12306 := by
  have hChildren : ∀ e, e∈[(15,1,0),(15,1,1)] →
      PrefixTransitionCover [10,13,5,15,9,3,9] [] 1 1
        (fun result => result∈saved_rows_12306) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_12302 := saved_node_12302 child hChild
      have hLift : ((saved_rows_12302).map (prependEndpoint 15)).all
          (fun result => decide (result∈saved_rows_12306))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 15 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_12305 := saved_node_12305 child hChild
      have hLift : ((saved_rows_12305).map (prependEndpoint 15)).all
          (fun result => decide (result∈saved_rows_12306))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 15 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [10,13,5,15,9,3,9] [] 1 1 1 1 7
    [(15,1,0),(15,1,1)] (fun result => result∈saved_rows_12306)
    UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1268 hChildren result hResult

def saved_rows_12292 : List EndpointRow := [([13,1,3,17,14,2,6,9,9],1,0),([13,1,3,17,14,2,6,9,14],1,0),([13,1,3,17,14,2,6,14,14],0,0),([13,1,8,7,9,12,16,4,4],1,0),([13,1,8,7,9,12,16,9,4],0,0),([13,1,8,7,9,12,16,9,9],0,0),([13,1,8,7,14,12,6,4,9],1,0),([13,1,8,7,14,12,6,4,14],1,0),([13,5,13,17,4,2,16,14,4],0,0),([13,5,13,17,4,2,16,14,9],0,0),([13,5,13,17,9,2,6,9,9],1,0),([13,5,13,17,9,2,6,9,14],1,0),([13,5,13,17,9,2,6,14,14],0,0),([13,5,18,7,4,12,16,4,4],1,0),([13,5,18,7,4,12,16,9,4],0,0),([13,5,18,7,4,12,16,9,9],0,0)]

theorem saved_node_12292 :
    PlainNodeCoverage [7,10,10,13,5,15,9,3,9] [] 1 0 1 0 0 saved_rows_12292 := by
  have hChildren : ∀ e, e∈[(13,0,0),(13,0,1)] →
      PrefixTransitionCover [10,10,13,5,15,9,3,9] [] 1 0
        (fun result => result∈saved_rows_12292) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_12271 := saved_node_12271 child hChild
      have hLift : ((saved_rows_12271).map (prependEndpoint 13)).all
          (fun result => decide (result∈saved_rows_12292))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 13 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_12291 := saved_node_12291 child hChild
      have hLift : ((saved_rows_12291).map (prependEndpoint 13)).all
          (fun result => decide (result∈saved_rows_12292))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 13 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 7 [10,10,13,5,15,9,3,9] [] 1 0 1 0 0
    [(13,0,0),(13,0,1)] (fun result => result∈saved_rows_12292)
    UniformCapLeftTailDynamics.Q7Query2475Cells03.cell_178 hChildren result hResult

def saved_rows_12307 : List EndpointRow := [([17,11,3,7,9,12,16,4,4],1,0),([17,11,3,7,9,12,16,9,4],0,0),([17,11,3,7,9,12,16,9,9],0,0),([17,11,3,7,14,12,6,4,9],1,0),([17,11,3,7,14,12,6,4,14],1,0),([17,11,7,17,14,2,6,9,9],1,0),([17,11,7,17,14,2,6,9,14],1,0),([17,11,7,17,14,2,6,14,14],0,0),([17,15,13,7,4,12,16,4,4],1,0),([17,15,13,7,4,12,16,9,4],0,0),([17,15,13,7,4,12,16,9,9],0,0),([17,15,17,17,4,2,16,14,4],0,0),([17,15,17,17,4,2,16,14,9],0,0),([17,15,17,17,9,2,6,9,9],1,0),([17,15,17,17,9,2,6,9,14],1,0),([17,15,17,17,9,2,6,14,14],0,0)]

theorem saved_node_12307 :
    PlainNodeCoverage [7,10,10,13,5,15,9,3,9] [] 1 0 1 1 1 saved_rows_12307 := by
  have hChildren : ∀ e, e∈[(17,1,0),(17,1,1)] →
      PrefixTransitionCover [10,10,13,5,15,9,3,9] [] 1 0
        (fun result => result∈saved_rows_12307) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_12299 := saved_node_12299 child hChild
      have hLift : ((saved_rows_12299).map (prependEndpoint 17)).all
          (fun result => decide (result∈saved_rows_12307))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 17 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_12306 := saved_node_12306 child hChild
      have hLift : ((saved_rows_12306).map (prependEndpoint 17)).all
          (fun result => decide (result∈saved_rows_12307))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 17 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 7 [10,10,13,5,15,9,3,9] [] 1 0 1 1 1
    [(17,1,0),(17,1,1)] (fun result => result∈saved_rows_12307)
    UniformCapLeftTailDynamics.Q7Query2475Cells03.cell_179 hChildren result hResult

def saved_rows_12308 : List EndpointRow := [([9,13,1,3,17,14,2,6,9,9],1,0),([9,13,1,3,17,14,2,6,9,14],1,0),([9,13,1,3,17,14,2,6,14,14],0,0),([9,13,1,8,7,9,12,16,4,4],1,0),([9,13,1,8,7,9,12,16,9,4],0,0),([9,13,1,8,7,9,12,16,9,9],0,0),([9,13,1,8,7,14,12,6,4,9],1,0),([9,13,1,8,7,14,12,6,4,14],1,0),([9,13,5,13,17,4,2,16,14,4],0,0),([9,13,5,13,17,4,2,16,14,9],0,0),([9,13,5,13,17,9,2,6,9,9],1,0),([9,13,5,13,17,9,2,6,9,14],1,0),([9,13,5,13,17,9,2,6,14,14],0,0),([9,13,5,18,7,4,12,16,4,4],1,0),([9,13,5,18,7,4,12,16,9,4],0,0),([9,13,5,18,7,4,12,16,9,9],0,0),([9,17,11,3,7,9,12,16,4,4],1,0),([9,17,11,3,7,9,12,16,9,4],0,0),([9,17,11,3,7,9,12,16,9,9],0,0),([9,17,11,3,7,14,12,6,4,9],1,0),([9,17,11,3,7,14,12,6,4,14],1,0),([9,17,11,7,17,14,2,6,9,9],1,0),([9,17,11,7,17,14,2,6,9,14],1,0),([9,17,11,7,17,14,2,6,14,14],0,0),([9,17,15,13,7,4,12,16,4,4],1,0),([9,17,15,13,7,4,12,16,9,4],0,0),([9,17,15,13,7,4,12,16,9,9],0,0),([9,17,15,17,17,4,2,16,14,4],0,0),([9,17,15,17,17,4,2,16,14,9],0,0),([9,17,15,17,17,9,2,6,9,9],1,0),([9,17,15,17,17,9,2,6,9,14],1,0),([9,17,15,17,17,9,2,6,14,14],0,0)]

theorem saved_node_12308 :
    PlainNodeCoverage [2,7,10,10,13,5,15,9,3,9] [] 1 0 1 0 2 saved_rows_12308 := by
  have hChildren : ∀ e, e∈[(9,1,0),(9,1,1)] →
      PrefixTransitionCover [7,10,10,13,5,15,9,3,9] [] 1 0
        (fun result => result∈saved_rows_12308) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_12292 := saved_node_12292 child hChild
      have hLift : ((saved_rows_12292).map (prependEndpoint 9)).all
          (fun result => decide (result∈saved_rows_12308))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 9 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_12307 := saved_node_12307 child hChild
      have hLift : ((saved_rows_12307).map (prependEndpoint 9)).all
          (fun result => decide (result∈saved_rows_12308))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 9 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 2 [7,10,10,13,5,15,9,3,9] [] 1 0 1 0 2
    [(9,1,0),(9,1,1)] (fun result => result∈saved_rows_12308)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_035 hChildren result hResult

def saved_rows_12309 : List EndpointRow := []

theorem saved_node_12309 :
    PlainNodeCoverage [2,7,10,10,13,5,15,9,3,9] [] 1 0 1 1 3 saved_rows_12309 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [7,10,10,13,5,15,9,3,9] [] 1 0
        (fun result => result∈saved_rows_12309) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 2 [7,10,10,13,5,15,9,3,9] [] 1 0 1 1 3
    [] (fun result => result∈saved_rows_12309)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_036 hChildren result hResult

def savedTarget : List Nat := [2,7,10,10,13,5,15,9,3,9]

def savedRawRows : List EndpointRow := [([9,13,1,3,17,14,2,6,9,9],1,0),([9,13,1,3,17,14,2,6,9,14],1,0),([9,13,1,3,17,14,2,6,14,14],0,0),([9,13,1,8,7,9,12,16,4,4],1,0),([9,13,1,8,7,9,12,16,9,4],0,0),([9,13,1,8,7,9,12,16,9,9],0,0),([9,13,1,8,7,14,12,6,4,9],1,0),([9,13,1,8,7,14,12,6,4,14],1,0),([9,13,5,13,17,4,2,16,14,4],0,0),([9,13,5,13,17,4,2,16,14,9],0,0),([9,13,5,13,17,9,2,6,9,9],1,0),([9,13,5,13,17,9,2,6,9,14],1,0),([9,13,5,13,17,9,2,6,14,14],0,0),([9,13,5,18,7,4,12,16,4,4],1,0),([9,13,5,18,7,4,12,16,9,4],0,0),([9,13,5,18,7,4,12,16,9,9],0,0),([9,17,11,3,7,9,12,16,4,4],1,0),([9,17,11,3,7,9,12,16,9,4],0,0),([9,17,11,3,7,9,12,16,9,9],0,0),([9,17,11,3,7,14,12,6,4,9],1,0),([9,17,11,3,7,14,12,6,4,14],1,0),([9,17,11,7,17,14,2,6,9,9],1,0),([9,17,11,7,17,14,2,6,9,14],1,0),([9,17,11,7,17,14,2,6,14,14],0,0),([9,17,15,13,7,4,12,16,4,4],1,0),([9,17,15,13,7,4,12,16,9,4],0,0),([9,17,15,13,7,4,12,16,9,9],0,0),([9,17,15,17,17,4,2,16,14,4],0,0),([9,17,15,17,17,4,2,16,14,9],0,0),([9,17,15,17,17,9,2,6,9,9],1,0),([9,17,15,17,17,9,2,6,9,14],1,0),([9,17,15,17,17,9,2,6,14,14],0,0)]

theorem saved_raw_coverage :
    ∀ result, result∈invWithPorts savedTarget [] 1 1 2 → result∈savedRawRows := by
  exact inv_with_ports_cover savedTarget [] 1 1 2 (fun result => result∈savedRawRows)
    (by
      intro result hResult
      exact saved_node_12308 result hResult)
    (by
      intro result hResult
      have hEmpty : result∈([] : List EndpointRow) := saved_node_12309 result hResult
      exact False.elim (List.not_mem_nil hEmpty))

def savedOutputs : List EndpointRow := [([9,13,5,13,17,9,2,6,9,9],1,0),([9,13,5,13,17,9,2,6,9,14],1,0),([9,13,5,13,17,9,2,6,14,14],0,0)]

theorem saved_terminal_filter :
    savedRawRows.filter (fun result => terminal16ExactPrefixPossible result.1 6 result.2.1)=savedOutputs := by
  decide +kernel

theorem saved_query1768_coverage :
    FilteredEndpointCoverage savedTarget [] 1 1 2 6 savedOutputs := by
  intro result hResult hTerminal
  have hFiltered : result∈savedRawRows.filter
      (fun entry => terminal16ExactPrefixPossible entry.1 6 entry.2.1) :=
    List.mem_filter.mpr ⟨saved_raw_coverage result hResult,hTerminal⟩
  rw [saved_terminal_filter] at hFiltered
  exact hFiltered


#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_8
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_9
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_10
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_11
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_10958
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_10959
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_10967
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_10983
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_11892
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_11893
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_11895
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_11896
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_11902
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_11903
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_11911
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_11912
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12245
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12246
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12257
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12258
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12262
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12263
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12275
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12276
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12247
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12248
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12259
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12260
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12264
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12265
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12277
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12278
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12249
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12261
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12266
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12279
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12242
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12243
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12250
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12251
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12254
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12255
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12267
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12268
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12272
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12273
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12280
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12281
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12284
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12285
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12287
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12288
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12244
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12252
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12256
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12269
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12274
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12282
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12286
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12289
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12293
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12294
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12296
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12297
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12300
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12301
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12303
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12304
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12253
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12270
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12283
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12290
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12295
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12298
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12302
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12305
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12271
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12291
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12299
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12306
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12292
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12307
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12308
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_node_12309
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_raw_coverage
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_terminal_filter
#print axioms UniformCapLeftTailDynamics.Q11Query1768Coverage.saved_query1768_coverage
end Q11Query1768Coverage
end UniformCapLeftTailDynamics
