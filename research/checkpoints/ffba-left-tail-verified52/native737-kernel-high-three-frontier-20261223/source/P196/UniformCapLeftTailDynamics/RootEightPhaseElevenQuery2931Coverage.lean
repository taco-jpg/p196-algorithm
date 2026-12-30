import P196.UniformCapLeftTailDynamics.RootEightCarryAnnotatedFilteredDAGCoverage
import P196.UniformCapLeftTailDynamics.RootEightClosingSavedEndpointRestrictionLocal02
import P196.UniformCapLeftTailDynamics.RootEightClosingSavedPairThirtySevenEndpointOne
import P196.UniformCapLeftTailDynamics.RootEightPhaseElevenQuery1768Cells
import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenQuery2174Cells02
import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenQuery2174Cells03
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirteenB537Cells
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirteenQuery537Coverage

/-! Complete original saved-node coverage, preserving all root branches, edge order, endpoint pairs and raw alternatives. No inverse is evaluated by a certificate. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open CarryAnnotatedPrefixInverse CarryAnnotatedDAGCoverage
open CarryAnnotatedFilteredDAGCoverage TerminalSixteenExactReversePrefixBounds
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseElevenQuery2931Coverage

def saved_rows_151 : List EndpointRow := [([],1,1)]

def saved_rows_152 : List EndpointRow := [([],1,1)]

def saved_rows_153 : List EndpointRow := [([],0,1)]

def saved_rows_154 : List EndpointRow := [([],0,1)]

def saved_rows_202 : List EndpointRow := []

theorem saved_node_202 :
    PlainNodeCoverage [14] [] 0 1 1 0 3 saved_rows_202 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [] [] 0 1
        (fun result => result∈saved_rows_202) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 14 [] [] 0 1 1 0 3
    [] (fun result => result∈saved_rows_202)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_094 hChildren result hResult

def saved_rows_203 : List EndpointRow := []

theorem saved_node_203 :
    PlainNodeCoverage [14] [] 0 1 1 1 4 saved_rows_203 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [] [] 0 1
        (fun result => result∈saved_rows_203) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 14 [] [] 0 1 1 1 4
    [] (fun result => result∈saved_rows_203)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_095 hChildren result hResult

def saved_rows_204 : List EndpointRow := []

theorem saved_node_204 :
    PlainNodeCoverage [14] [] 0 1 0 0 3 saved_rows_204 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [] [] 0 1
        (fun result => result∈saved_rows_204) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 14 [] [] 0 1 0 0 3
    [] (fun result => result∈saved_rows_204)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_096 hChildren result hResult

def saved_rows_205 : List EndpointRow := []

theorem saved_node_205 :
    PlainNodeCoverage [14] [] 0 1 0 1 4 saved_rows_205 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [] [] 0 1
        (fun result => result∈saved_rows_205) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 14 [] [] 0 1 0 1 4
    [] (fun result => result∈saved_rows_205)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_097 hChildren result hResult

def saved_rows_206 : List EndpointRow := []

theorem saved_node_206 :
    PlainNodeCoverage [14] [] 1 1 1 0 3 saved_rows_206 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [] [] 1 1
        (fun result => result∈saved_rows_206) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 14 [] [] 1 1 1 0 3
    [] (fun result => result∈saved_rows_206)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_098 hChildren result hResult

def saved_rows_207 : List EndpointRow := []

theorem saved_node_207 :
    PlainNodeCoverage [14] [] 1 1 1 1 4 saved_rows_207 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [] [] 1 1
        (fun result => result∈saved_rows_207) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 14 [] [] 1 1 1 1 4
    [] (fun result => result∈saved_rows_207)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_099 hChildren result hResult

def saved_rows_208 : List EndpointRow := []

theorem saved_node_208 :
    PlainNodeCoverage [14] [] 1 1 0 0 3 saved_rows_208 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [] [] 1 1
        (fun result => result∈saved_rows_208) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 14 [] [] 1 1 0 0 3
    [] (fun result => result∈saved_rows_208)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_100 hChildren result hResult

def saved_rows_209 : List EndpointRow := []

theorem saved_node_209 :
    PlainNodeCoverage [14] [] 1 1 0 1 4 saved_rows_209 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [] [] 1 1
        (fun result => result∈saved_rows_209) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 14 [] [] 1 1 0 1 4
    [] (fun result => result∈saved_rows_209)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_101 hChildren result hResult

def saved_rows_210 : List EndpointRow := []

theorem saved_node_210 :
    PlainNodeCoverage [14] [] 1 0 1 0 4 saved_rows_210 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [] [] 1 0
        (fun result => result∈saved_rows_210) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 14 [] [] 1 0 1 0 4
    [] (fun result => result∈saved_rows_210)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0250 hChildren result hResult

def saved_rows_211 : List EndpointRow := [([14],0,1)]

theorem saved_node_211 :
    PlainNodeCoverage [14] [] 1 0 1 1 5 saved_rows_211 := by
  have hChildren : ∀ e, e∈[(14,0,1)] →
      PrefixTransitionCover [] [] 1 0
        (fun result => result∈saved_rows_211) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl
    intro child hChild
    have hMember : child∈saved_rows_154 := UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_3472 child hChild
    have hLift : ((saved_rows_154).map (prependEndpoint 14)).all
        (fun result => decide (result∈saved_rows_211))=true := by decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 14 child)
      (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 14 [] [] 1 0 1 1 5
    [(14,0,1)] (fun result => result∈saved_rows_211)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0252 hChildren result hResult

def saved_rows_212 : List EndpointRow := []

theorem saved_node_212 :
    PlainNodeCoverage [14] [] 0 0 0 0 4 saved_rows_212 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [] [] 0 0
        (fun result => result∈saved_rows_212) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 14 [] [] 0 0 0 0 4
    [] (fun result => result∈saved_rows_212)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0232 hChildren result hResult

def saved_rows_213 : List EndpointRow := [([4],1,1)]

theorem saved_node_213 :
    PlainNodeCoverage [14] [] 0 0 0 1 5 saved_rows_213 := by
  have hChildren : ∀ e, e∈[(4,1,1)] →
      PrefixTransitionCover [] [] 0 0
        (fun result => result∈saved_rows_213) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl
    intro child hChild
    have hMember : child∈saved_rows_151 := UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_3488 child hChild
    have hLift : ((saved_rows_151).map (prependEndpoint 4)).all
        (fun result => decide (result∈saved_rows_213))=true := by decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 4 child)
      (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 14 [] [] 0 0 0 1 5
    [(4,1,1)] (fun result => result∈saved_rows_213)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0234 hChildren result hResult

def saved_rows_214 : List EndpointRow := []

theorem saved_node_214 :
    PlainNodeCoverage [14] [] 0 0 1 0 4 saved_rows_214 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [] [] 0 0
        (fun result => result∈saved_rows_214) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 14 [] [] 0 0 1 0 4
    [] (fun result => result∈saved_rows_214)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0236 hChildren result hResult

def saved_rows_215 : List EndpointRow := [([9],1,1),([14],1,1)]

theorem saved_node_215 :
    PlainNodeCoverage [14] [] 0 0 1 1 5 saved_rows_215 := by
  have hChildren : ∀ e, e∈[(9,1,1),(14,1,1)] →
      PrefixTransitionCover [] [] 0 0
        (fun result => result∈saved_rows_215) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_151 := UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_3488 child hChild
      have hLift : ((saved_rows_151).map (prependEndpoint 9)).all
          (fun result => decide (result∈saved_rows_215))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 9 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_152 := UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_3489 child hChild
      have hLift : ((saved_rows_152).map (prependEndpoint 14)).all
          (fun result => decide (result∈saved_rows_215))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 14 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 14 [] [] 0 0 1 1 5
    [(9,1,1),(14,1,1)] (fun result => result∈saved_rows_215)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0238 hChildren result hResult

def saved_rows_302 : List EndpointRow := []

theorem saved_node_302 :
    PlainNodeCoverage [14] [] 1 0 0 0 4 saved_rows_302 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [] [] 1 0
        (fun result => result∈saved_rows_302) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 14 [] [] 1 0 0 0 4
    [] (fun result => result∈saved_rows_302)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0246 hChildren result hResult

def saved_rows_303 : List EndpointRow := [([4],0,1),([9],0,1)]

theorem saved_node_303 :
    PlainNodeCoverage [14] [] 1 0 0 1 5 saved_rows_303 := by
  have hChildren : ∀ e, e∈[(4,0,1),(9,0,1)] →
      PrefixTransitionCover [] [] 1 0
        (fun result => result∈saved_rows_303) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_153 := UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_3471 child hChild
      have hLift : ((saved_rows_153).map (prependEndpoint 4)).all
          (fun result => decide (result∈saved_rows_303))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 4 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_154 := UniformCapLeftTailDynamics.PhaseThirteenQuery537Coverage.saved_node_3472 child hChild
      have hLift : ((saved_rows_154).map (prependEndpoint 9)).all
          (fun result => decide (result∈saved_rows_303))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 9 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 14 [] [] 1 0 0 1 5
    [(4,0,1),(9,0,1)] (fun result => result∈saved_rows_303)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal02.localEdges_0248 hChildren result hResult

def saved_rows_5156 : List EndpointRow := [([12,4],0,1),([12,9],0,1)]

theorem saved_node_5156 :
    PlainNodeCoverage [10,14] [] 0 0 1 0 6 saved_rows_5156 := by
  have hChildren : ∀ e, e∈[(12,0,0),(12,0,1)] →
      PrefixTransitionCover [14] [] 0 0
        (fun result => result∈saved_rows_5156) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_302 := saved_node_302 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_303 := saved_node_303 child hChild
      have hLift : ((saved_rows_303).map (prependEndpoint 12)).all
          (fun result => decide (result∈saved_rows_5156))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 12 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [14] [] 0 0 1 0 6
    [(12,0,0),(12,0,1)] (fun result => result∈saved_rows_5156)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_102 hChildren result hResult

def saved_rows_5157 : List EndpointRow := []

theorem saved_node_5157 :
    PlainNodeCoverage [10,14] [] 0 0 1 1 7 saved_rows_5157 := by
  have hChildren : ∀ e, e∈[(16,1,0),(16,1,1)] →
      PrefixTransitionCover [14] [] 0 0
        (fun result => result∈saved_rows_5157) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_206 := saved_node_206 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_207 := saved_node_207 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [14] [] 0 0 1 1 7
    [(16,1,0),(16,1,1)] (fun result => result∈saved_rows_5157)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_103 hChildren result hResult

def saved_rows_5159 : List EndpointRow := [([2,4],1,1)]

theorem saved_node_5159 :
    PlainNodeCoverage [10,14] [] 0 1 0 0 5 saved_rows_5159 := by
  have hChildren : ∀ e, e∈[(2,0,0),(2,0,1)] →
      PrefixTransitionCover [14] [] 0 1
        (fun result => result∈saved_rows_5159) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_212 := saved_node_212 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_213 := saved_node_213 child hChild
      have hLift : ((saved_rows_213).map (prependEndpoint 2)).all
          (fun result => decide (result∈saved_rows_5159))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 2 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [14] [] 0 1 0 0 5
    [(2,0,0),(2,0,1)] (fun result => result∈saved_rows_5159)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_104 hChildren result hResult

def saved_rows_5160 : List EndpointRow := []

theorem saved_node_5160 :
    PlainNodeCoverage [10,14] [] 0 1 0 1 6 saved_rows_5160 := by
  have hChildren : ∀ e, e∈[(6,1,0),(6,1,1)] →
      PrefixTransitionCover [14] [] 0 1
        (fun result => result∈saved_rows_5160) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_202 := saved_node_202 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_203 := saved_node_203 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [14] [] 0 1 0 1 6
    [(6,1,0),(6,1,1)] (fun result => result∈saved_rows_5160)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_105 hChildren result hResult

def saved_rows_5164 : List EndpointRow := [([2,4],1,1)]

theorem saved_node_5164 :
    PlainNodeCoverage [10,14] [] 0 0 0 0 6 saved_rows_5164 := by
  have hChildren : ∀ e, e∈[(2,0,0),(2,0,1)] →
      PrefixTransitionCover [14] [] 0 0
        (fun result => result∈saved_rows_5164) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_212 := saved_node_212 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_213 := saved_node_213 child hChild
      have hLift : ((saved_rows_213).map (prependEndpoint 2)).all
          (fun result => decide (result∈saved_rows_5164))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 2 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [14] [] 0 0 0 0 6
    [(2,0,0),(2,0,1)] (fun result => result∈saved_rows_5164)
    UniformCapLeftTailDynamics.Q7Query2174Cells02.cell_083 hChildren result hResult

def saved_rows_5165 : List EndpointRow := []

theorem saved_node_5165 :
    PlainNodeCoverage [10,14] [] 0 0 0 1 7 saved_rows_5165 := by
  have hChildren : ∀ e, e∈[(6,1,0),(6,1,1)] →
      PrefixTransitionCover [14] [] 0 0
        (fun result => result∈saved_rows_5165) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_202 := saved_node_202 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_203 := saved_node_203 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [14] [] 0 0 0 1 7
    [(6,1,0),(6,1,1)] (fun result => result∈saved_rows_5165)
    UniformCapLeftTailDynamics.Q7Query2174Cells02.cell_084 hChildren result hResult

def saved_rows_5167 : List EndpointRow := [([12,4],0,1),([12,9],0,1)]

theorem saved_node_5167 :
    PlainNodeCoverage [10,14] [] 0 1 1 0 5 saved_rows_5167 := by
  have hChildren : ∀ e, e∈[(12,0,0),(12,0,1)] →
      PrefixTransitionCover [14] [] 0 1
        (fun result => result∈saved_rows_5167) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_302 := saved_node_302 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_303 := saved_node_303 child hChild
      have hLift : ((saved_rows_303).map (prependEndpoint 12)).all
          (fun result => decide (result∈saved_rows_5167))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 12 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [14] [] 0 1 1 0 5
    [(12,0,0),(12,0,1)] (fun result => result∈saved_rows_5167)
    UniformCapLeftTailDynamics.Q7Query2174Cells02.cell_086 hChildren result hResult

def saved_rows_5168 : List EndpointRow := []

theorem saved_node_5168 :
    PlainNodeCoverage [10,14] [] 0 1 1 1 6 saved_rows_5168 := by
  have hChildren : ∀ e, e∈[(16,1,0),(16,1,1)] →
      PrefixTransitionCover [14] [] 0 1
        (fun result => result∈saved_rows_5168) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_206 := saved_node_206 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_207 := saved_node_207 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [14] [] 0 1 1 1 6
    [(16,1,0),(16,1,1)] (fun result => result∈saved_rows_5168)
    UniformCapLeftTailDynamics.Q7Query2174Cells02.cell_087 hChildren result hResult

def saved_rows_5171 : List EndpointRow := [([1,9],1,1),([1,14],1,1)]

theorem saved_node_5171 :
    PlainNodeCoverage [10,14] [] 1 0 0 0 6 saved_rows_5171 := by
  have hChildren : ∀ e, e∈[(1,1,0),(1,1,1)] →
      PrefixTransitionCover [14] [] 1 0
        (fun result => result∈saved_rows_5171) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_214 := saved_node_214 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_215 := saved_node_215 child hChild
      have hLift : ((saved_rows_215).map (prependEndpoint 1)).all
          (fun result => decide (result∈saved_rows_5171))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 1 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [14] [] 1 0 0 0 6
    [(1,1,0),(1,1,1)] (fun result => result∈saved_rows_5171)
    UniformCapLeftTailDynamics.Q7Query2174Cells02.cell_077 hChildren result hResult

def saved_rows_5172 : List EndpointRow := []

theorem saved_node_5172 :
    PlainNodeCoverage [10,14] [] 1 0 0 1 7 saved_rows_5172 := by
  have hChildren : ∀ e, e∈[(6,0,0),(6,0,1)] →
      PrefixTransitionCover [14] [] 1 0
        (fun result => result∈saved_rows_5172) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_204 := saved_node_204 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_205 := saved_node_205 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [14] [] 1 0 0 1 7
    [(6,0,0),(6,0,1)] (fun result => result∈saved_rows_5172)
    UniformCapLeftTailDynamics.Q7Query2174Cells02.cell_078 hChildren result hResult

def saved_rows_5174 : List EndpointRow := [([11,14],0,1)]

theorem saved_node_5174 :
    PlainNodeCoverage [10,14] [] 1 1 1 0 5 saved_rows_5174 := by
  have hChildren : ∀ e, e∈[(11,1,0),(11,1,1)] →
      PrefixTransitionCover [14] [] 1 1
        (fun result => result∈saved_rows_5174) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_210 := saved_node_210 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_211 := saved_node_211 child hChild
      have hLift : ((saved_rows_211).map (prependEndpoint 11)).all
          (fun result => decide (result∈saved_rows_5174))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 11 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [14] [] 1 1 1 0 5
    [(11,1,0),(11,1,1)] (fun result => result∈saved_rows_5174)
    UniformCapLeftTailDynamics.Q7Query2174Cells02.cell_080 hChildren result hResult

def saved_rows_5175 : List EndpointRow := []

theorem saved_node_5175 :
    PlainNodeCoverage [10,14] [] 1 1 1 1 6 saved_rows_5175 := by
  have hChildren : ∀ e, e∈[(16,0,0),(16,0,1)] →
      PrefixTransitionCover [14] [] 1 1
        (fun result => result∈saved_rows_5175) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_208 := saved_node_208 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_209 := saved_node_209 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [14] [] 1 1 1 1 6
    [(16,0,0),(16,0,1)] (fun result => result∈saved_rows_5175)
    UniformCapLeftTailDynamics.Q7Query2174Cells02.cell_081 hChildren result hResult

def saved_rows_5190 : List EndpointRow := [([11,14],0,1)]

theorem saved_node_5190 :
    PlainNodeCoverage [10,14] [] 1 0 1 0 6 saved_rows_5190 := by
  have hChildren : ∀ e, e∈[(11,1,0),(11,1,1)] →
      PrefixTransitionCover [14] [] 1 0
        (fun result => result∈saved_rows_5190) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_210 := saved_node_210 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_211 := saved_node_211 child hChild
      have hLift : ((saved_rows_211).map (prependEndpoint 11)).all
          (fun result => decide (result∈saved_rows_5190))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 11 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [14] [] 1 0 1 0 6
    [(11,1,0),(11,1,1)] (fun result => result∈saved_rows_5190)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_106 hChildren result hResult

def saved_rows_5191 : List EndpointRow := []

theorem saved_node_5191 :
    PlainNodeCoverage [10,14] [] 1 0 1 1 7 saved_rows_5191 := by
  have hChildren : ∀ e, e∈[(16,0,0),(16,0,1)] →
      PrefixTransitionCover [14] [] 1 0
        (fun result => result∈saved_rows_5191) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_208 := saved_node_208 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_209 := saved_node_209 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [14] [] 1 0 1 1 7
    [(16,0,0),(16,0,1)] (fun result => result∈saved_rows_5191)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_107 hChildren result hResult

def saved_rows_5193 : List EndpointRow := [([1,9],1,1),([1,14],1,1)]

theorem saved_node_5193 :
    PlainNodeCoverage [10,14] [] 1 1 0 0 5 saved_rows_5193 := by
  have hChildren : ∀ e, e∈[(1,1,0),(1,1,1)] →
      PrefixTransitionCover [14] [] 1 1
        (fun result => result∈saved_rows_5193) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_214 := saved_node_214 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_215 := saved_node_215 child hChild
      have hLift : ((saved_rows_215).map (prependEndpoint 1)).all
          (fun result => decide (result∈saved_rows_5193))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 1 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [14] [] 1 1 0 0 5
    [(1,1,0),(1,1,1)] (fun result => result∈saved_rows_5193)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_108 hChildren result hResult

def saved_rows_5194 : List EndpointRow := []

theorem saved_node_5194 :
    PlainNodeCoverage [10,14] [] 1 1 0 1 6 saved_rows_5194 := by
  have hChildren : ∀ e, e∈[(6,0,0),(6,0,1)] →
      PrefixTransitionCover [14] [] 1 1
        (fun result => result∈saved_rows_5194) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_204 := saved_node_204 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_205 := saved_node_205 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [14] [] 1 1 0 1 6
    [(6,0,0),(6,0,1)] (fun result => result∈saved_rows_5194)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_109 hChildren result hResult

def saved_rows_5313 : List EndpointRow := [([2,12,4],0,1),([2,12,9],0,1)]

theorem saved_node_5313 :
    PlainNodeCoverage [13,10,14] [] 1 0 0 0 7 saved_rows_5313 := by
  have hChildren : ∀ e, e∈[(2,1,0),(2,1,1)] →
      PrefixTransitionCover [10,14] [] 1 0
        (fun result => result∈saved_rows_5313) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5156 := saved_node_5156 child hChild
      have hLift : ((saved_rows_5156).map (prependEndpoint 2)).all
          (fun result => decide (result∈saved_rows_5313))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 2 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5157 := saved_node_5157 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [10,14] [] 1 0 0 0 7
    [(2,1,0),(2,1,1)] (fun result => result∈saved_rows_5313)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_031 hChildren result hResult

def saved_rows_5314 : List EndpointRow := [([7,2,4],1,1)]

theorem saved_node_5314 :
    PlainNodeCoverage [13,10,14] [] 1 0 0 1 8 saved_rows_5314 := by
  have hChildren : ∀ e, e∈[(7,0,0),(7,0,1)] →
      PrefixTransitionCover [10,14] [] 1 0
        (fun result => result∈saved_rows_5314) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5159 := saved_node_5159 child hChild
      have hLift : ((saved_rows_5159).map (prependEndpoint 7)).all
          (fun result => decide (result∈saved_rows_5314))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 7 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5160 := saved_node_5160 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [10,14] [] 1 0 0 1 8
    [(7,0,0),(7,0,1)] (fun result => result∈saved_rows_5314)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_032 hChildren result hResult

def saved_rows_5316 : List EndpointRow := [([12,11,14],0,1)]

theorem saved_node_5316 :
    PlainNodeCoverage [13,10,14] [] 1 1 1 0 6 saved_rows_5316 := by
  have hChildren : ∀ e, e∈[(12,1,0),(12,1,1)] →
      PrefixTransitionCover [10,14] [] 1 1
        (fun result => result∈saved_rows_5316) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5190 := saved_node_5190 child hChild
      have hLift : ((saved_rows_5190).map (prependEndpoint 12)).all
          (fun result => decide (result∈saved_rows_5316))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 12 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5191 := saved_node_5191 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [10,14] [] 1 1 1 0 6
    [(12,1,0),(12,1,1)] (fun result => result∈saved_rows_5316)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_033 hChildren result hResult

def saved_rows_5317 : List EndpointRow := [([17,1,9],1,1),([17,1,14],1,1)]

theorem saved_node_5317 :
    PlainNodeCoverage [13,10,14] [] 1 1 1 1 7 saved_rows_5317 := by
  have hChildren : ∀ e, e∈[(17,0,0),(17,0,1)] →
      PrefixTransitionCover [10,14] [] 1 1
        (fun result => result∈saved_rows_5317) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5193 := saved_node_5193 child hChild
      have hLift : ((saved_rows_5193).map (prependEndpoint 17)).all
          (fun result => decide (result∈saved_rows_5317))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 17 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5194 := saved_node_5194 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [10,14] [] 1 1 1 1 7
    [(17,0,0),(17,0,1)] (fun result => result∈saved_rows_5317)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_034 hChildren result hResult

def saved_rows_5320 : List EndpointRow := [([3,2,4],1,1)]

theorem saved_node_5320 :
    PlainNodeCoverage [13,10,14] [] 0 0 0 0 7 saved_rows_5320 := by
  have hChildren : ∀ e, e∈[(3,0,0),(3,0,1)] →
      PrefixTransitionCover [10,14] [] 0 0
        (fun result => result∈saved_rows_5320) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5164 := saved_node_5164 child hChild
      have hLift : ((saved_rows_5164).map (prependEndpoint 3)).all
          (fun result => decide (result∈saved_rows_5320))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 3 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5165 := saved_node_5165 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [10,14] [] 0 0 0 0 7
    [(3,0,0),(3,0,1)] (fun result => result∈saved_rows_5320)
    UniformCapLeftTailDynamics.Q7Query2174Cells03.cell_196 hChildren result hResult

def saved_rows_5321 : List EndpointRow := [([7,12,4],0,1),([7,12,9],0,1)]

theorem saved_node_5321 :
    PlainNodeCoverage [13,10,14] [] 0 0 0 1 8 saved_rows_5321 := by
  have hChildren : ∀ e, e∈[(7,1,0),(7,1,1)] →
      PrefixTransitionCover [10,14] [] 0 0
        (fun result => result∈saved_rows_5321) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5167 := saved_node_5167 child hChild
      have hLift : ((saved_rows_5167).map (prependEndpoint 7)).all
          (fun result => decide (result∈saved_rows_5321))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 7 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5168 := saved_node_5168 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [10,14] [] 0 0 0 1 8
    [(7,1,0),(7,1,1)] (fun result => result∈saved_rows_5321)
    UniformCapLeftTailDynamics.Q7Query2174Cells03.cell_211 hChildren result hResult

def saved_rows_5323 : List EndpointRow := [([13,1,9],1,1),([13,1,14],1,1)]

theorem saved_node_5323 :
    PlainNodeCoverage [13,10,14] [] 0 1 1 0 6 saved_rows_5323 := by
  have hChildren : ∀ e, e∈[(13,0,0),(13,0,1)] →
      PrefixTransitionCover [10,14] [] 0 1
        (fun result => result∈saved_rows_5323) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5171 := saved_node_5171 child hChild
      have hLift : ((saved_rows_5171).map (prependEndpoint 13)).all
          (fun result => decide (result∈saved_rows_5323))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 13 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5172 := saved_node_5172 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [10,14] [] 0 1 1 0 6
    [(13,0,0),(13,0,1)] (fun result => result∈saved_rows_5323)
    UniformCapLeftTailDynamics.Q7Query2174Cells03.cell_219 hChildren result hResult

def saved_rows_5324 : List EndpointRow := [([17,11,14],0,1)]

theorem saved_node_5324 :
    PlainNodeCoverage [13,10,14] [] 0 1 1 1 7 saved_rows_5324 := by
  have hChildren : ∀ e, e∈[(17,1,0),(17,1,1)] →
      PrefixTransitionCover [10,14] [] 0 1
        (fun result => result∈saved_rows_5324) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5174 := saved_node_5174 child hChild
      have hLift : ((saved_rows_5174).map (prependEndpoint 17)).all
          (fun result => decide (result∈saved_rows_5324))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 17 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5175 := saved_node_5175 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [10,14] [] 0 1 1 1 7
    [(17,1,0),(17,1,1)] (fun result => result∈saved_rows_5324)
    UniformCapLeftTailDynamics.Q7Query2174Cells03.cell_226 hChildren result hResult

def saved_rows_5328 : List EndpointRow := [([12,11,14],0,1)]

theorem saved_node_5328 :
    PlainNodeCoverage [13,10,14] [] 1 0 1 0 7 saved_rows_5328 := by
  have hChildren : ∀ e, e∈[(12,1,0),(12,1,1)] →
      PrefixTransitionCover [10,14] [] 1 0
        (fun result => result∈saved_rows_5328) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5190 := saved_node_5190 child hChild
      have hLift : ((saved_rows_5190).map (prependEndpoint 12)).all
          (fun result => decide (result∈saved_rows_5328))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 12 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5191 := saved_node_5191 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [10,14] [] 1 0 1 0 7
    [(12,1,0),(12,1,1)] (fun result => result∈saved_rows_5328)
    UniformCapLeftTailDynamics.Q7Query2174Cells02.cell_076 hChildren result hResult

def saved_rows_5329 : List EndpointRow := [([17,1,9],1,1),([17,1,14],1,1)]

theorem saved_node_5329 :
    PlainNodeCoverage [13,10,14] [] 1 0 1 1 8 saved_rows_5329 := by
  have hChildren : ∀ e, e∈[(17,0,0),(17,0,1)] →
      PrefixTransitionCover [10,14] [] 1 0
        (fun result => result∈saved_rows_5329) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5193 := saved_node_5193 child hChild
      have hLift : ((saved_rows_5193).map (prependEndpoint 17)).all
          (fun result => decide (result∈saved_rows_5329))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 17 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5194 := saved_node_5194 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [10,14] [] 1 0 1 1 8
    [(17,0,0),(17,0,1)] (fun result => result∈saved_rows_5329)
    UniformCapLeftTailDynamics.Q7Query2174Cells02.cell_089 hChildren result hResult

def saved_rows_5331 : List EndpointRow := [([2,12,4],0,1),([2,12,9],0,1)]

theorem saved_node_5331 :
    PlainNodeCoverage [13,10,14] [] 1 1 0 0 6 saved_rows_5331 := by
  have hChildren : ∀ e, e∈[(2,1,0),(2,1,1)] →
      PrefixTransitionCover [10,14] [] 1 1
        (fun result => result∈saved_rows_5331) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5156 := saved_node_5156 child hChild
      have hLift : ((saved_rows_5156).map (prependEndpoint 2)).all
          (fun result => decide (result∈saved_rows_5331))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 2 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5157 := saved_node_5157 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [10,14] [] 1 1 0 0 6
    [(2,1,0),(2,1,1)] (fun result => result∈saved_rows_5331)
    UniformCapLeftTailDynamics.Q7Query2174Cells02.cell_095 hChildren result hResult

def saved_rows_5332 : List EndpointRow := [([7,2,4],1,1)]

theorem saved_node_5332 :
    PlainNodeCoverage [13,10,14] [] 1 1 0 1 7 saved_rows_5332 := by
  have hChildren : ∀ e, e∈[(7,0,0),(7,0,1)] →
      PrefixTransitionCover [10,14] [] 1 1
        (fun result => result∈saved_rows_5332) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5159 := saved_node_5159 child hChild
      have hLift : ((saved_rows_5159).map (prependEndpoint 7)).all
          (fun result => decide (result∈saved_rows_5332))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 7 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5160 := saved_node_5160 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [10,14] [] 1 1 0 1 7
    [(7,0,0),(7,0,1)] (fun result => result∈saved_rows_5332)
    UniformCapLeftTailDynamics.Q7Query2174Cells02.cell_100 hChildren result hResult

def saved_rows_5335 : List EndpointRow := [([13,1,9],1,1),([13,1,14],1,1)]

theorem saved_node_5335 :
    PlainNodeCoverage [13,10,14] [] 0 0 1 0 7 saved_rows_5335 := by
  have hChildren : ∀ e, e∈[(13,0,0),(13,0,1)] →
      PrefixTransitionCover [10,14] [] 0 0
        (fun result => result∈saved_rows_5335) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5171 := saved_node_5171 child hChild
      have hLift : ((saved_rows_5171).map (prependEndpoint 13)).all
          (fun result => decide (result∈saved_rows_5335))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 13 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5172 := saved_node_5172 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [10,14] [] 0 0 1 0 7
    [(13,0,0),(13,0,1)] (fun result => result∈saved_rows_5335)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_005 hChildren result hResult

def saved_rows_5336 : List EndpointRow := [([17,11,14],0,1)]

theorem saved_node_5336 :
    PlainNodeCoverage [13,10,14] [] 0 0 1 1 8 saved_rows_5336 := by
  have hChildren : ∀ e, e∈[(17,1,0),(17,1,1)] →
      PrefixTransitionCover [10,14] [] 0 0
        (fun result => result∈saved_rows_5336) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5174 := saved_node_5174 child hChild
      have hLift : ((saved_rows_5174).map (prependEndpoint 17)).all
          (fun result => decide (result∈saved_rows_5336))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 17 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5175 := saved_node_5175 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [10,14] [] 0 0 1 1 8
    [(17,1,0),(17,1,1)] (fun result => result∈saved_rows_5336)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_010 hChildren result hResult

def saved_rows_5338 : List EndpointRow := [([3,2,4],1,1)]

theorem saved_node_5338 :
    PlainNodeCoverage [13,10,14] [] 0 1 0 0 6 saved_rows_5338 := by
  have hChildren : ∀ e, e∈[(3,0,0),(3,0,1)] →
      PrefixTransitionCover [10,14] [] 0 1
        (fun result => result∈saved_rows_5338) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5164 := saved_node_5164 child hChild
      have hLift : ((saved_rows_5164).map (prependEndpoint 3)).all
          (fun result => decide (result∈saved_rows_5338))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 3 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5165 := saved_node_5165 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [10,14] [] 0 1 0 0 6
    [(3,0,0),(3,0,1)] (fun result => result∈saved_rows_5338)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_013 hChildren result hResult

def saved_rows_5339 : List EndpointRow := [([7,12,4],0,1),([7,12,9],0,1)]

theorem saved_node_5339 :
    PlainNodeCoverage [13,10,14] [] 0 1 0 1 7 saved_rows_5339 := by
  have hChildren : ∀ e, e∈[(7,1,0),(7,1,1)] →
      PrefixTransitionCover [10,14] [] 0 1
        (fun result => result∈saved_rows_5339) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5167 := saved_node_5167 child hChild
      have hLift : ((saved_rows_5167).map (prependEndpoint 7)).all
          (fun result => decide (result∈saved_rows_5339))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 7 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5168 := saved_node_5168 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 13 [10,14] [] 0 1 0 1 7
    [(7,1,0),(7,1,1)] (fun result => result∈saved_rows_5339)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_020 hChildren result hResult

def saved_rows_5315 : List EndpointRow := [([13,2,12,4],0,1),([13,2,12,9],0,1),([13,7,2,4],1,1)]

theorem saved_node_5315 :
    PlainNodeCoverage [8,13,10,14] [] 1 0 1 0 1 saved_rows_5315 := by
  have hChildren : ∀ e, e∈[(13,0,0),(13,0,1)] →
      PrefixTransitionCover [13,10,14] [] 1 0
        (fun result => result∈saved_rows_5315) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5313 := saved_node_5313 child hChild
      have hLift : ((saved_rows_5313).map (prependEndpoint 13)).all
          (fun result => decide (result∈saved_rows_5315))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 13 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5314 := saved_node_5314 child hChild
      have hLift : ((saved_rows_5314).map (prependEndpoint 13)).all
          (fun result => decide (result∈saved_rows_5315))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 13 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 8 [13,10,14] [] 1 0 1 0 1
    [(13,0,0),(13,0,1)] (fun result => result∈saved_rows_5315)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_110 hChildren result hResult

def saved_rows_5318 : List EndpointRow := [([17,12,11,14],0,1),([17,17,1,9],1,1),([17,17,1,14],1,1)]

theorem saved_node_5318 :
    PlainNodeCoverage [8,13,10,14] [] 1 0 1 1 2 saved_rows_5318 := by
  have hChildren : ∀ e, e∈[(17,1,0),(17,1,1)] →
      PrefixTransitionCover [13,10,14] [] 1 0
        (fun result => result∈saved_rows_5318) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5316 := saved_node_5316 child hChild
      have hLift : ((saved_rows_5316).map (prependEndpoint 17)).all
          (fun result => decide (result∈saved_rows_5318))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 17 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5317 := saved_node_5317 child hChild
      have hLift : ((saved_rows_5317).map (prependEndpoint 17)).all
          (fun result => decide (result∈saved_rows_5318))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 17 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 8 [13,10,14] [] 1 0 1 1 2
    [(17,1,0),(17,1,1)] (fun result => result∈saved_rows_5318)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_111 hChildren result hResult

def saved_rows_5322 : List EndpointRow := [([3,3,2,4],1,1),([3,7,12,4],0,1),([3,7,12,9],0,1)]

theorem saved_node_5322 :
    PlainNodeCoverage [8,13,10,14] [] 1 1 0 0 0 saved_rows_5322 := by
  have hChildren : ∀ e, e∈[(3,0,0),(3,0,1)] →
      PrefixTransitionCover [13,10,14] [] 1 1
        (fun result => result∈saved_rows_5322) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5320 := saved_node_5320 child hChild
      have hLift : ((saved_rows_5320).map (prependEndpoint 3)).all
          (fun result => decide (result∈saved_rows_5322))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 3 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5321 := saved_node_5321 child hChild
      have hLift : ((saved_rows_5321).map (prependEndpoint 3)).all
          (fun result => decide (result∈saved_rows_5322))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 3 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 8 [13,10,14] [] 1 1 0 0 0
    [(3,0,0),(3,0,1)] (fun result => result∈saved_rows_5322)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_112 hChildren result hResult

def saved_rows_5325 : List EndpointRow := [([7,13,1,9],1,1),([7,13,1,14],1,1),([7,17,11,14],0,1)]

theorem saved_node_5325 :
    PlainNodeCoverage [8,13,10,14] [] 1 1 0 1 1 saved_rows_5325 := by
  have hChildren : ∀ e, e∈[(7,1,0),(7,1,1)] →
      PrefixTransitionCover [13,10,14] [] 1 1
        (fun result => result∈saved_rows_5325) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5323 := saved_node_5323 child hChild
      have hLift : ((saved_rows_5323).map (prependEndpoint 7)).all
          (fun result => decide (result∈saved_rows_5325))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 7 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5324 := saved_node_5324 child hChild
      have hLift : ((saved_rows_5324).map (prependEndpoint 7)).all
          (fun result => decide (result∈saved_rows_5325))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 7 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 8 [13,10,14] [] 1 1 0 1 1
    [(7,1,0),(7,1,1)] (fun result => result∈saved_rows_5325)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_113 hChildren result hResult

def saved_rows_5330 : List EndpointRow := [([13,12,11,14],0,1),([13,17,1,9],1,1),([13,17,1,14],1,1)]

theorem saved_node_5330 :
    PlainNodeCoverage [8,13,10,14] [] 0 0 1 0 1 saved_rows_5330 := by
  have hChildren : ∀ e, e∈[(13,1,0),(13,1,1)] →
      PrefixTransitionCover [13,10,14] [] 0 0
        (fun result => result∈saved_rows_5330) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5328 := saved_node_5328 child hChild
      have hLift : ((saved_rows_5328).map (prependEndpoint 13)).all
          (fun result => decide (result∈saved_rows_5330))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 13 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5329 := saved_node_5329 child hChild
      have hLift : ((saved_rows_5329).map (prependEndpoint 13)).all
          (fun result => decide (result∈saved_rows_5330))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 13 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 8 [13,10,14] [] 0 0 1 0 1
    [(13,1,0),(13,1,1)] (fun result => result∈saved_rows_5330)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_114 hChildren result hResult

def saved_rows_5333 : List EndpointRow := [([18,2,12,4],0,1),([18,2,12,9],0,1),([18,7,2,4],1,1)]

theorem saved_node_5333 :
    PlainNodeCoverage [8,13,10,14] [] 0 0 1 1 2 saved_rows_5333 := by
  have hChildren : ∀ e, e∈[(18,0,0),(18,0,1)] →
      PrefixTransitionCover [13,10,14] [] 0 0
        (fun result => result∈saved_rows_5333) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5331 := saved_node_5331 child hChild
      have hLift : ((saved_rows_5331).map (prependEndpoint 18)).all
          (fun result => decide (result∈saved_rows_5333))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 18 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5332 := saved_node_5332 child hChild
      have hLift : ((saved_rows_5332).map (prependEndpoint 18)).all
          (fun result => decide (result∈saved_rows_5333))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 18 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 8 [13,10,14] [] 0 0 1 1 2
    [(18,0,0),(18,0,1)] (fun result => result∈saved_rows_5333)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_115 hChildren result hResult

def saved_rows_5337 : List EndpointRow := [([3,13,1,9],1,1),([3,13,1,14],1,1),([3,17,11,14],0,1)]

theorem saved_node_5337 :
    PlainNodeCoverage [8,13,10,14] [] 0 1 0 0 0 saved_rows_5337 := by
  have hChildren : ∀ e, e∈[(3,1,0),(3,1,1)] →
      PrefixTransitionCover [13,10,14] [] 0 1
        (fun result => result∈saved_rows_5337) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5335 := saved_node_5335 child hChild
      have hLift : ((saved_rows_5335).map (prependEndpoint 3)).all
          (fun result => decide (result∈saved_rows_5337))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 3 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5336 := saved_node_5336 child hChild
      have hLift : ((saved_rows_5336).map (prependEndpoint 3)).all
          (fun result => decide (result∈saved_rows_5337))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 3 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 8 [13,10,14] [] 0 1 0 0 0
    [(3,1,0),(3,1,1)] (fun result => result∈saved_rows_5337)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_116 hChildren result hResult

def saved_rows_5340 : List EndpointRow := [([8,3,2,4],1,1),([8,7,12,4],0,1),([8,7,12,9],0,1)]

theorem saved_node_5340 :
    PlainNodeCoverage [8,13,10,14] [] 0 1 0 1 1 saved_rows_5340 := by
  have hChildren : ∀ e, e∈[(8,0,0),(8,0,1)] →
      PrefixTransitionCover [13,10,14] [] 0 1
        (fun result => result∈saved_rows_5340) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5338 := saved_node_5338 child hChild
      have hLift : ((saved_rows_5338).map (prependEndpoint 8)).all
          (fun result => decide (result∈saved_rows_5340))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 8 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5339 := saved_node_5339 child hChild
      have hLift : ((saved_rows_5339).map (prependEndpoint 8)).all
          (fun result => decide (result∈saved_rows_5340))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 8 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 8 [13,10,14] [] 0 1 0 1 1
    [(8,0,0),(8,0,1)] (fun result => result∈saved_rows_5340)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_117 hChildren result hResult

def saved_rows_5344 : List EndpointRow := [([3,3,2,4],1,1),([3,7,12,4],0,1),([3,7,12,9],0,1)]

theorem saved_node_5344 :
    PlainNodeCoverage [8,13,10,14] [] 1 0 0 0 1 saved_rows_5344 := by
  have hChildren : ∀ e, e∈[(3,0,0),(3,0,1)] →
      PrefixTransitionCover [13,10,14] [] 1 0
        (fun result => result∈saved_rows_5344) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5320 := saved_node_5320 child hChild
      have hLift : ((saved_rows_5320).map (prependEndpoint 3)).all
          (fun result => decide (result∈saved_rows_5344))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 3 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5321 := saved_node_5321 child hChild
      have hLift : ((saved_rows_5321).map (prependEndpoint 3)).all
          (fun result => decide (result∈saved_rows_5344))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 3 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 8 [13,10,14] [] 1 0 0 0 1
    [(3,0,0),(3,0,1)] (fun result => result∈saved_rows_5344)
    UniformCapLeftTailDynamics.Q7Query2174Cells03.cell_212 hChildren result hResult

def saved_rows_5345 : List EndpointRow := [([7,13,1,9],1,1),([7,13,1,14],1,1),([7,17,11,14],0,1)]

theorem saved_node_5345 :
    PlainNodeCoverage [8,13,10,14] [] 1 0 0 1 2 saved_rows_5345 := by
  have hChildren : ∀ e, e∈[(7,1,0),(7,1,1)] →
      PrefixTransitionCover [13,10,14] [] 1 0
        (fun result => result∈saved_rows_5345) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5323 := saved_node_5323 child hChild
      have hLift : ((saved_rows_5323).map (prependEndpoint 7)).all
          (fun result => decide (result∈saved_rows_5345))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 7 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5324 := saved_node_5324 child hChild
      have hLift : ((saved_rows_5324).map (prependEndpoint 7)).all
          (fun result => decide (result∈saved_rows_5345))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 7 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 8 [13,10,14] [] 1 0 0 1 2
    [(7,1,0),(7,1,1)] (fun result => result∈saved_rows_5345)
    UniformCapLeftTailDynamics.Q7Query2174Cells03.cell_227 hChildren result hResult

def saved_rows_5347 : List EndpointRow := [([13,2,12,4],0,1),([13,2,12,9],0,1),([13,7,2,4],1,1)]

theorem saved_node_5347 :
    PlainNodeCoverage [8,13,10,14] [] 1 1 1 0 0 saved_rows_5347 := by
  have hChildren : ∀ e, e∈[(13,0,0),(13,0,1)] →
      PrefixTransitionCover [13,10,14] [] 1 1
        (fun result => result∈saved_rows_5347) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5313 := saved_node_5313 child hChild
      have hLift : ((saved_rows_5313).map (prependEndpoint 13)).all
          (fun result => decide (result∈saved_rows_5347))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 13 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5314 := saved_node_5314 child hChild
      have hLift : ((saved_rows_5314).map (prependEndpoint 13)).all
          (fun result => decide (result∈saved_rows_5347))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 13 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 8 [13,10,14] [] 1 1 1 0 0
    [(13,0,0),(13,0,1)] (fun result => result∈saved_rows_5347)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_118 hChildren result hResult

def saved_rows_5348 : List EndpointRow := [([17,12,11,14],0,1),([17,17,1,9],1,1),([17,17,1,14],1,1)]

theorem saved_node_5348 :
    PlainNodeCoverage [8,13,10,14] [] 1 1 1 1 1 saved_rows_5348 := by
  have hChildren : ∀ e, e∈[(17,1,0),(17,1,1)] →
      PrefixTransitionCover [13,10,14] [] 1 1
        (fun result => result∈saved_rows_5348) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5316 := saved_node_5316 child hChild
      have hLift : ((saved_rows_5316).map (prependEndpoint 17)).all
          (fun result => decide (result∈saved_rows_5348))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 17 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5317 := saved_node_5317 child hChild
      have hLift : ((saved_rows_5317).map (prependEndpoint 17)).all
          (fun result => decide (result∈saved_rows_5348))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 17 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 8 [13,10,14] [] 1 1 1 1 1
    [(17,1,0),(17,1,1)] (fun result => result∈saved_rows_5348)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_119 hChildren result hResult

def saved_rows_5351 : List EndpointRow := [([3,13,1,9],1,1),([3,13,1,14],1,1),([3,17,11,14],0,1)]

theorem saved_node_5351 :
    PlainNodeCoverage [8,13,10,14] [] 0 0 0 0 1 saved_rows_5351 := by
  have hChildren : ∀ e, e∈[(3,1,0),(3,1,1)] →
      PrefixTransitionCover [13,10,14] [] 0 0
        (fun result => result∈saved_rows_5351) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5335 := saved_node_5335 child hChild
      have hLift : ((saved_rows_5335).map (prependEndpoint 3)).all
          (fun result => decide (result∈saved_rows_5351))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 3 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5336 := saved_node_5336 child hChild
      have hLift : ((saved_rows_5336).map (prependEndpoint 3)).all
          (fun result => decide (result∈saved_rows_5351))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 3 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 8 [13,10,14] [] 0 0 0 0 1
    [(3,1,0),(3,1,1)] (fun result => result∈saved_rows_5351)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_120 hChildren result hResult

def saved_rows_5352 : List EndpointRow := [([8,3,2,4],1,1),([8,7,12,4],0,1),([8,7,12,9],0,1)]

theorem saved_node_5352 :
    PlainNodeCoverage [8,13,10,14] [] 0 0 0 1 2 saved_rows_5352 := by
  have hChildren : ∀ e, e∈[(8,0,0),(8,0,1)] →
      PrefixTransitionCover [13,10,14] [] 0 0
        (fun result => result∈saved_rows_5352) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5338 := saved_node_5338 child hChild
      have hLift : ((saved_rows_5338).map (prependEndpoint 8)).all
          (fun result => decide (result∈saved_rows_5352))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 8 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5339 := saved_node_5339 child hChild
      have hLift : ((saved_rows_5339).map (prependEndpoint 8)).all
          (fun result => decide (result∈saved_rows_5352))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 8 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 8 [13,10,14] [] 0 0 0 1 2
    [(8,0,0),(8,0,1)] (fun result => result∈saved_rows_5352)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_121 hChildren result hResult

def saved_rows_5354 : List EndpointRow := [([13,12,11,14],0,1),([13,17,1,9],1,1),([13,17,1,14],1,1)]

theorem saved_node_5354 :
    PlainNodeCoverage [8,13,10,14] [] 0 1 1 0 0 saved_rows_5354 := by
  have hChildren : ∀ e, e∈[(13,1,0),(13,1,1)] →
      PrefixTransitionCover [13,10,14] [] 0 1
        (fun result => result∈saved_rows_5354) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5328 := saved_node_5328 child hChild
      have hLift : ((saved_rows_5328).map (prependEndpoint 13)).all
          (fun result => decide (result∈saved_rows_5354))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 13 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5329 := saved_node_5329 child hChild
      have hLift : ((saved_rows_5329).map (prependEndpoint 13)).all
          (fun result => decide (result∈saved_rows_5354))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 13 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 8 [13,10,14] [] 0 1 1 0 0
    [(13,1,0),(13,1,1)] (fun result => result∈saved_rows_5354)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_122 hChildren result hResult

def saved_rows_5355 : List EndpointRow := [([18,2,12,4],0,1),([18,2,12,9],0,1),([18,7,2,4],1,1)]

theorem saved_node_5355 :
    PlainNodeCoverage [8,13,10,14] [] 0 1 1 1 1 saved_rows_5355 := by
  have hChildren : ∀ e, e∈[(18,0,0),(18,0,1)] →
      PrefixTransitionCover [13,10,14] [] 0 1
        (fun result => result∈saved_rows_5355) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5331 := saved_node_5331 child hChild
      have hLift : ((saved_rows_5331).map (prependEndpoint 18)).all
          (fun result => decide (result∈saved_rows_5355))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 18 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5332 := saved_node_5332 child hChild
      have hLift : ((saved_rows_5332).map (prependEndpoint 18)).all
          (fun result => decide (result∈saved_rows_5355))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 18 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 8 [13,10,14] [] 0 1 1 1 1
    [(18,0,0),(18,0,1)] (fun result => result∈saved_rows_5355)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_123 hChildren result hResult

def saved_rows_5402 : List EndpointRow := [([10,13,2,12,4],0,1),([10,13,2,12,9],0,1),([10,13,7,2,4],1,1),([10,17,12,11,14],0,1),([10,17,17,1,9],1,1),([10,17,17,1,14],1,1)]

theorem saved_node_5402 :
    PlainNodeCoverage [8,8,13,10,14] [] 0 0 1 0 7 saved_rows_5402 := by
  have hChildren : ∀ e, e∈[(10,1,0),(10,1,1)] →
      PrefixTransitionCover [8,13,10,14] [] 0 0
        (fun result => result∈saved_rows_5402) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5315 := saved_node_5315 child hChild
      have hLift : ((saved_rows_5315).map (prependEndpoint 10)).all
          (fun result => decide (result∈saved_rows_5402))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 10 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5318 := saved_node_5318 child hChild
      have hLift : ((saved_rows_5318).map (prependEndpoint 10)).all
          (fun result => decide (result∈saved_rows_5402))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 10 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 8 [8,13,10,14] [] 0 0 1 0 7
    [(10,1,0),(10,1,1)] (fun result => result∈saved_rows_5402)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_126 hChildren result hResult

def saved_rows_5403 : List EndpointRow := [([15,3,3,2,4],1,1),([15,3,7,12,4],0,1),([15,3,7,12,9],0,1),([15,7,13,1,9],1,1),([15,7,13,1,14],1,1),([15,7,17,11,14],0,1)]

theorem saved_node_5403 :
    PlainNodeCoverage [8,8,13,10,14] [] 0 0 1 1 8 saved_rows_5403 := by
  have hChildren : ∀ e, e∈[(15,0,0),(15,0,1)] →
      PrefixTransitionCover [8,13,10,14] [] 0 0
        (fun result => result∈saved_rows_5403) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5322 := saved_node_5322 child hChild
      have hLift : ((saved_rows_5322).map (prependEndpoint 15)).all
          (fun result => decide (result∈saved_rows_5403))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 15 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5325 := saved_node_5325 child hChild
      have hLift : ((saved_rows_5325).map (prependEndpoint 15)).all
          (fun result => decide (result∈saved_rows_5403))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 15 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 8 [8,13,10,14] [] 0 0 1 1 8
    [(15,0,0),(15,0,1)] (fun result => result∈saved_rows_5403)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_127 hChildren result hResult

def saved_rows_5405 : List EndpointRow := [([0,13,12,11,14],0,1),([0,13,17,1,9],1,1),([0,13,17,1,14],1,1),([0,18,2,12,4],0,1),([0,18,2,12,9],0,1),([0,18,7,2,4],1,1)]

theorem saved_node_5405 :
    PlainNodeCoverage [8,8,13,10,14] [] 0 0 0 0 7 saved_rows_5405 := by
  have hChildren : ∀ e, e∈[(0,1,0),(0,1,1)] →
      PrefixTransitionCover [8,13,10,14] [] 0 0
        (fun result => result∈saved_rows_5405) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5330 := saved_node_5330 child hChild
      have hLift : ((saved_rows_5330).map (prependEndpoint 0)).all
          (fun result => decide (result∈saved_rows_5405))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 0 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5333 := saved_node_5333 child hChild
      have hLift : ((saved_rows_5333).map (prependEndpoint 0)).all
          (fun result => decide (result∈saved_rows_5405))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 0 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 8 [8,13,10,14] [] 0 0 0 0 7
    [(0,1,0),(0,1,1)] (fun result => result∈saved_rows_5405)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_128 hChildren result hResult

def saved_rows_5406 : List EndpointRow := [([5,3,13,1,9],1,1),([5,3,13,1,14],1,1),([5,3,17,11,14],0,1),([5,8,3,2,4],1,1),([5,8,7,12,4],0,1),([5,8,7,12,9],0,1)]

theorem saved_node_5406 :
    PlainNodeCoverage [8,8,13,10,14] [] 0 0 0 1 8 saved_rows_5406 := by
  have hChildren : ∀ e, e∈[(5,0,0),(5,0,1)] →
      PrefixTransitionCover [8,13,10,14] [] 0 0
        (fun result => result∈saved_rows_5406) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5337 := saved_node_5337 child hChild
      have hLift : ((saved_rows_5337).map (prependEndpoint 5)).all
          (fun result => decide (result∈saved_rows_5406))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 5 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5340 := saved_node_5340 child hChild
      have hLift : ((saved_rows_5340).map (prependEndpoint 5)).all
          (fun result => decide (result∈saved_rows_5406))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 5 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 8 [8,13,10,14] [] 0 0 0 1 8
    [(5,0,0),(5,0,1)] (fun result => result∈saved_rows_5406)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_129 hChildren result hResult

def saved_rows_5409 : List EndpointRow := [([10,3,3,2,4],1,1),([10,3,7,12,4],0,1),([10,3,7,12,9],0,1),([10,7,13,1,9],1,1),([10,7,13,1,14],1,1),([10,7,17,11,14],0,1)]

theorem saved_node_5409 :
    PlainNodeCoverage [8,8,13,10,14] [] 1 0 1 0 7 saved_rows_5409 := by
  have hChildren : ∀ e, e∈[(10,0,0),(10,0,1)] →
      PrefixTransitionCover [8,13,10,14] [] 1 0
        (fun result => result∈saved_rows_5409) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5344 := saved_node_5344 child hChild
      have hLift : ((saved_rows_5344).map (prependEndpoint 10)).all
          (fun result => decide (result∈saved_rows_5409))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 10 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5345 := saved_node_5345 child hChild
      have hLift : ((saved_rows_5345).map (prependEndpoint 10)).all
          (fun result => decide (result∈saved_rows_5409))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 10 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 8 [8,13,10,14] [] 1 0 1 0 7
    [(10,0,0),(10,0,1)] (fun result => result∈saved_rows_5409)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_131 hChildren result hResult

def saved_rows_5410 : List EndpointRow := [([14,13,2,12,4],0,1),([14,13,2,12,9],0,1),([14,13,7,2,4],1,1),([14,17,12,11,14],0,1),([14,17,17,1,9],1,1),([14,17,17,1,14],1,1)]

theorem saved_node_5410 :
    PlainNodeCoverage [8,8,13,10,14] [] 1 0 1 1 8 saved_rows_5410 := by
  have hChildren : ∀ e, e∈[(14,1,0),(14,1,1)] →
      PrefixTransitionCover [8,13,10,14] [] 1 0
        (fun result => result∈saved_rows_5410) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5347 := saved_node_5347 child hChild
      have hLift : ((saved_rows_5347).map (prependEndpoint 14)).all
          (fun result => decide (result∈saved_rows_5410))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 14 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5348 := saved_node_5348 child hChild
      have hLift : ((saved_rows_5348).map (prependEndpoint 14)).all
          (fun result => decide (result∈saved_rows_5410))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 14 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 8 [8,13,10,14] [] 1 0 1 1 8
    [(14,1,0),(14,1,1)] (fun result => result∈saved_rows_5410)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_132 hChildren result hResult

def saved_rows_5412 : List EndpointRow := [([0,3,13,1,9],1,1),([0,3,13,1,14],1,1),([0,3,17,11,14],0,1),([0,8,3,2,4],1,1),([0,8,7,12,4],0,1),([0,8,7,12,9],0,1)]

theorem saved_node_5412 :
    PlainNodeCoverage [8,8,13,10,14] [] 1 1 0 0 6 saved_rows_5412 := by
  have hChildren : ∀ e, e∈[(0,0,0),(0,0,1)] →
      PrefixTransitionCover [8,13,10,14] [] 1 1
        (fun result => result∈saved_rows_5412) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5351 := saved_node_5351 child hChild
      have hLift : ((saved_rows_5351).map (prependEndpoint 0)).all
          (fun result => decide (result∈saved_rows_5412))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 0 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5352 := saved_node_5352 child hChild
      have hLift : ((saved_rows_5352).map (prependEndpoint 0)).all
          (fun result => decide (result∈saved_rows_5412))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 0 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 8 [8,13,10,14] [] 1 1 0 0 6
    [(0,0,0),(0,0,1)] (fun result => result∈saved_rows_5412)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_133 hChildren result hResult

def saved_rows_5413 : List EndpointRow := [([4,13,12,11,14],0,1),([4,13,17,1,9],1,1),([4,13,17,1,14],1,1),([4,18,2,12,4],0,1),([4,18,2,12,9],0,1),([4,18,7,2,4],1,1)]

theorem saved_node_5413 :
    PlainNodeCoverage [8,8,13,10,14] [] 1 1 0 1 7 saved_rows_5413 := by
  have hChildren : ∀ e, e∈[(4,1,0),(4,1,1)] →
      PrefixTransitionCover [8,13,10,14] [] 1 1
        (fun result => result∈saved_rows_5413) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5354 := saved_node_5354 child hChild
      have hLift : ((saved_rows_5354).map (prependEndpoint 4)).all
          (fun result => decide (result∈saved_rows_5413))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 4 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5355 := saved_node_5355 child hChild
      have hLift : ((saved_rows_5355).map (prependEndpoint 4)).all
          (fun result => decide (result∈saved_rows_5413))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 4 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 8 [8,13,10,14] [] 1 1 0 1 7
    [(4,1,0),(4,1,1)] (fun result => result∈saved_rows_5413)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_134 hChildren result hResult

def saved_rows_5418 : List EndpointRow := [([0,3,13,1,9],1,1),([0,3,13,1,14],1,1),([0,3,17,11,14],0,1),([0,8,3,2,4],1,1),([0,8,7,12,4],0,1),([0,8,7,12,9],0,1)]

theorem saved_node_5418 :
    PlainNodeCoverage [8,8,13,10,14] [] 1 0 0 0 7 saved_rows_5418 := by
  have hChildren : ∀ e, e∈[(0,0,0),(0,0,1)] →
      PrefixTransitionCover [8,13,10,14] [] 1 0
        (fun result => result∈saved_rows_5418) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5351 := saved_node_5351 child hChild
      have hLift : ((saved_rows_5351).map (prependEndpoint 0)).all
          (fun result => decide (result∈saved_rows_5418))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 0 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5352 := saved_node_5352 child hChild
      have hLift : ((saved_rows_5352).map (prependEndpoint 0)).all
          (fun result => decide (result∈saved_rows_5418))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 0 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 8 [8,13,10,14] [] 1 0 0 0 7
    [(0,0,0),(0,0,1)] (fun result => result∈saved_rows_5418)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_138 hChildren result hResult

def saved_rows_5419 : List EndpointRow := [([4,13,12,11,14],0,1),([4,13,17,1,9],1,1),([4,13,17,1,14],1,1),([4,18,2,12,4],0,1),([4,18,2,12,9],0,1),([4,18,7,2,4],1,1)]

theorem saved_node_5419 :
    PlainNodeCoverage [8,8,13,10,14] [] 1 0 0 1 8 saved_rows_5419 := by
  have hChildren : ∀ e, e∈[(4,1,0),(4,1,1)] →
      PrefixTransitionCover [8,13,10,14] [] 1 0
        (fun result => result∈saved_rows_5419) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5354 := saved_node_5354 child hChild
      have hLift : ((saved_rows_5354).map (prependEndpoint 4)).all
          (fun result => decide (result∈saved_rows_5419))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 4 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5355 := saved_node_5355 child hChild
      have hLift : ((saved_rows_5355).map (prependEndpoint 4)).all
          (fun result => decide (result∈saved_rows_5419))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 4 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 8 [8,13,10,14] [] 1 0 0 1 8
    [(4,1,0),(4,1,1)] (fun result => result∈saved_rows_5419)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_139 hChildren result hResult

def saved_rows_5421 : List EndpointRow := [([10,3,3,2,4],1,1),([10,3,7,12,4],0,1),([10,3,7,12,9],0,1),([10,7,13,1,9],1,1),([10,7,13,1,14],1,1),([10,7,17,11,14],0,1)]

theorem saved_node_5421 :
    PlainNodeCoverage [8,8,13,10,14] [] 1 1 1 0 6 saved_rows_5421 := by
  have hChildren : ∀ e, e∈[(10,0,0),(10,0,1)] →
      PrefixTransitionCover [8,13,10,14] [] 1 1
        (fun result => result∈saved_rows_5421) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5344 := saved_node_5344 child hChild
      have hLift : ((saved_rows_5344).map (prependEndpoint 10)).all
          (fun result => decide (result∈saved_rows_5421))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 10 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5345 := saved_node_5345 child hChild
      have hLift : ((saved_rows_5345).map (prependEndpoint 10)).all
          (fun result => decide (result∈saved_rows_5421))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 10 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 8 [8,13,10,14] [] 1 1 1 0 6
    [(10,0,0),(10,0,1)] (fun result => result∈saved_rows_5421)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_140 hChildren result hResult

def saved_rows_5422 : List EndpointRow := [([14,13,2,12,4],0,1),([14,13,2,12,9],0,1),([14,13,7,2,4],1,1),([14,17,12,11,14],0,1),([14,17,17,1,9],1,1),([14,17,17,1,14],1,1)]

theorem saved_node_5422 :
    PlainNodeCoverage [8,8,13,10,14] [] 1 1 1 1 7 saved_rows_5422 := by
  have hChildren : ∀ e, e∈[(14,1,0),(14,1,1)] →
      PrefixTransitionCover [8,13,10,14] [] 1 1
        (fun result => result∈saved_rows_5422) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5347 := saved_node_5347 child hChild
      have hLift : ((saved_rows_5347).map (prependEndpoint 14)).all
          (fun result => decide (result∈saved_rows_5422))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 14 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5348 := saved_node_5348 child hChild
      have hLift : ((saved_rows_5348).map (prependEndpoint 14)).all
          (fun result => decide (result∈saved_rows_5422))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 14 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 8 [8,13,10,14] [] 1 1 1 1 7
    [(14,1,0),(14,1,1)] (fun result => result∈saved_rows_5422)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_141 hChildren result hResult

def saved_rows_5430 : List EndpointRow := [([0,13,12,11,14],0,1),([0,13,17,1,9],1,1),([0,13,17,1,14],1,1),([0,18,2,12,4],0,1),([0,18,2,12,9],0,1),([0,18,7,2,4],1,1)]

theorem saved_node_5430 :
    PlainNodeCoverage [8,8,13,10,14] [] 0 1 0 0 6 saved_rows_5430 := by
  have hChildren : ∀ e, e∈[(0,1,0),(0,1,1)] →
      PrefixTransitionCover [8,13,10,14] [] 0 1
        (fun result => result∈saved_rows_5430) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5330 := saved_node_5330 child hChild
      have hLift : ((saved_rows_5330).map (prependEndpoint 0)).all
          (fun result => decide (result∈saved_rows_5430))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 0 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5333 := saved_node_5333 child hChild
      have hLift : ((saved_rows_5333).map (prependEndpoint 0)).all
          (fun result => decide (result∈saved_rows_5430))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 0 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 8 [8,13,10,14] [] 0 1 0 0 6
    [(0,1,0),(0,1,1)] (fun result => result∈saved_rows_5430)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_146 hChildren result hResult

def saved_rows_5431 : List EndpointRow := [([5,3,13,1,9],1,1),([5,3,13,1,14],1,1),([5,3,17,11,14],0,1),([5,8,3,2,4],1,1),([5,8,7,12,4],0,1),([5,8,7,12,9],0,1)]

theorem saved_node_5431 :
    PlainNodeCoverage [8,8,13,10,14] [] 0 1 0 1 7 saved_rows_5431 := by
  have hChildren : ∀ e, e∈[(5,0,0),(5,0,1)] →
      PrefixTransitionCover [8,13,10,14] [] 0 1
        (fun result => result∈saved_rows_5431) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5337 := saved_node_5337 child hChild
      have hLift : ((saved_rows_5337).map (prependEndpoint 5)).all
          (fun result => decide (result∈saved_rows_5431))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 5 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5340 := saved_node_5340 child hChild
      have hLift : ((saved_rows_5340).map (prependEndpoint 5)).all
          (fun result => decide (result∈saved_rows_5431))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 5 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 8 [8,13,10,14] [] 0 1 0 1 7
    [(5,0,0),(5,0,1)] (fun result => result∈saved_rows_5431)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_147 hChildren result hResult

def saved_rows_5404 : List EndpointRow := [([3,10,13,2,12,4],0,1),([3,10,13,2,12,9],0,1),([3,10,13,7,2,4],1,1),([3,10,17,12,11,14],0,1),([3,10,17,17,1,9],1,1),([3,10,17,17,1,14],1,1),([3,15,3,3,2,4],1,1),([3,15,3,7,12,4],0,1),([3,15,3,7,12,9],0,1),([3,15,7,13,1,9],1,1),([3,15,7,13,1,14],1,1),([3,15,7,17,11,14],0,1)]

theorem saved_node_5404 :
    PlainNodeCoverage [16,8,8,13,10,14] [] 0 0 0 0 9 saved_rows_5404 := by
  have hChildren : ∀ e, e∈[(3,1,0),(3,1,1)] →
      PrefixTransitionCover [8,8,13,10,14] [] 0 0
        (fun result => result∈saved_rows_5404) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5402 := saved_node_5402 child hChild
      have hLift : ((saved_rows_5402).map (prependEndpoint 3)).all
          (fun result => decide (result∈saved_rows_5404))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 3 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5403 := saved_node_5403 child hChild
      have hLift : ((saved_rows_5403).map (prependEndpoint 3)).all
          (fun result => decide (result∈saved_rows_5404))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 3 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 16 [8,8,13,10,14] [] 0 0 0 0 9
    [(3,1,0),(3,1,1)] (fun result => result∈saved_rows_5404)
    UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1247 hChildren result hResult

def saved_rows_5407 : List EndpointRow := [([3,0,13,12,11,14],0,1),([3,0,13,17,1,9],1,1),([3,0,13,17,1,14],1,1),([3,0,18,2,12,4],0,1),([3,0,18,2,12,9],0,1),([3,0,18,7,2,4],1,1),([3,5,3,13,1,9],1,1),([3,5,3,13,1,14],1,1),([3,5,3,17,11,14],0,1),([3,5,8,3,2,4],1,1),([3,5,8,7,12,4],0,1),([3,5,8,7,12,9],0,1)]

theorem saved_node_5407 :
    PlainNodeCoverage [16,8,8,13,10,14] [] 1 0 0 0 9 saved_rows_5407 := by
  have hChildren : ∀ e, e∈[(3,0,0),(3,0,1)] →
      PrefixTransitionCover [8,8,13,10,14] [] 1 0
        (fun result => result∈saved_rows_5407) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5405 := saved_node_5405 child hChild
      have hLift : ((saved_rows_5405).map (prependEndpoint 3)).all
          (fun result => decide (result∈saved_rows_5407))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 3 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5406 := saved_node_5406 child hChild
      have hLift : ((saved_rows_5406).map (prependEndpoint 3)).all
          (fun result => decide (result∈saved_rows_5407))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 3 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 16 [8,8,13,10,14] [] 1 0 0 0 9
    [(3,0,0),(3,0,1)] (fun result => result∈saved_rows_5407)
    UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1250 hChildren result hResult

def saved_rows_5411 : List EndpointRow := [([13,10,3,3,2,4],1,1),([13,10,3,7,12,4],0,1),([13,10,3,7,12,9],0,1),([13,10,7,13,1,9],1,1),([13,10,7,13,1,14],1,1),([13,10,7,17,11,14],0,1),([13,14,13,2,12,4],0,1),([13,14,13,2,12,9],0,1),([13,14,13,7,2,4],1,1),([13,14,17,12,11,14],0,1),([13,14,17,17,1,9],1,1),([13,14,17,17,1,14],1,1)]

theorem saved_node_5411 :
    PlainNodeCoverage [16,8,8,13,10,14] [] 0 1 1 0 8 saved_rows_5411 := by
  have hChildren : ∀ e, e∈[(13,1,0),(13,1,1)] →
      PrefixTransitionCover [8,8,13,10,14] [] 0 1
        (fun result => result∈saved_rows_5411) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5409 := saved_node_5409 child hChild
      have hLift : ((saved_rows_5409).map (prependEndpoint 13)).all
          (fun result => decide (result∈saved_rows_5411))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 13 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5410 := saved_node_5410 child hChild
      have hLift : ((saved_rows_5410).map (prependEndpoint 13)).all
          (fun result => decide (result∈saved_rows_5411))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 13 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 16 [8,8,13,10,14] [] 0 1 1 0 8
    [(13,1,0),(13,1,1)] (fun result => result∈saved_rows_5411)
    UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1252 hChildren result hResult

def saved_rows_5414 : List EndpointRow := [([18,0,3,13,1,9],1,1),([18,0,3,13,1,14],1,1),([18,0,3,17,11,14],0,1),([18,0,8,3,2,4],1,1),([18,0,8,7,12,4],0,1),([18,0,8,7,12,9],0,1),([18,4,13,12,11,14],0,1),([18,4,13,17,1,9],1,1),([18,4,13,17,1,14],1,1),([18,4,18,2,12,4],0,1),([18,4,18,2,12,9],0,1),([18,4,18,7,2,4],1,1)]

theorem saved_node_5414 :
    PlainNodeCoverage [16,8,8,13,10,14] [] 0 1 1 1 9 saved_rows_5414 := by
  have hChildren : ∀ e, e∈[(18,0,0),(18,0,1)] →
      PrefixTransitionCover [8,8,13,10,14] [] 0 1
        (fun result => result∈saved_rows_5414) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5412 := saved_node_5412 child hChild
      have hLift : ((saved_rows_5412).map (prependEndpoint 18)).all
          (fun result => decide (result∈saved_rows_5414))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 18 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5413 := saved_node_5413 child hChild
      have hLift : ((saved_rows_5413).map (prependEndpoint 18)).all
          (fun result => decide (result∈saved_rows_5414))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 18 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 16 [8,8,13,10,14] [] 0 1 1 1 9
    [(18,0,0),(18,0,1)] (fun result => result∈saved_rows_5414)
    UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1260 hChildren result hResult

def saved_rows_5420 : List EndpointRow := [([13,0,3,13,1,9],1,1),([13,0,3,13,1,14],1,1),([13,0,3,17,11,14],0,1),([13,0,8,3,2,4],1,1),([13,0,8,7,12,4],0,1),([13,0,8,7,12,9],0,1),([13,4,13,12,11,14],0,1),([13,4,13,17,1,9],1,1),([13,4,13,17,1,14],1,1),([13,4,18,2,12,4],0,1),([13,4,18,2,12,9],0,1),([13,4,18,7,2,4],1,1)]

theorem saved_node_5420 :
    PlainNodeCoverage [16,8,8,13,10,14] [] 1 1 1 0 8 saved_rows_5420 := by
  have hChildren : ∀ e, e∈[(13,0,0),(13,0,1)] →
      PrefixTransitionCover [8,8,13,10,14] [] 1 1
        (fun result => result∈saved_rows_5420) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5418 := saved_node_5418 child hChild
      have hLift : ((saved_rows_5418).map (prependEndpoint 13)).all
          (fun result => decide (result∈saved_rows_5420))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 13 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5419 := saved_node_5419 child hChild
      have hLift : ((saved_rows_5419).map (prependEndpoint 13)).all
          (fun result => decide (result∈saved_rows_5420))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 13 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 16 [8,8,13,10,14] [] 1 1 1 0 8
    [(13,0,0),(13,0,1)] (fun result => result∈saved_rows_5420)
    UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1266 hChildren result hResult

def saved_rows_5423 : List EndpointRow := [([17,10,3,3,2,4],1,1),([17,10,3,7,12,4],0,1),([17,10,3,7,12,9],0,1),([17,10,7,13,1,9],1,1),([17,10,7,13,1,14],1,1),([17,10,7,17,11,14],0,1),([17,14,13,2,12,4],0,1),([17,14,13,2,12,9],0,1),([17,14,13,7,2,4],1,1),([17,14,17,12,11,14],0,1),([17,14,17,17,1,9],1,1),([17,14,17,17,1,14],1,1)]

theorem saved_node_5423 :
    PlainNodeCoverage [16,8,8,13,10,14] [] 1 1 1 1 9 saved_rows_5423 := by
  have hChildren : ∀ e, e∈[(17,1,0),(17,1,1)] →
      PrefixTransitionCover [8,8,13,10,14] [] 1 1
        (fun result => result∈saved_rows_5423) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5421 := saved_node_5421 child hChild
      have hLift : ((saved_rows_5421).map (prependEndpoint 17)).all
          (fun result => decide (result∈saved_rows_5423))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 17 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5422 := saved_node_5422 child hChild
      have hLift : ((saved_rows_5422).map (prependEndpoint 17)).all
          (fun result => decide (result∈saved_rows_5423))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 17 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 16 [8,8,13,10,14] [] 1 1 1 1 9
    [(17,1,0),(17,1,1)] (fun result => result∈saved_rows_5423)
    UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1269 hChildren result hResult

def saved_rows_5427 : List EndpointRow := [([13,10,3,3,2,4],1,1),([13,10,3,7,12,4],0,1),([13,10,3,7,12,9],0,1),([13,10,7,13,1,9],1,1),([13,10,7,13,1,14],1,1),([13,10,7,17,11,14],0,1),([13,14,13,2,12,4],0,1),([13,14,13,2,12,9],0,1),([13,14,13,7,2,4],1,1),([13,14,17,12,11,14],0,1),([13,14,17,17,1,9],1,1),([13,14,17,17,1,14],1,1)]

theorem saved_node_5427 :
    PlainNodeCoverage [16,8,8,13,10,14] [] 0 0 1 0 9 saved_rows_5427 := by
  have hChildren : ∀ e, e∈[(13,1,0),(13,1,1)] →
      PrefixTransitionCover [8,8,13,10,14] [] 0 0
        (fun result => result∈saved_rows_5427) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5409 := saved_node_5409 child hChild
      have hLift : ((saved_rows_5409).map (prependEndpoint 13)).all
          (fun result => decide (result∈saved_rows_5427))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 13 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5410 := saved_node_5410 child hChild
      have hLift : ((saved_rows_5410).map (prependEndpoint 13)).all
          (fun result => decide (result∈saved_rows_5427))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 13 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 16 [8,8,13,10,14] [] 0 0 1 0 9
    [(13,1,0),(13,1,1)] (fun result => result∈saved_rows_5427)
    UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1223 hChildren result hResult

def saved_rows_5429 : List EndpointRow := [([3,10,13,2,12,4],0,1),([3,10,13,2,12,9],0,1),([3,10,13,7,2,4],1,1),([3,10,17,12,11,14],0,1),([3,10,17,17,1,9],1,1),([3,10,17,17,1,14],1,1),([3,15,3,3,2,4],1,1),([3,15,3,7,12,4],0,1),([3,15,3,7,12,9],0,1),([3,15,7,13,1,9],1,1),([3,15,7,13,1,14],1,1),([3,15,7,17,11,14],0,1)]

theorem saved_node_5429 :
    PlainNodeCoverage [16,8,8,13,10,14] [] 0 1 0 0 8 saved_rows_5429 := by
  have hChildren : ∀ e, e∈[(3,1,0),(3,1,1)] →
      PrefixTransitionCover [8,8,13,10,14] [] 0 1
        (fun result => result∈saved_rows_5429) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5402 := saved_node_5402 child hChild
      have hLift : ((saved_rows_5402).map (prependEndpoint 3)).all
          (fun result => decide (result∈saved_rows_5429))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 3 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5403 := saved_node_5403 child hChild
      have hLift : ((saved_rows_5403).map (prependEndpoint 3)).all
          (fun result => decide (result∈saved_rows_5429))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 3 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 16 [8,8,13,10,14] [] 0 1 0 0 8
    [(3,1,0),(3,1,1)] (fun result => result∈saved_rows_5429)
    UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1232 hChildren result hResult

def saved_rows_5432 : List EndpointRow := [([8,0,13,12,11,14],0,1),([8,0,13,17,1,9],1,1),([8,0,13,17,1,14],1,1),([8,0,18,2,12,4],0,1),([8,0,18,2,12,9],0,1),([8,0,18,7,2,4],1,1),([8,5,3,13,1,9],1,1),([8,5,3,13,1,14],1,1),([8,5,3,17,11,14],0,1),([8,5,8,3,2,4],1,1),([8,5,8,7,12,4],0,1),([8,5,8,7,12,9],0,1)]

theorem saved_node_5432 :
    PlainNodeCoverage [16,8,8,13,10,14] [] 0 1 0 1 9 saved_rows_5432 := by
  have hChildren : ∀ e, e∈[(8,0,0),(8,0,1)] →
      PrefixTransitionCover [8,8,13,10,14] [] 0 1
        (fun result => result∈saved_rows_5432) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5430 := saved_node_5430 child hChild
      have hLift : ((saved_rows_5430).map (prependEndpoint 8)).all
          (fun result => decide (result∈saved_rows_5432))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 8 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5431 := saved_node_5431 child hChild
      have hLift : ((saved_rows_5431).map (prependEndpoint 8)).all
          (fun result => decide (result∈saved_rows_5432))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 8 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 16 [8,8,13,10,14] [] 0 1 0 1 9
    [(8,0,0),(8,0,1)] (fun result => result∈saved_rows_5432)
    UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1240 hChildren result hResult

def saved_rows_5394 : List EndpointRow := []

theorem saved_node_5394 :
    PlainNodeCoverage [10,16,8,8,13,10,14] [] 0 1 1 0 0 saved_rows_5394 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [16,8,8,13,10,14] [] 0 1
        (fun result => result∈saved_rows_5394) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [16,8,8,13,10,14] [] 0 1 1 0 0
    [] (fun result => result∈saved_rows_5394)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_124 hChildren result hResult

def saved_rows_5395 : List EndpointRow := []

theorem saved_node_5395 :
    PlainNodeCoverage [10,16,8,8,13,10,14] [] 0 1 1 1 1 saved_rows_5395 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [16,8,8,13,10,14] [] 0 1
        (fun result => result∈saved_rows_5395) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [16,8,8,13,10,14] [] 0 1 1 1 1
    [] (fun result => result∈saved_rows_5395)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_125 hChildren result hResult

def saved_rows_5408 : List EndpointRow := [([4,3,10,13,2,12,4],0,1),([4,3,10,13,2,12,9],0,1),([4,3,10,13,7,2,4],1,1),([4,3,10,17,12,11,14],0,1),([4,3,10,17,17,1,9],1,1),([4,3,10,17,17,1,14],1,1),([4,3,15,3,3,2,4],1,1),([4,3,15,3,7,12,4],0,1),([4,3,15,3,7,12,9],0,1),([4,3,15,7,13,1,9],1,1),([4,3,15,7,13,1,14],1,1),([4,3,15,7,17,11,14],0,1),([9,3,0,13,12,11,14],0,1),([9,3,0,13,17,1,9],1,1),([9,3,0,13,17,1,14],1,1),([9,3,0,18,2,12,4],0,1),([9,3,0,18,2,12,9],0,1),([9,3,0,18,7,2,4],1,1),([9,3,5,3,13,1,9],1,1),([9,3,5,3,13,1,14],1,1),([9,3,5,3,17,11,14],0,1),([9,3,5,8,3,2,4],1,1),([9,3,5,8,7,12,4],0,1),([9,3,5,8,7,12,9],0,1)]

theorem saved_node_5408 :
    PlainNodeCoverage [10,16,8,8,13,10,14] [] 1 0 0 0 1 saved_rows_5408 := by
  have hChildren : ∀ e, e∈[(4,0,0),(9,0,0)] →
      PrefixTransitionCover [16,8,8,13,10,14] [] 1 0
        (fun result => result∈saved_rows_5408) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5404 := saved_node_5404 child hChild
      have hLift : ((saved_rows_5404).map (prependEndpoint 4)).all
          (fun result => decide (result∈saved_rows_5408))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 4 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5407 := saved_node_5407 child hChild
      have hLift : ((saved_rows_5407).map (prependEndpoint 9)).all
          (fun result => decide (result∈saved_rows_5408))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 9 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [16,8,8,13,10,14] [] 1 0 0 0 1
    [(4,0,0),(9,0,0)] (fun result => result∈saved_rows_5408)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_130 hChildren result hResult

def saved_rows_5415 : List EndpointRow := [([8,13,10,3,3,2,4],1,1),([8,13,10,3,7,12,4],0,1),([8,13,10,3,7,12,9],0,1),([8,13,10,7,13,1,9],1,1),([8,13,10,7,13,1,14],1,1),([8,13,10,7,17,11,14],0,1),([8,13,14,13,2,12,4],0,1),([8,13,14,13,2,12,9],0,1),([8,13,14,13,7,2,4],1,1),([8,13,14,17,12,11,14],0,1),([8,13,14,17,17,1,9],1,1),([8,13,14,17,17,1,14],1,1),([8,18,0,3,13,1,9],1,1),([8,18,0,3,13,1,14],1,1),([8,18,0,3,17,11,14],0,1),([8,18,0,8,3,2,4],1,1),([8,18,0,8,7,12,4],0,1),([8,18,0,8,7,12,9],0,1),([8,18,4,13,12,11,14],0,1),([8,18,4,13,17,1,9],1,1),([8,18,4,13,17,1,14],1,1),([8,18,4,18,2,12,4],0,1),([8,18,4,18,2,12,9],0,1),([8,18,4,18,7,2,4],1,1)]

theorem saved_node_5415 :
    PlainNodeCoverage [10,16,8,8,13,10,14] [] 1 0 0 1 2 saved_rows_5415 := by
  have hChildren : ∀ e, e∈[(8,1,0),(8,1,1)] →
      PrefixTransitionCover [16,8,8,13,10,14] [] 1 0
        (fun result => result∈saved_rows_5415) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5411 := saved_node_5411 child hChild
      have hLift : ((saved_rows_5411).map (prependEndpoint 8)).all
          (fun result => decide (result∈saved_rows_5415))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 8 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5414 := saved_node_5414 child hChild
      have hLift : ((saved_rows_5414).map (prependEndpoint 8)).all
          (fun result => decide (result∈saved_rows_5415))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 8 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [16,8,8,13,10,14] [] 1 0 0 1 2
    [(8,1,0),(8,1,1)] (fun result => result∈saved_rows_5415)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_135 hChildren result hResult

def saved_rows_5417 : List EndpointRow := []

theorem saved_node_5417 :
    PlainNodeCoverage [10,16,8,8,13,10,14] [] 1 1 1 0 0 saved_rows_5417 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [16,8,8,13,10,14] [] 1 1
        (fun result => result∈saved_rows_5417) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [16,8,8,13,10,14] [] 1 1 1 0 0
    [] (fun result => result∈saved_rows_5417)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_137 hChildren result hResult

def saved_rows_5424 : List EndpointRow := [([18,13,0,3,13,1,9],1,1),([18,13,0,3,13,1,14],1,1),([18,13,0,3,17,11,14],0,1),([18,13,0,8,3,2,4],1,1),([18,13,0,8,7,12,4],0,1),([18,13,0,8,7,12,9],0,1),([18,13,4,13,12,11,14],0,1),([18,13,4,13,17,1,9],1,1),([18,13,4,13,17,1,14],1,1),([18,13,4,18,2,12,4],0,1),([18,13,4,18,2,12,9],0,1),([18,13,4,18,7,2,4],1,1),([18,17,10,3,3,2,4],1,1),([18,17,10,3,7,12,4],0,1),([18,17,10,3,7,12,9],0,1),([18,17,10,7,13,1,9],1,1),([18,17,10,7,13,1,14],1,1),([18,17,10,7,17,11,14],0,1),([18,17,14,13,2,12,4],0,1),([18,17,14,13,2,12,9],0,1),([18,17,14,13,7,2,4],1,1),([18,17,14,17,12,11,14],0,1),([18,17,14,17,17,1,9],1,1),([18,17,14,17,17,1,14],1,1)]

theorem saved_node_5424 :
    PlainNodeCoverage [10,16,8,8,13,10,14] [] 1 1 1 1 1 saved_rows_5424 := by
  have hChildren : ∀ e, e∈[(18,1,0),(18,1,1)] →
      PrefixTransitionCover [16,8,8,13,10,14] [] 1 1
        (fun result => result∈saved_rows_5424) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5420 := saved_node_5420 child hChild
      have hLift : ((saved_rows_5420).map (prependEndpoint 18)).all
          (fun result => decide (result∈saved_rows_5424))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 18 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5423 := saved_node_5423 child hChild
      have hLift : ((saved_rows_5423).map (prependEndpoint 18)).all
          (fun result => decide (result∈saved_rows_5424))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 18 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [16,8,8,13,10,14] [] 1 1 1 1 1
    [(18,1,0),(18,1,1)] (fun result => result∈saved_rows_5424)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_142 hChildren result hResult

def saved_rows_5428 : List EndpointRow := [([4,13,10,3,3,2,4],1,1),([4,13,10,3,7,12,4],0,1),([4,13,10,3,7,12,9],0,1),([4,13,10,7,13,1,9],1,1),([4,13,10,7,13,1,14],1,1),([4,13,10,7,17,11,14],0,1),([4,13,14,13,2,12,4],0,1),([4,13,14,13,2,12,9],0,1),([4,13,14,13,7,2,4],1,1),([4,13,14,17,12,11,14],0,1),([4,13,14,17,17,1,9],1,1),([4,13,14,17,17,1,14],1,1)]

theorem saved_node_5428 :
    PlainNodeCoverage [10,16,8,8,13,10,14] [] 0 0 0 0 1 saved_rows_5428 := by
  have hChildren : ∀ e, e∈[(4,1,0)] →
      PrefixTransitionCover [16,8,8,13,10,14] [] 0 0
        (fun result => result∈saved_rows_5428) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl
    intro child hChild
    have hMember : child∈saved_rows_5427 := saved_node_5427 child hChild
    have hLift : ((saved_rows_5427).map (prependEndpoint 4)).all
        (fun result => decide (result∈saved_rows_5428))=true := by decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 4 child)
      (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [16,8,8,13,10,14] [] 0 0 0 0 1
    [(4,1,0)] (fun result => result∈saved_rows_5428)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_145 hChildren result hResult

def saved_rows_5433 : List EndpointRow := [([9,3,10,13,2,12,4],0,1),([9,3,10,13,2,12,9],0,1),([9,3,10,13,7,2,4],1,1),([9,3,10,17,12,11,14],0,1),([9,3,10,17,17,1,9],1,1),([9,3,10,17,17,1,14],1,1),([9,3,15,3,3,2,4],1,1),([9,3,15,3,7,12,4],0,1),([9,3,15,3,7,12,9],0,1),([9,3,15,7,13,1,9],1,1),([9,3,15,7,13,1,14],1,1),([9,3,15,7,17,11,14],0,1),([9,8,0,13,12,11,14],0,1),([9,8,0,13,17,1,9],1,1),([9,8,0,13,17,1,14],1,1),([9,8,0,18,2,12,4],0,1),([9,8,0,18,2,12,9],0,1),([9,8,0,18,7,2,4],1,1),([9,8,5,3,13,1,9],1,1),([9,8,5,3,13,1,14],1,1),([9,8,5,3,17,11,14],0,1),([9,8,5,8,3,2,4],1,1),([9,8,5,8,7,12,4],0,1),([9,8,5,8,7,12,9],0,1)]

theorem saved_node_5433 :
    PlainNodeCoverage [10,16,8,8,13,10,14] [] 0 0 0 1 2 saved_rows_5433 := by
  have hChildren : ∀ e, e∈[(9,0,0),(9,0,1)] →
      PrefixTransitionCover [16,8,8,13,10,14] [] 0 0
        (fun result => result∈saved_rows_5433) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5429 := saved_node_5429 child hChild
      have hLift : ((saved_rows_5429).map (prependEndpoint 9)).all
          (fun result => decide (result∈saved_rows_5433))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 9 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5432 := saved_node_5432 child hChild
      have hLift : ((saved_rows_5432).map (prependEndpoint 9)).all
          (fun result => decide (result∈saved_rows_5433))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 9 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [16,8,8,13,10,14] [] 0 0 0 1 2
    [(9,0,0),(9,0,1)] (fun result => result∈saved_rows_5433)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_148 hChildren result hResult

def saved_rows_5416 : List EndpointRow := [([10,4,3,10,13,2,12,4],0,1),([10,4,3,10,13,2,12,9],0,1),([10,4,3,10,13,7,2,4],1,1),([10,4,3,10,17,12,11,14],0,1),([10,4,3,10,17,17,1,9],1,1),([10,4,3,10,17,17,1,14],1,1),([10,4,3,15,3,3,2,4],1,1),([10,4,3,15,3,7,12,4],0,1),([10,4,3,15,3,7,12,9],0,1),([10,4,3,15,7,13,1,9],1,1),([10,4,3,15,7,13,1,14],1,1),([10,4,3,15,7,17,11,14],0,1),([10,9,3,0,13,12,11,14],0,1),([10,9,3,0,13,17,1,9],1,1),([10,9,3,0,13,17,1,14],1,1),([10,9,3,0,18,2,12,4],0,1),([10,9,3,0,18,2,12,9],0,1),([10,9,3,0,18,7,2,4],1,1),([10,9,3,5,3,13,1,9],1,1),([10,9,3,5,3,13,1,14],1,1),([10,9,3,5,3,17,11,14],0,1),([10,9,3,5,8,3,2,4],1,1),([10,9,3,5,8,7,12,4],0,1),([10,9,3,5,8,7,12,9],0,1),([10,8,13,10,3,3,2,4],1,1),([10,8,13,10,3,7,12,4],0,1),([10,8,13,10,3,7,12,9],0,1),([10,8,13,10,7,13,1,9],1,1),([10,8,13,10,7,13,1,14],1,1),([10,8,13,10,7,17,11,14],0,1),([10,8,13,14,13,2,12,4],0,1),([10,8,13,14,13,2,12,9],0,1),([10,8,13,14,13,7,2,4],1,1),([10,8,13,14,17,12,11,14],0,1),([10,8,13,14,17,17,1,9],1,1),([10,8,13,14,17,17,1,14],1,1),([10,8,18,0,3,13,1,9],1,1),([10,8,18,0,3,13,1,14],1,1),([10,8,18,0,3,17,11,14],0,1),([10,8,18,0,8,3,2,4],1,1),([10,8,18,0,8,7,12,4],0,1),([10,8,18,0,8,7,12,9],0,1),([10,8,18,4,13,12,11,14],0,1),([10,8,18,4,13,17,1,9],1,1),([10,8,18,4,13,17,1,14],1,1),([10,8,18,4,18,2,12,4],0,1),([10,8,18,4,18,2,12,9],0,1),([10,8,18,4,18,7,2,4],1,1)]

theorem saved_node_5416 :
    PlainNodeCoverage [5,10,16,8,8,13,10,14] [] 1 0 1 0 4 saved_rows_5416 := by
  have hChildren : ∀ e, e∈[(10,0,0),(10,0,1)] →
      PrefixTransitionCover [10,16,8,8,13,10,14] [] 1 0
        (fun result => result∈saved_rows_5416) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5408 := saved_node_5408 child hChild
      have hLift : ((saved_rows_5408).map (prependEndpoint 10)).all
          (fun result => decide (result∈saved_rows_5416))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 10 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5415 := saved_node_5415 child hChild
      have hLift : ((saved_rows_5415).map (prependEndpoint 10)).all
          (fun result => decide (result∈saved_rows_5416))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 10 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [10,16,8,8,13,10,14] [] 1 0 1 0 4
    [(10,0,0),(10,0,1)] (fun result => result∈saved_rows_5416)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_136 hChildren result hResult

def saved_rows_5425 : List EndpointRow := [([14,18,13,0,3,13,1,9],1,1),([14,18,13,0,3,13,1,14],1,1),([14,18,13,0,3,17,11,14],0,1),([14,18,13,0,8,3,2,4],1,1),([14,18,13,0,8,7,12,4],0,1),([14,18,13,0,8,7,12,9],0,1),([14,18,13,4,13,12,11,14],0,1),([14,18,13,4,13,17,1,9],1,1),([14,18,13,4,13,17,1,14],1,1),([14,18,13,4,18,2,12,4],0,1),([14,18,13,4,18,2,12,9],0,1),([14,18,13,4,18,7,2,4],1,1),([14,18,17,10,3,3,2,4],1,1),([14,18,17,10,3,7,12,4],0,1),([14,18,17,10,3,7,12,9],0,1),([14,18,17,10,7,13,1,9],1,1),([14,18,17,10,7,13,1,14],1,1),([14,18,17,10,7,17,11,14],0,1),([14,18,17,14,13,2,12,4],0,1),([14,18,17,14,13,2,12,9],0,1),([14,18,17,14,13,7,2,4],1,1),([14,18,17,14,17,12,11,14],0,1),([14,18,17,14,17,17,1,9],1,1),([14,18,17,14,17,17,1,14],1,1)]

theorem saved_node_5425 :
    PlainNodeCoverage [5,10,16,8,8,13,10,14] [] 1 0 1 1 5 saved_rows_5425 := by
  have hChildren : ∀ e, e∈[(14,1,0),(14,1,1)] →
      PrefixTransitionCover [10,16,8,8,13,10,14] [] 1 0
        (fun result => result∈saved_rows_5425) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5417 := saved_node_5417 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_5424 := saved_node_5424 child hChild
      have hLift : ((saved_rows_5424).map (prependEndpoint 14)).all
          (fun result => decide (result∈saved_rows_5425))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 14 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [10,16,8,8,13,10,14] [] 1 0 1 1 5
    [(14,1,0),(14,1,1)] (fun result => result∈saved_rows_5425)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_143 hChildren result hResult

def saved_rows_5434 : List EndpointRow := [([0,4,13,10,3,3,2,4],1,1),([0,4,13,10,3,7,12,4],0,1),([0,4,13,10,3,7,12,9],0,1),([0,4,13,10,7,13,1,9],1,1),([0,4,13,10,7,13,1,14],1,1),([0,4,13,10,7,17,11,14],0,1),([0,4,13,14,13,2,12,4],0,1),([0,4,13,14,13,2,12,9],0,1),([0,4,13,14,13,7,2,4],1,1),([0,4,13,14,17,12,11,14],0,1),([0,4,13,14,17,17,1,9],1,1),([0,4,13,14,17,17,1,14],1,1),([0,9,3,10,13,2,12,4],0,1),([0,9,3,10,13,2,12,9],0,1),([0,9,3,10,13,7,2,4],1,1),([0,9,3,10,17,12,11,14],0,1),([0,9,3,10,17,17,1,9],1,1),([0,9,3,10,17,17,1,14],1,1),([0,9,3,15,3,3,2,4],1,1),([0,9,3,15,3,7,12,4],0,1),([0,9,3,15,3,7,12,9],0,1),([0,9,3,15,7,13,1,9],1,1),([0,9,3,15,7,13,1,14],1,1),([0,9,3,15,7,17,11,14],0,1),([0,9,8,0,13,12,11,14],0,1),([0,9,8,0,13,17,1,9],1,1),([0,9,8,0,13,17,1,14],1,1),([0,9,8,0,18,2,12,4],0,1),([0,9,8,0,18,2,12,9],0,1),([0,9,8,0,18,7,2,4],1,1),([0,9,8,5,3,13,1,9],1,1),([0,9,8,5,3,13,1,14],1,1),([0,9,8,5,3,17,11,14],0,1),([0,9,8,5,8,3,2,4],1,1),([0,9,8,5,8,7,12,4],0,1),([0,9,8,5,8,7,12,9],0,1)]

theorem saved_node_5434 :
    PlainNodeCoverage [5,10,16,8,8,13,10,14] [] 1 1 0 0 3 saved_rows_5434 := by
  have hChildren : ∀ e, e∈[(0,0,0),(0,0,1)] →
      PrefixTransitionCover [10,16,8,8,13,10,14] [] 1 1
        (fun result => result∈saved_rows_5434) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5428 := saved_node_5428 child hChild
      have hLift : ((saved_rows_5428).map (prependEndpoint 0)).all
          (fun result => decide (result∈saved_rows_5434))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 0 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5433 := saved_node_5433 child hChild
      have hLift : ((saved_rows_5433).map (prependEndpoint 0)).all
          (fun result => decide (result∈saved_rows_5434))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 0 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [10,16,8,8,13,10,14] [] 1 1 0 0 3
    [(0,0,0),(0,0,1)] (fun result => result∈saved_rows_5434)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_149 hChildren result hResult

def saved_rows_5435 : List EndpointRow := []

theorem saved_node_5435 :
    PlainNodeCoverage [5,10,16,8,8,13,10,14] [] 1 1 0 1 4 saved_rows_5435 := by
  have hChildren : ∀ e, e∈[(4,1,0),(4,1,1)] →
      PrefixTransitionCover [10,16,8,8,13,10,14] [] 1 1
        (fun result => result∈saved_rows_5435) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5394 := saved_node_5394 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_5395 := saved_node_5395 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 5 [10,16,8,8,13,10,14] [] 1 1 0 1 4
    [(4,1,0),(4,1,1)] (fun result => result∈saved_rows_5435)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_150 hChildren result hResult

def saved_rows_5426 : List EndpointRow := [([11,10,4,3,10,13,2,12,4],0,1),([11,10,4,3,10,13,2,12,9],0,1),([11,10,4,3,10,13,7,2,4],1,1),([11,10,4,3,10,17,12,11,14],0,1),([11,10,4,3,10,17,17,1,9],1,1),([11,10,4,3,10,17,17,1,14],1,1),([11,10,4,3,15,3,3,2,4],1,1),([11,10,4,3,15,3,7,12,4],0,1),([11,10,4,3,15,3,7,12,9],0,1),([11,10,4,3,15,7,13,1,9],1,1),([11,10,4,3,15,7,13,1,14],1,1),([11,10,4,3,15,7,17,11,14],0,1),([11,10,9,3,0,13,12,11,14],0,1),([11,10,9,3,0,13,17,1,9],1,1),([11,10,9,3,0,13,17,1,14],1,1),([11,10,9,3,0,18,2,12,4],0,1),([11,10,9,3,0,18,2,12,9],0,1),([11,10,9,3,0,18,7,2,4],1,1),([11,10,9,3,5,3,13,1,9],1,1),([11,10,9,3,5,3,13,1,14],1,1),([11,10,9,3,5,3,17,11,14],0,1),([11,10,9,3,5,8,3,2,4],1,1),([11,10,9,3,5,8,7,12,4],0,1),([11,10,9,3,5,8,7,12,9],0,1),([11,10,8,13,10,3,3,2,4],1,1),([11,10,8,13,10,3,7,12,4],0,1),([11,10,8,13,10,3,7,12,9],0,1),([11,10,8,13,10,7,13,1,9],1,1),([11,10,8,13,10,7,13,1,14],1,1),([11,10,8,13,10,7,17,11,14],0,1),([11,10,8,13,14,13,2,12,4],0,1),([11,10,8,13,14,13,2,12,9],0,1),([11,10,8,13,14,13,7,2,4],1,1),([11,10,8,13,14,17,12,11,14],0,1),([11,10,8,13,14,17,17,1,9],1,1),([11,10,8,13,14,17,17,1,14],1,1),([11,10,8,18,0,3,13,1,9],1,1),([11,10,8,18,0,3,13,1,14],1,1),([11,10,8,18,0,3,17,11,14],0,1),([11,10,8,18,0,8,3,2,4],1,1),([11,10,8,18,0,8,7,12,4],0,1),([11,10,8,18,0,8,7,12,9],0,1),([11,10,8,18,4,13,12,11,14],0,1),([11,10,8,18,4,13,17,1,9],1,1),([11,10,8,18,4,13,17,1,14],1,1),([11,10,8,18,4,18,2,12,4],0,1),([11,10,8,18,4,18,2,12,9],0,1),([11,10,8,18,4,18,7,2,4],1,1),([11,14,18,13,0,3,13,1,9],1,1),([11,14,18,13,0,3,13,1,14],1,1),([11,14,18,13,0,3,17,11,14],0,1),([11,14,18,13,0,8,3,2,4],1,1),([11,14,18,13,0,8,7,12,4],0,1),([11,14,18,13,0,8,7,12,9],0,1),([11,14,18,13,4,13,12,11,14],0,1),([11,14,18,13,4,13,17,1,9],1,1),([11,14,18,13,4,13,17,1,14],1,1),([11,14,18,13,4,18,2,12,4],0,1),([11,14,18,13,4,18,2,12,9],0,1),([11,14,18,13,4,18,7,2,4],1,1),([11,14,18,17,10,3,3,2,4],1,1),([11,14,18,17,10,3,7,12,4],0,1),([11,14,18,17,10,3,7,12,9],0,1),([11,14,18,17,10,7,13,1,9],1,1),([11,14,18,17,10,7,13,1,14],1,1),([11,14,18,17,10,7,17,11,14],0,1),([11,14,18,17,14,13,2,12,4],0,1),([11,14,18,17,14,13,2,12,9],0,1),([11,14,18,17,14,13,7,2,4],1,1),([11,14,18,17,14,17,12,11,14],0,1),([11,14,18,17,14,17,17,1,9],1,1),([11,14,18,17,14,17,17,1,14],1,1)]

theorem saved_node_5426 :
    PlainNodeCoverage [4,5,10,16,8,8,13,10,14] [] 1 0 1 0 0 saved_rows_5426 := by
  have hChildren : ∀ e, e∈[(11,1,0),(11,1,1)] →
      PrefixTransitionCover [5,10,16,8,8,13,10,14] [] 1 0
        (fun result => result∈saved_rows_5426) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5416 := saved_node_5416 child hChild
      have hLift : ((saved_rows_5416).map (prependEndpoint 11)).all
          (fun result => decide (result∈saved_rows_5426))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 11 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5425 := saved_node_5425 child hChild
      have hLift : ((saved_rows_5425).map (prependEndpoint 11)).all
          (fun result => decide (result∈saved_rows_5426))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 11 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 4 [5,10,16,8,8,13,10,14] [] 1 0 1 0 0
    [(11,1,0),(11,1,1)] (fun result => result∈saved_rows_5426)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_144 hChildren result hResult

def saved_rows_5436 : List EndpointRow := [([16,0,4,13,10,3,3,2,4],1,1),([16,0,4,13,10,3,7,12,4],0,1),([16,0,4,13,10,3,7,12,9],0,1),([16,0,4,13,10,7,13,1,9],1,1),([16,0,4,13,10,7,13,1,14],1,1),([16,0,4,13,10,7,17,11,14],0,1),([16,0,4,13,14,13,2,12,4],0,1),([16,0,4,13,14,13,2,12,9],0,1),([16,0,4,13,14,13,7,2,4],1,1),([16,0,4,13,14,17,12,11,14],0,1),([16,0,4,13,14,17,17,1,9],1,1),([16,0,4,13,14,17,17,1,14],1,1),([16,0,9,3,10,13,2,12,4],0,1),([16,0,9,3,10,13,2,12,9],0,1),([16,0,9,3,10,13,7,2,4],1,1),([16,0,9,3,10,17,12,11,14],0,1),([16,0,9,3,10,17,17,1,9],1,1),([16,0,9,3,10,17,17,1,14],1,1),([16,0,9,3,15,3,3,2,4],1,1),([16,0,9,3,15,3,7,12,4],0,1),([16,0,9,3,15,3,7,12,9],0,1),([16,0,9,3,15,7,13,1,9],1,1),([16,0,9,3,15,7,13,1,14],1,1),([16,0,9,3,15,7,17,11,14],0,1),([16,0,9,8,0,13,12,11,14],0,1),([16,0,9,8,0,13,17,1,9],1,1),([16,0,9,8,0,13,17,1,14],1,1),([16,0,9,8,0,18,2,12,4],0,1),([16,0,9,8,0,18,2,12,9],0,1),([16,0,9,8,0,18,7,2,4],1,1),([16,0,9,8,5,3,13,1,9],1,1),([16,0,9,8,5,3,13,1,14],1,1),([16,0,9,8,5,3,17,11,14],0,1),([16,0,9,8,5,8,3,2,4],1,1),([16,0,9,8,5,8,7,12,4],0,1),([16,0,9,8,5,8,7,12,9],0,1)]

theorem saved_node_5436 :
    PlainNodeCoverage [4,5,10,16,8,8,13,10,14] [] 1 0 1 1 1 saved_rows_5436 := by
  have hChildren : ∀ e, e∈[(16,0,0),(16,0,1)] →
      PrefixTransitionCover [5,10,16,8,8,13,10,14] [] 1 0
        (fun result => result∈saved_rows_5436) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5434 := saved_node_5434 child hChild
      have hLift : ((saved_rows_5434).map (prependEndpoint 16)).all
          (fun result => decide (result∈saved_rows_5436))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 16 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5435 := saved_node_5435 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 4 [5,10,16,8,8,13,10,14] [] 1 0 1 1 1
    [(16,0,0),(16,0,1)] (fun result => result∈saved_rows_5436)
    UniformCapLeftTailDynamics.PhaseThirteenB537Cells.cell_151 hChildren result hResult

def saved_rows_5437 : List EndpointRow := [([9,11,10,4,3,10,13,2,12,4],0,1),([9,11,10,4,3,10,13,2,12,9],0,1),([9,11,10,4,3,10,13,7,2,4],1,1),([9,11,10,4,3,10,17,12,11,14],0,1),([9,11,10,4,3,10,17,17,1,9],1,1),([9,11,10,4,3,10,17,17,1,14],1,1),([9,11,10,4,3,15,3,3,2,4],1,1),([9,11,10,4,3,15,3,7,12,4],0,1),([9,11,10,4,3,15,3,7,12,9],0,1),([9,11,10,4,3,15,7,13,1,9],1,1),([9,11,10,4,3,15,7,13,1,14],1,1),([9,11,10,4,3,15,7,17,11,14],0,1),([9,11,10,9,3,0,13,12,11,14],0,1),([9,11,10,9,3,0,13,17,1,9],1,1),([9,11,10,9,3,0,13,17,1,14],1,1),([9,11,10,9,3,0,18,2,12,4],0,1),([9,11,10,9,3,0,18,2,12,9],0,1),([9,11,10,9,3,0,18,7,2,4],1,1),([9,11,10,9,3,5,3,13,1,9],1,1),([9,11,10,9,3,5,3,13,1,14],1,1),([9,11,10,9,3,5,3,17,11,14],0,1),([9,11,10,9,3,5,8,3,2,4],1,1),([9,11,10,9,3,5,8,7,12,4],0,1),([9,11,10,9,3,5,8,7,12,9],0,1),([9,11,10,8,13,10,3,3,2,4],1,1),([9,11,10,8,13,10,3,7,12,4],0,1),([9,11,10,8,13,10,3,7,12,9],0,1),([9,11,10,8,13,10,7,13,1,9],1,1),([9,11,10,8,13,10,7,13,1,14],1,1),([9,11,10,8,13,10,7,17,11,14],0,1),([9,11,10,8,13,14,13,2,12,4],0,1),([9,11,10,8,13,14,13,2,12,9],0,1),([9,11,10,8,13,14,13,7,2,4],1,1),([9,11,10,8,13,14,17,12,11,14],0,1),([9,11,10,8,13,14,17,17,1,9],1,1),([9,11,10,8,13,14,17,17,1,14],1,1),([9,11,10,8,18,0,3,13,1,9],1,1),([9,11,10,8,18,0,3,13,1,14],1,1),([9,11,10,8,18,0,3,17,11,14],0,1),([9,11,10,8,18,0,8,3,2,4],1,1),([9,11,10,8,18,0,8,7,12,4],0,1),([9,11,10,8,18,0,8,7,12,9],0,1),([9,11,10,8,18,4,13,12,11,14],0,1),([9,11,10,8,18,4,13,17,1,9],1,1),([9,11,10,8,18,4,13,17,1,14],1,1),([9,11,10,8,18,4,18,2,12,4],0,1),([9,11,10,8,18,4,18,2,12,9],0,1),([9,11,10,8,18,4,18,7,2,4],1,1),([9,11,14,18,13,0,3,13,1,9],1,1),([9,11,14,18,13,0,3,13,1,14],1,1),([9,11,14,18,13,0,3,17,11,14],0,1),([9,11,14,18,13,0,8,3,2,4],1,1),([9,11,14,18,13,0,8,7,12,4],0,1),([9,11,14,18,13,0,8,7,12,9],0,1),([9,11,14,18,13,4,13,12,11,14],0,1),([9,11,14,18,13,4,13,17,1,9],1,1),([9,11,14,18,13,4,13,17,1,14],1,1),([9,11,14,18,13,4,18,2,12,4],0,1),([9,11,14,18,13,4,18,2,12,9],0,1),([9,11,14,18,13,4,18,7,2,4],1,1),([9,11,14,18,17,10,3,3,2,4],1,1),([9,11,14,18,17,10,3,7,12,4],0,1),([9,11,14,18,17,10,3,7,12,9],0,1),([9,11,14,18,17,10,7,13,1,9],1,1),([9,11,14,18,17,10,7,13,1,14],1,1),([9,11,14,18,17,10,7,17,11,14],0,1),([9,11,14,18,17,14,13,2,12,4],0,1),([9,11,14,18,17,14,13,2,12,9],0,1),([9,11,14,18,17,14,13,7,2,4],1,1),([9,11,14,18,17,14,17,12,11,14],0,1),([9,11,14,18,17,14,17,17,1,9],1,1),([9,11,14,18,17,14,17,17,1,14],1,1),([9,16,0,4,13,10,3,3,2,4],1,1),([9,16,0,4,13,10,3,7,12,4],0,1),([9,16,0,4,13,10,3,7,12,9],0,1),([9,16,0,4,13,10,7,13,1,9],1,1),([9,16,0,4,13,10,7,13,1,14],1,1),([9,16,0,4,13,10,7,17,11,14],0,1),([9,16,0,4,13,14,13,2,12,4],0,1),([9,16,0,4,13,14,13,2,12,9],0,1),([9,16,0,4,13,14,13,7,2,4],1,1),([9,16,0,4,13,14,17,12,11,14],0,1),([9,16,0,4,13,14,17,17,1,9],1,1),([9,16,0,4,13,14,17,17,1,14],1,1),([9,16,0,9,3,10,13,2,12,4],0,1),([9,16,0,9,3,10,13,2,12,9],0,1),([9,16,0,9,3,10,13,7,2,4],1,1),([9,16,0,9,3,10,17,12,11,14],0,1),([9,16,0,9,3,10,17,17,1,9],1,1),([9,16,0,9,3,10,17,17,1,14],1,1),([9,16,0,9,3,15,3,3,2,4],1,1),([9,16,0,9,3,15,3,7,12,4],0,1),([9,16,0,9,3,15,3,7,12,9],0,1),([9,16,0,9,3,15,7,13,1,9],1,1),([9,16,0,9,3,15,7,13,1,14],1,1),([9,16,0,9,3,15,7,17,11,14],0,1),([9,16,0,9,8,0,13,12,11,14],0,1),([9,16,0,9,8,0,13,17,1,9],1,1),([9,16,0,9,8,0,13,17,1,14],1,1),([9,16,0,9,8,0,18,2,12,4],0,1),([9,16,0,9,8,0,18,2,12,9],0,1),([9,16,0,9,8,0,18,7,2,4],1,1),([9,16,0,9,8,5,3,13,1,9],1,1),([9,16,0,9,8,5,3,13,1,14],1,1),([9,16,0,9,8,5,3,17,11,14],0,1),([9,16,0,9,8,5,8,3,2,4],1,1),([9,16,0,9,8,5,8,7,12,4],0,1),([9,16,0,9,8,5,8,7,12,9],0,1)]

theorem saved_node_5437 :
    PlainNodeCoverage [2,4,5,10,16,8,8,13,10,14] [] 1 0 1 0 2 saved_rows_5437 := by
  have hChildren : ∀ e, e∈[(9,1,0),(9,1,1)] →
      PrefixTransitionCover [4,5,10,16,8,8,13,10,14] [] 1 0
        (fun result => result∈saved_rows_5437) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_5426 := saved_node_5426 child hChild
      have hLift : ((saved_rows_5426).map (prependEndpoint 9)).all
          (fun result => decide (result∈saved_rows_5437))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 9 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_5436 := saved_node_5436 child hChild
      have hLift : ((saved_rows_5436).map (prependEndpoint 9)).all
          (fun result => decide (result∈saved_rows_5437))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 9 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 2 [4,5,10,16,8,8,13,10,14] [] 1 0 1 0 2
    [(9,1,0),(9,1,1)] (fun result => result∈saved_rows_5437)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_035 hChildren result hResult

def saved_rows_5438 : List EndpointRow := []

theorem saved_node_5438 :
    PlainNodeCoverage [2,4,5,10,16,8,8,13,10,14] [] 1 0 1 1 3 saved_rows_5438 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [4,5,10,16,8,8,13,10,14] [] 1 0
        (fun result => result∈saved_rows_5438) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 2 [4,5,10,16,8,8,13,10,14] [] 1 0 1 1 3
    [] (fun result => result∈saved_rows_5438)
    UniformCapLeftTailDynamics.Q11Query1768Cells.cell_036 hChildren result hResult

def savedTarget : List Nat := [2,4,5,10,16,8,8,13,10,14]

def savedRawRows : List EndpointRow := [([9,11,10,4,3,10,13,2,12,4],0,1),([9,11,10,4,3,10,13,2,12,9],0,1),([9,11,10,4,3,10,13,7,2,4],1,1),([9,11,10,4,3,10,17,12,11,14],0,1),([9,11,10,4,3,10,17,17,1,9],1,1),([9,11,10,4,3,10,17,17,1,14],1,1),([9,11,10,4,3,15,3,3,2,4],1,1),([9,11,10,4,3,15,3,7,12,4],0,1),([9,11,10,4,3,15,3,7,12,9],0,1),([9,11,10,4,3,15,7,13,1,9],1,1),([9,11,10,4,3,15,7,13,1,14],1,1),([9,11,10,4,3,15,7,17,11,14],0,1),([9,11,10,9,3,0,13,12,11,14],0,1),([9,11,10,9,3,0,13,17,1,9],1,1),([9,11,10,9,3,0,13,17,1,14],1,1),([9,11,10,9,3,0,18,2,12,4],0,1),([9,11,10,9,3,0,18,2,12,9],0,1),([9,11,10,9,3,0,18,7,2,4],1,1),([9,11,10,9,3,5,3,13,1,9],1,1),([9,11,10,9,3,5,3,13,1,14],1,1),([9,11,10,9,3,5,3,17,11,14],0,1),([9,11,10,9,3,5,8,3,2,4],1,1),([9,11,10,9,3,5,8,7,12,4],0,1),([9,11,10,9,3,5,8,7,12,9],0,1),([9,11,10,8,13,10,3,3,2,4],1,1),([9,11,10,8,13,10,3,7,12,4],0,1),([9,11,10,8,13,10,3,7,12,9],0,1),([9,11,10,8,13,10,7,13,1,9],1,1),([9,11,10,8,13,10,7,13,1,14],1,1),([9,11,10,8,13,10,7,17,11,14],0,1),([9,11,10,8,13,14,13,2,12,4],0,1),([9,11,10,8,13,14,13,2,12,9],0,1),([9,11,10,8,13,14,13,7,2,4],1,1),([9,11,10,8,13,14,17,12,11,14],0,1),([9,11,10,8,13,14,17,17,1,9],1,1),([9,11,10,8,13,14,17,17,1,14],1,1),([9,11,10,8,18,0,3,13,1,9],1,1),([9,11,10,8,18,0,3,13,1,14],1,1),([9,11,10,8,18,0,3,17,11,14],0,1),([9,11,10,8,18,0,8,3,2,4],1,1),([9,11,10,8,18,0,8,7,12,4],0,1),([9,11,10,8,18,0,8,7,12,9],0,1),([9,11,10,8,18,4,13,12,11,14],0,1),([9,11,10,8,18,4,13,17,1,9],1,1),([9,11,10,8,18,4,13,17,1,14],1,1),([9,11,10,8,18,4,18,2,12,4],0,1),([9,11,10,8,18,4,18,2,12,9],0,1),([9,11,10,8,18,4,18,7,2,4],1,1),([9,11,14,18,13,0,3,13,1,9],1,1),([9,11,14,18,13,0,3,13,1,14],1,1),([9,11,14,18,13,0,3,17,11,14],0,1),([9,11,14,18,13,0,8,3,2,4],1,1),([9,11,14,18,13,0,8,7,12,4],0,1),([9,11,14,18,13,0,8,7,12,9],0,1),([9,11,14,18,13,4,13,12,11,14],0,1),([9,11,14,18,13,4,13,17,1,9],1,1),([9,11,14,18,13,4,13,17,1,14],1,1),([9,11,14,18,13,4,18,2,12,4],0,1),([9,11,14,18,13,4,18,2,12,9],0,1),([9,11,14,18,13,4,18,7,2,4],1,1),([9,11,14,18,17,10,3,3,2,4],1,1),([9,11,14,18,17,10,3,7,12,4],0,1),([9,11,14,18,17,10,3,7,12,9],0,1),([9,11,14,18,17,10,7,13,1,9],1,1),([9,11,14,18,17,10,7,13,1,14],1,1),([9,11,14,18,17,10,7,17,11,14],0,1),([9,11,14,18,17,14,13,2,12,4],0,1),([9,11,14,18,17,14,13,2,12,9],0,1),([9,11,14,18,17,14,13,7,2,4],1,1),([9,11,14,18,17,14,17,12,11,14],0,1),([9,11,14,18,17,14,17,17,1,9],1,1),([9,11,14,18,17,14,17,17,1,14],1,1),([9,16,0,4,13,10,3,3,2,4],1,1),([9,16,0,4,13,10,3,7,12,4],0,1),([9,16,0,4,13,10,3,7,12,9],0,1),([9,16,0,4,13,10,7,13,1,9],1,1),([9,16,0,4,13,10,7,13,1,14],1,1),([9,16,0,4,13,10,7,17,11,14],0,1),([9,16,0,4,13,14,13,2,12,4],0,1),([9,16,0,4,13,14,13,2,12,9],0,1),([9,16,0,4,13,14,13,7,2,4],1,1),([9,16,0,4,13,14,17,12,11,14],0,1),([9,16,0,4,13,14,17,17,1,9],1,1),([9,16,0,4,13,14,17,17,1,14],1,1),([9,16,0,9,3,10,13,2,12,4],0,1),([9,16,0,9,3,10,13,2,12,9],0,1),([9,16,0,9,3,10,13,7,2,4],1,1),([9,16,0,9,3,10,17,12,11,14],0,1),([9,16,0,9,3,10,17,17,1,9],1,1),([9,16,0,9,3,10,17,17,1,14],1,1),([9,16,0,9,3,15,3,3,2,4],1,1),([9,16,0,9,3,15,3,7,12,4],0,1),([9,16,0,9,3,15,3,7,12,9],0,1),([9,16,0,9,3,15,7,13,1,9],1,1),([9,16,0,9,3,15,7,13,1,14],1,1),([9,16,0,9,3,15,7,17,11,14],0,1),([9,16,0,9,8,0,13,12,11,14],0,1),([9,16,0,9,8,0,13,17,1,9],1,1),([9,16,0,9,8,0,13,17,1,14],1,1),([9,16,0,9,8,0,18,2,12,4],0,1),([9,16,0,9,8,0,18,2,12,9],0,1),([9,16,0,9,8,0,18,7,2,4],1,1),([9,16,0,9,8,5,3,13,1,9],1,1),([9,16,0,9,8,5,3,13,1,14],1,1),([9,16,0,9,8,5,3,17,11,14],0,1),([9,16,0,9,8,5,8,3,2,4],1,1),([9,16,0,9,8,5,8,7,12,4],0,1),([9,16,0,9,8,5,8,7,12,9],0,1)]

theorem saved_raw_coverage :
    ∀ result, result∈invWithPorts savedTarget [] 1 1 2 → result∈savedRawRows := by
  exact inv_with_ports_cover savedTarget [] 1 1 2 (fun result => result∈savedRawRows)
    (by intro result hResult; exact saved_node_5437 result hResult)
    (by
      intro result hResult
      have hEmpty : result∈([] : List EndpointRow) := saved_node_5438 result hResult
      exact False.elim (List.not_mem_nil hEmpty))

def savedOutputs : List EndpointRow := [([9,11,10,4,3,10,17,12,11,14],0,1),([9,11,10,8,13,10,3,7,12,9],0,1),([9,11,10,8,13,14,13,7,2,4],1,1)]

theorem saved_terminal_filter :
    savedRawRows.filter (fun result => terminal16ExactPrefixPossible result.1 6 result.2.1)=savedOutputs := by
  decide +kernel

theorem saved_query2931_coverage :
    FilteredEndpointCoverage savedTarget [] 1 1 2 6 savedOutputs := by
  intro result hResult hTerminal
  have hFiltered : result∈savedRawRows.filter
      (fun entry => terminal16ExactPrefixPossible entry.1 6 entry.2.1) :=
    List.mem_filter.mpr ⟨saved_raw_coverage result hResult,hTerminal⟩
  rw [saved_terminal_filter] at hFiltered
  exact hFiltered


#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_202
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_203
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_204
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_205
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_206
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_207
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_208
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_209
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_210
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_211
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_212
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_213
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_214
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_215
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_302
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_303
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5156
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5157
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5159
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5160
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5164
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5165
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5167
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5168
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5171
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5172
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5174
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5175
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5190
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5191
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5193
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5194
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5313
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5314
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5316
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5317
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5320
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5321
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5323
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5324
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5328
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5329
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5331
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5332
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5335
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5336
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5338
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5339
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5315
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5318
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5322
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5325
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5330
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5333
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5337
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5340
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5344
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5345
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5347
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5348
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5351
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5352
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5354
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5355
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5402
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5403
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5405
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5406
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5409
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5410
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5412
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5413
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5418
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5419
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5421
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5422
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5430
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5431
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5404
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5407
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5411
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5414
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5420
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5423
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5427
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5429
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5432
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5394
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5395
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5408
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5415
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5417
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5424
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5428
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5433
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5416
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5425
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5434
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5435
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5426
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5436
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5437
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_node_5438
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_raw_coverage
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_terminal_filter
#print axioms UniformCapLeftTailDynamics.PhaseElevenQuery2931Coverage.saved_query2931_coverage
end PhaseElevenQuery2931Coverage
end UniformCapLeftTailDynamics
