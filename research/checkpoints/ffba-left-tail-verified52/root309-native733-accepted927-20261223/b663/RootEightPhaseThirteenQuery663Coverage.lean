import P196.UniformCapLeftTailDynamics.RootEightCarryAnnotatedFilteredDAGCoverage
import P196.UniformCapLeftTailDynamics.RootEightClosingSavedEndpointRestrictionLocal03
import P196.UniformCapLeftTailDynamics.RootEightClosingSavedPairThirtySevenEndpointOne
import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenQuery2174Cells02
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirteenB663Cells

/-! Complete original saved-node coverage, preserving all root branches, edge order, endpoint pairs and raw alternatives. No inverse is evaluated by a certificate. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open CarryAnnotatedPrefixInverse CarryAnnotatedDAGCoverage
open CarryAnnotatedFilteredDAGCoverage TerminalSixteenExactReversePrefixBounds
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseThirteenQuery663Coverage

def saved_rows_828 : List EndpointRow := [([],1,0)]

theorem saved_node_828 :
    PlainNodeCoverage [] [] 0 0 1 0 9 saved_rows_828 := by
  exact plain_node_nil [] 0 0 1 0 9 saved_rows_828 (by decide)

def saved_rows_829 : List EndpointRow := [([],1,0)]

theorem saved_node_829 :
    PlainNodeCoverage [] [] 1 0 1 0 9 saved_rows_829 := by
  exact plain_node_nil [] 1 0 1 0 9 saved_rows_829 (by decide)

def saved_rows_834 : List EndpointRow := [([],0,0)]

theorem saved_node_834 :
    PlainNodeCoverage [] [] 0 1 0 0 8 saved_rows_834 := by
  exact plain_node_nil [] 0 1 0 0 8 saved_rows_834 (by decide)

def saved_rows_835 : List EndpointRow := [([],0,1)]

theorem saved_node_835 :
    PlainNodeCoverage [] [] 0 1 0 1 9 saved_rows_835 := by
  exact plain_node_nil [] 0 1 0 1 9 saved_rows_835 (by decide)

def saved_rows_839 : List EndpointRow := [([],0,0)]

theorem saved_node_839 :
    PlainNodeCoverage [] [] 1 0 0 0 9 saved_rows_839 := by
  exact plain_node_nil [] 1 0 0 0 9 saved_rows_839 (by decide)

def saved_rows_841 : List EndpointRow := [([],1,0)]

theorem saved_node_841 :
    PlainNodeCoverage [] [] 1 1 1 0 8 saved_rows_841 := by
  exact plain_node_nil [] 1 1 1 0 8 saved_rows_841 (by decide)

def saved_rows_842 : List EndpointRow := [([],1,1)]

theorem saved_node_842 :
    PlainNodeCoverage [] [] 1 1 1 1 9 saved_rows_842 := by
  exact plain_node_nil [] 1 1 1 1 9 saved_rows_842 (by decide)

def saved_rows_846 : List EndpointRow := [([],1,0)]

theorem saved_node_846 :
    PlainNodeCoverage [] [] 0 1 1 0 8 saved_rows_846 := by
  exact plain_node_nil [] 0 1 1 0 8 saved_rows_846 (by decide)

def saved_rows_847 : List EndpointRow := [([],1,1)]

theorem saved_node_847 :
    PlainNodeCoverage [] [] 0 1 1 1 9 saved_rows_847 := by
  exact plain_node_nil [] 0 1 1 1 9 saved_rows_847 (by decide)

def saved_rows_859 : List EndpointRow := [([],0,0)]

theorem saved_node_859 :
    PlainNodeCoverage [] [] 0 0 0 0 9 saved_rows_859 := by
  exact plain_node_nil [] 0 0 0 0 9 saved_rows_859 (by decide)

def saved_rows_4186 : List EndpointRow := [([9],1,0),([14],1,0)]

theorem saved_node_4186 :
    PlainNodeCoverage [16] [] 0 0 1 0 7 saved_rows_4186 := by
  have hChildren : ∀ e, e∈[(9,1,0),(14,1,0)] →
      PrefixTransitionCover [] [] 0 0
        (fun result => result∈saved_rows_4186) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_828 := saved_node_828 child hChild
      have hLift : ((saved_rows_828).map (prependEndpoint 9)).all
          (fun result => decide (result∈saved_rows_4186))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 9 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_829 := saved_node_829 child hChild
      have hLift : ((saved_rows_829).map (prependEndpoint 14)).all
          (fun result => decide (result∈saved_rows_4186))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 14 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 16 [] [] 0 0 1 0 7
    [(9,1,0),(14,1,0)] (fun result => result∈saved_rows_4186)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_000 hChildren result hResult

def saved_rows_4187 : List EndpointRow := []

theorem saved_node_4187 :
    PlainNodeCoverage [16] [] 0 0 1 1 8 saved_rows_4187 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [] [] 0 0
        (fun result => result∈saved_rows_4187) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 16 [] [] 0 0 1 1 8
    [] (fun result => result∈saved_rows_4187)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_001 hChildren result hResult

def saved_rows_4193 : List EndpointRow := [([14],0,0)]

theorem saved_node_4193 :
    PlainNodeCoverage [16] [] 1 0 1 0 7 saved_rows_4193 := by
  have hChildren : ∀ e, e∈[(14,0,0)] →
      PrefixTransitionCover [] [] 1 0
        (fun result => result∈saved_rows_4193) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl
    intro child hChild
    have hMember : child∈saved_rows_839 := saved_node_839 child hChild
    have hLift : ((saved_rows_839).map (prependEndpoint 14)).all
        (fun result => decide (result∈saved_rows_4193))=true := by decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 14 child)
      (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 16 [] [] 1 0 1 0 7
    [(14,0,0)] (fun result => result∈saved_rows_4193)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_002 hChildren result hResult

def saved_rows_4194 : List EndpointRow := [([18],1,0),([18],1,1)]

theorem saved_node_4194 :
    PlainNodeCoverage [16] [] 1 0 1 1 8 saved_rows_4194 := by
  have hChildren : ∀ e, e∈[(18,1,0),(18,1,1)] →
      PrefixTransitionCover [] [] 1 0
        (fun result => result∈saved_rows_4194) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_841 := saved_node_841 child hChild
      have hLift : ((saved_rows_841).map (prependEndpoint 18)).all
          (fun result => decide (result∈saved_rows_4194))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 18 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_842 := saved_node_842 child hChild
      have hLift : ((saved_rows_842).map (prependEndpoint 18)).all
          (fun result => decide (result∈saved_rows_4194))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 18 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 16 [] [] 1 0 1 1 8
    [(18,1,0),(18,1,1)] (fun result => result∈saved_rows_4194)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_003 hChildren result hResult

def saved_rows_4201 : List EndpointRow := [([4],1,0)]

theorem saved_node_4201 :
    PlainNodeCoverage [16] [] 0 0 0 0 7 saved_rows_4201 := by
  have hChildren : ∀ e, e∈[(4,1,0)] →
      PrefixTransitionCover [] [] 0 0
        (fun result => result∈saved_rows_4201) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl
    intro child hChild
    have hMember : child∈saved_rows_828 := saved_node_828 child hChild
    have hLift : ((saved_rows_828).map (prependEndpoint 4)).all
        (fun result => decide (result∈saved_rows_4201))=true := by decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 4 child)
      (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 16 [] [] 0 0 0 0 7
    [(4,1,0)] (fun result => result∈saved_rows_4201)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_004 hChildren result hResult

def saved_rows_4202 : List EndpointRow := [([9],0,0),([9],0,1)]

theorem saved_node_4202 :
    PlainNodeCoverage [16] [] 0 0 0 1 8 saved_rows_4202 := by
  have hChildren : ∀ e, e∈[(9,0,0),(9,0,1)] →
      PrefixTransitionCover [] [] 0 0
        (fun result => result∈saved_rows_4202) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_834 := saved_node_834 child hChild
      have hLift : ((saved_rows_834).map (prependEndpoint 9)).all
          (fun result => decide (result∈saved_rows_4202))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 9 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_835 := saved_node_835 child hChild
      have hLift : ((saved_rows_835).map (prependEndpoint 9)).all
          (fun result => decide (result∈saved_rows_4202))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 9 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 16 [] [] 0 0 0 1 8
    [(9,0,0),(9,0,1)] (fun result => result∈saved_rows_4202)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_005 hChildren result hResult

def saved_rows_4208 : List EndpointRow := [([4],0,0),([9],0,0)]

theorem saved_node_4208 :
    PlainNodeCoverage [16] [] 1 0 0 0 7 saved_rows_4208 := by
  have hChildren : ∀ e, e∈[(4,0,0),(9,0,0)] →
      PrefixTransitionCover [] [] 1 0
        (fun result => result∈saved_rows_4208) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_859 := saved_node_859 child hChild
      have hLift : ((saved_rows_859).map (prependEndpoint 4)).all
          (fun result => decide (result∈saved_rows_4208))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 4 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_839 := saved_node_839 child hChild
      have hLift : ((saved_rows_839).map (prependEndpoint 9)).all
          (fun result => decide (result∈saved_rows_4208))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 9 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 16 [] [] 1 0 0 0 7
    [(4,0,0),(9,0,0)] (fun result => result∈saved_rows_4208)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_006 hChildren result hResult

def saved_rows_4209 : List EndpointRow := [([8],1,0),([8],1,1)]

theorem saved_node_4209 :
    PlainNodeCoverage [16] [] 1 0 0 1 8 saved_rows_4209 := by
  have hChildren : ∀ e, e∈[(8,1,0),(8,1,1)] →
      PrefixTransitionCover [] [] 1 0
        (fun result => result∈saved_rows_4209) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_846 := saved_node_846 child hChild
      have hLift : ((saved_rows_846).map (prependEndpoint 8)).all
          (fun result => decide (result∈saved_rows_4209))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 8 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_847 := saved_node_847 child hChild
      have hLift : ((saved_rows_847).map (prependEndpoint 8)).all
          (fun result => decide (result∈saved_rows_4209))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 8 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 16 [] [] 1 0 0 1 8
    [(8,1,0),(8,1,1)] (fun result => result∈saved_rows_4209)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_007 hChildren result hResult

def saved_rows_62787 : List EndpointRow := [([3,9],1,0),([3,14],1,0)]

theorem saved_node_62787 :
    PlainNodeCoverage [17,16] [] 0 1 0 0 9 saved_rows_62787 := by
  have hChildren : ∀ e, e∈[(3,1,0),(3,1,1)] →
      PrefixTransitionCover [16] [] 0 1
        (fun result => result∈saved_rows_62787) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_4186 := saved_node_4186 child hChild
      have hLift : ((saved_rows_4186).map (prependEndpoint 3)).all
          (fun result => decide (result∈saved_rows_62787))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 3 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_4187 := saved_node_4187 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 17 [16] [] 0 1 0 0 9
    [(3,1,0),(3,1,1)] (fun result => result∈saved_rows_62787)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0311 hChildren result hResult

def saved_rows_62788 : List EndpointRow := [([3,4],1,0),([3,9],0,0),([3,9],0,1)]

theorem saved_node_62788 :
    PlainNodeCoverage [17,16] [] 1 1 0 0 9 saved_rows_62788 := by
  have hChildren : ∀ e, e∈[(3,0,0),(3,0,1)] →
      PrefixTransitionCover [16] [] 1 1
        (fun result => result∈saved_rows_62788) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_4201 := saved_node_4201 child hChild
      have hLift : ((saved_rows_4201).map (prependEndpoint 3)).all
          (fun result => decide (result∈saved_rows_62788))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 3 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_4202 := saved_node_4202 child hChild
      have hLift : ((saved_rows_4202).map (prependEndpoint 3)).all
          (fun result => decide (result∈saved_rows_62788))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 3 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 17 [16] [] 1 1 0 0 9
    [(3,0,0),(3,0,1)] (fun result => result∈saved_rows_62788)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0321 hChildren result hResult

def saved_rows_62796 : List EndpointRow := [([13,14],0,0),([13,18],1,0),([13,18],1,1)]

theorem saved_node_62796 :
    PlainNodeCoverage [17,16] [] 0 1 1 0 9 saved_rows_62796 := by
  have hChildren : ∀ e, e∈[(13,1,0),(13,1,1)] →
      PrefixTransitionCover [16] [] 0 1
        (fun result => result∈saved_rows_62796) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_4193 := saved_node_4193 child hChild
      have hLift : ((saved_rows_4193).map (prependEndpoint 13)).all
          (fun result => decide (result∈saved_rows_62796))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 13 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_4194 := saved_node_4194 child hChild
      have hLift : ((saved_rows_4194).map (prependEndpoint 13)).all
          (fun result => decide (result∈saved_rows_62796))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 13 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 17 [16] [] 0 1 1 0 9
    [(13,1,0),(13,1,1)] (fun result => result∈saved_rows_62796)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0314 hChildren result hResult

def saved_rows_62812 : List EndpointRow := [([13,4],0,0),([13,9],0,0),([13,8],1,0),([13,8],1,1)]

theorem saved_node_62812 :
    PlainNodeCoverage [17,16] [] 1 1 1 0 9 saved_rows_62812 := by
  have hChildren : ∀ e, e∈[(13,0,0),(13,0,1)] →
      PrefixTransitionCover [16] [] 1 1
        (fun result => result∈saved_rows_62812) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_4208 := saved_node_4208 child hChild
      have hLift : ((saved_rows_4208).map (prependEndpoint 13)).all
          (fun result => decide (result∈saved_rows_62812))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 13 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_4209 := saved_node_4209 child hChild
      have hLift : ((saved_rows_4209).map (prependEndpoint 13)).all
          (fun result => decide (result∈saved_rows_62812))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 13 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 17 [16] [] 1 1 1 0 9
    [(13,0,0),(13,0,1)] (fun result => result∈saved_rows_62812)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0324 hChildren result hResult

def saved_rows_62784 : List EndpointRow := []

theorem saved_node_62784 :
    PlainNodeCoverage [0,17,16] [] 1 0 1 0 1 saved_rows_62784 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [17,16] [] 1 0
        (fun result => result∈saved_rows_62784) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 0 [17,16] [] 1 0 1 0 1
    [] (fun result => result∈saved_rows_62784)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_008 hChildren result hResult

def saved_rows_62785 : List EndpointRow := []

theorem saved_node_62785 :
    PlainNodeCoverage [0,17,16] [] 1 0 1 1 2 saved_rows_62785 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [17,16] [] 1 0
        (fun result => result∈saved_rows_62785) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 0 [17,16] [] 1 0 1 1 2
    [] (fun result => result∈saved_rows_62785)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_009 hChildren result hResult

def saved_rows_62789 : List EndpointRow := [([4,3,9],1,0),([4,3,14],1,0),([9,3,4],1,0),([9,3,9],0,0),([9,3,9],0,1)]

theorem saved_node_62789 :
    PlainNodeCoverage [0,17,16] [] 1 1 0 0 0 saved_rows_62789 := by
  have hChildren : ∀ e, e∈[(4,0,0),(9,0,0)] →
      PrefixTransitionCover [17,16] [] 1 1
        (fun result => result∈saved_rows_62789) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62787 := saved_node_62787 child hChild
      have hLift : ((saved_rows_62787).map (prependEndpoint 4)).all
          (fun result => decide (result∈saved_rows_62789))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 4 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_62788 := saved_node_62788 child hChild
      have hLift : ((saved_rows_62788).map (prependEndpoint 9)).all
          (fun result => decide (result∈saved_rows_62789))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 9 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 0 [17,16] [] 1 1 0 0 0
    [(4,0,0),(9,0,0)] (fun result => result∈saved_rows_62789)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_011 hChildren result hResult

def saved_rows_62790 : List EndpointRow := []

theorem saved_node_62790 :
    PlainNodeCoverage [0,17,16] [] 1 1 0 1 1 saved_rows_62790 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [17,16] [] 1 1
        (fun result => result∈saved_rows_62790) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 0 [17,16] [] 1 1 0 1 1
    [] (fun result => result∈saved_rows_62790)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_012 hChildren result hResult

def saved_rows_62793 : List EndpointRow := []

theorem saved_node_62793 :
    PlainNodeCoverage [0,17,16] [] 0 0 1 0 1 saved_rows_62793 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [17,16] [] 0 0
        (fun result => result∈saved_rows_62793) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 0 [17,16] [] 0 0 1 0 1
    [] (fun result => result∈saved_rows_62793)
    UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_272 hChildren result hResult

def saved_rows_62794 : List EndpointRow := []

theorem saved_node_62794 :
    PlainNodeCoverage [0,17,16] [] 0 0 1 1 2 saved_rows_62794 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [17,16] [] 0 0
        (fun result => result∈saved_rows_62794) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 0 [17,16] [] 0 0 1 1 2
    [] (fun result => result∈saved_rows_62794)
    UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_273 hChildren result hResult

def saved_rows_62797 : List EndpointRow := [([4,13,14],0,0),([4,13,18],1,0),([4,13,18],1,1)]

theorem saved_node_62797 :
    PlainNodeCoverage [0,17,16] [] 0 1 0 0 0 saved_rows_62797 := by
  have hChildren : ∀ e, e∈[(4,1,0)] →
      PrefixTransitionCover [17,16] [] 0 1
        (fun result => result∈saved_rows_62797) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl
    intro child hChild
    have hMember : child∈saved_rows_62796 := saved_node_62796 child hChild
    have hLift : ((saved_rows_62796).map (prependEndpoint 4)).all
        (fun result => decide (result∈saved_rows_62797))=true := by decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 4 child)
      (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 0 [17,16] [] 0 1 0 0 0
    [(4,1,0)] (fun result => result∈saved_rows_62797)
    UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_152 hChildren result hResult

def saved_rows_62798 : List EndpointRow := []

theorem saved_node_62798 :
    PlainNodeCoverage [0,17,16] [] 0 1 0 1 1 saved_rows_62798 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [17,16] [] 0 1
        (fun result => result∈saved_rows_62798) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 0 [17,16] [] 0 1 0 1 1
    [] (fun result => result∈saved_rows_62798)
    UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_153 hChildren result hResult

def saved_rows_62802 : List EndpointRow := []

theorem saved_node_62802 :
    PlainNodeCoverage [0,17,16] [] 1 0 0 0 1 saved_rows_62802 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [17,16] [] 1 0
        (fun result => result∈saved_rows_62802) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 0 [17,16] [] 1 0 0 0 1
    [] (fun result => result∈saved_rows_62802)
    UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_282 hChildren result hResult

def saved_rows_62803 : List EndpointRow := []

theorem saved_node_62803 :
    PlainNodeCoverage [0,17,16] [] 1 0 0 1 2 saved_rows_62803 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [17,16] [] 1 0
        (fun result => result∈saved_rows_62803) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 0 [17,16] [] 1 0 0 1 2
    [] (fun result => result∈saved_rows_62803)
    UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_283 hChildren result hResult

def saved_rows_62805 : List EndpointRow := [([14,3,4],1,0),([14,3,9],0,0),([14,3,9],0,1)]

theorem saved_node_62805 :
    PlainNodeCoverage [0,17,16] [] 1 1 1 0 0 saved_rows_62805 := by
  have hChildren : ∀ e, e∈[(14,0,0)] →
      PrefixTransitionCover [17,16] [] 1 1
        (fun result => result∈saved_rows_62805) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl
    intro child hChild
    have hMember : child∈saved_rows_62788 := saved_node_62788 child hChild
    have hLift : ((saved_rows_62788).map (prependEndpoint 14)).all
        (fun result => decide (result∈saved_rows_62805))=true := by decide +kernel
    exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 14 child)
      (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 0 [17,16] [] 1 1 1 0 0
    [(14,0,0)] (fun result => result∈saved_rows_62805)
    UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_159 hChildren result hResult

def saved_rows_62806 : List EndpointRow := []

theorem saved_node_62806 :
    PlainNodeCoverage [0,17,16] [] 1 1 1 1 1 saved_rows_62806 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [17,16] [] 1 1
        (fun result => result∈saved_rows_62806) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 0 [17,16] [] 1 1 1 1 1
    [] (fun result => result∈saved_rows_62806)
    UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_160 hChildren result hResult

def saved_rows_62809 : List EndpointRow := []

theorem saved_node_62809 :
    PlainNodeCoverage [0,17,16] [] 0 0 0 0 1 saved_rows_62809 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [17,16] [] 0 0
        (fun result => result∈saved_rows_62809) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 0 [17,16] [] 0 0 0 0 1
    [] (fun result => result∈saved_rows_62809)
    UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_276 hChildren result hResult

def saved_rows_62810 : List EndpointRow := []

theorem saved_node_62810 :
    PlainNodeCoverage [0,17,16] [] 0 0 0 1 2 saved_rows_62810 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [17,16] [] 0 0
        (fun result => result∈saved_rows_62810) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 0 [17,16] [] 0 0 0 1 2
    [] (fun result => result∈saved_rows_62810)
    UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_277 hChildren result hResult

def saved_rows_62813 : List EndpointRow := [([9,13,14],0,0),([9,13,18],1,0),([9,13,18],1,1),([14,13,4],0,0),([14,13,9],0,0),([14,13,8],1,0),([14,13,8],1,1)]

theorem saved_node_62813 :
    PlainNodeCoverage [0,17,16] [] 0 1 1 0 0 saved_rows_62813 := by
  have hChildren : ∀ e, e∈[(9,1,0),(14,1,0)] →
      PrefixTransitionCover [17,16] [] 0 1
        (fun result => result∈saved_rows_62813) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62796 := saved_node_62796 child hChild
      have hLift : ((saved_rows_62796).map (prependEndpoint 9)).all
          (fun result => decide (result∈saved_rows_62813))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 9 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_62812 := saved_node_62812 child hChild
      have hLift : ((saved_rows_62812).map (prependEndpoint 14)).all
          (fun result => decide (result∈saved_rows_62813))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 14 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 0 [17,16] [] 0 1 1 0 0
    [(9,1,0),(14,1,0)] (fun result => result∈saved_rows_62813)
    UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_156 hChildren result hResult

def saved_rows_62814 : List EndpointRow := []

theorem saved_node_62814 :
    PlainNodeCoverage [0,17,16] [] 0 1 1 1 1 saved_rows_62814 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [17,16] [] 0 1
        (fun result => result∈saved_rows_62814) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 0 [17,16] [] 0 1 1 1 1
    [] (fun result => result∈saved_rows_62814)
    UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_157 hChildren result hResult

def saved_rows_62786 : List EndpointRow := []

theorem saved_node_62786 :
    PlainNodeCoverage [4,0,17,16] [] 0 0 1 0 3 saved_rows_62786 := by
  have hChildren : ∀ e, e∈[(10,1,0),(10,1,1)] →
      PrefixTransitionCover [0,17,16] [] 0 0
        (fun result => result∈saved_rows_62786) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62784 := saved_node_62784 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_62785 := saved_node_62785 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 4 [0,17,16] [] 0 0 1 0 3
    [(10,1,0),(10,1,1)] (fun result => result∈saved_rows_62786)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_010 hChildren result hResult

def saved_rows_62791 : List EndpointRow := [([15,4,3,9],1,0),([15,4,3,14],1,0),([15,9,3,4],1,0),([15,9,3,9],0,0),([15,9,3,9],0,1)]

theorem saved_node_62791 :
    PlainNodeCoverage [4,0,17,16] [] 0 0 1 1 4 saved_rows_62791 := by
  have hChildren : ∀ e, e∈[(15,0,0),(15,0,1)] →
      PrefixTransitionCover [0,17,16] [] 0 0
        (fun result => result∈saved_rows_62791) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62789 := saved_node_62789 child hChild
      have hLift : ((saved_rows_62789).map (prependEndpoint 15)).all
          (fun result => decide (result∈saved_rows_62791))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 15 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_62790 := saved_node_62790 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 4 [0,17,16] [] 0 0 1 1 4
    [(15,0,0),(15,0,1)] (fun result => result∈saved_rows_62791)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_013 hChildren result hResult

def saved_rows_62795 : List EndpointRow := []

theorem saved_node_62795 :
    PlainNodeCoverage [4,0,17,16] [] 0 1 0 0 2 saved_rows_62795 := by
  have hChildren : ∀ e, e∈[(0,1,0),(0,1,1)] →
      PrefixTransitionCover [0,17,16] [] 0 1
        (fun result => result∈saved_rows_62795) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62793 := saved_node_62793 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_62794 := saved_node_62794 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 4 [0,17,16] [] 0 1 0 0 2
    [(0,1,0),(0,1,1)] (fun result => result∈saved_rows_62795)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_014 hChildren result hResult

def saved_rows_62799 : List EndpointRow := [([5,4,13,14],0,0),([5,4,13,18],1,0),([5,4,13,18],1,1)]

theorem saved_node_62799 :
    PlainNodeCoverage [4,0,17,16] [] 0 1 0 1 3 saved_rows_62799 := by
  have hChildren : ∀ e, e∈[(5,0,0),(5,0,1)] →
      PrefixTransitionCover [0,17,16] [] 0 1
        (fun result => result∈saved_rows_62799) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62797 := saved_node_62797 child hChild
      have hLift : ((saved_rows_62797).map (prependEndpoint 5)).all
          (fun result => decide (result∈saved_rows_62799))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 5 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_62798 := saved_node_62798 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 4 [0,17,16] [] 0 1 0 1 3
    [(5,0,0),(5,0,1)] (fun result => result∈saved_rows_62799)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_015 hChildren result hResult

def saved_rows_62804 : List EndpointRow := []

theorem saved_node_62804 :
    PlainNodeCoverage [4,0,17,16] [] 1 0 1 0 3 saved_rows_62804 := by
  have hChildren : ∀ e, e∈[(10,0,0),(10,0,1)] →
      PrefixTransitionCover [0,17,16] [] 1 0
        (fun result => result∈saved_rows_62804) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62802 := saved_node_62802 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_62803 := saved_node_62803 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 4 [0,17,16] [] 1 0 1 0 3
    [(10,0,0),(10,0,1)] (fun result => result∈saved_rows_62804)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_017 hChildren result hResult

def saved_rows_62807 : List EndpointRow := [([14,14,3,4],1,0),([14,14,3,9],0,0),([14,14,3,9],0,1)]

theorem saved_node_62807 :
    PlainNodeCoverage [4,0,17,16] [] 1 0 1 1 4 saved_rows_62807 := by
  have hChildren : ∀ e, e∈[(14,1,0),(14,1,1)] →
      PrefixTransitionCover [0,17,16] [] 1 0
        (fun result => result∈saved_rows_62807) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62805 := saved_node_62805 child hChild
      have hLift : ((saved_rows_62805).map (prependEndpoint 14)).all
          (fun result => decide (result∈saved_rows_62807))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 14 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_62806 := saved_node_62806 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 4 [0,17,16] [] 1 0 1 1 4
    [(14,1,0),(14,1,1)] (fun result => result∈saved_rows_62807)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_018 hChildren result hResult

def saved_rows_62811 : List EndpointRow := []

theorem saved_node_62811 :
    PlainNodeCoverage [4,0,17,16] [] 1 1 0 0 2 saved_rows_62811 := by
  have hChildren : ∀ e, e∈[(0,0,0),(0,0,1)] →
      PrefixTransitionCover [0,17,16] [] 1 1
        (fun result => result∈saved_rows_62811) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62809 := saved_node_62809 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_62810 := saved_node_62810 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 4 [0,17,16] [] 1 1 0 0 2
    [(0,0,0),(0,0,1)] (fun result => result∈saved_rows_62811)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_020 hChildren result hResult

def saved_rows_62815 : List EndpointRow := [([4,9,13,14],0,0),([4,9,13,18],1,0),([4,9,13,18],1,1),([4,14,13,4],0,0),([4,14,13,9],0,0),([4,14,13,8],1,0),([4,14,13,8],1,1)]

theorem saved_node_62815 :
    PlainNodeCoverage [4,0,17,16] [] 1 1 0 1 3 saved_rows_62815 := by
  have hChildren : ∀ e, e∈[(4,1,0),(4,1,1)] →
      PrefixTransitionCover [0,17,16] [] 1 1
        (fun result => result∈saved_rows_62815) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62813 := saved_node_62813 child hChild
      have hLift : ((saved_rows_62813).map (prependEndpoint 4)).all
          (fun result => decide (result∈saved_rows_62815))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 4 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_62814 := saved_node_62814 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 4 [0,17,16] [] 1 1 0 1 3
    [(4,1,0),(4,1,1)] (fun result => result∈saved_rows_62815)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_021 hChildren result hResult

def saved_rows_62819 : List EndpointRow := []

theorem saved_node_62819 :
    PlainNodeCoverage [4,0,17,16] [] 0 0 0 0 3 saved_rows_62819 := by
  have hChildren : ∀ e, e∈[(0,1,0),(0,1,1)] →
      PrefixTransitionCover [0,17,16] [] 0 0
        (fun result => result∈saved_rows_62819) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62793 := saved_node_62793 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_62794 := saved_node_62794 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 4 [0,17,16] [] 0 0 0 0 3
    [(0,1,0),(0,1,1)] (fun result => result∈saved_rows_62819)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_024 hChildren result hResult

def saved_rows_62820 : List EndpointRow := [([5,4,13,14],0,0),([5,4,13,18],1,0),([5,4,13,18],1,1)]

theorem saved_node_62820 :
    PlainNodeCoverage [4,0,17,16] [] 0 0 0 1 4 saved_rows_62820 := by
  have hChildren : ∀ e, e∈[(5,0,0),(5,0,1)] →
      PrefixTransitionCover [0,17,16] [] 0 0
        (fun result => result∈saved_rows_62820) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62797 := saved_node_62797 child hChild
      have hLift : ((saved_rows_62797).map (prependEndpoint 5)).all
          (fun result => decide (result∈saved_rows_62820))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 5 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_62798 := saved_node_62798 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 4 [0,17,16] [] 0 0 0 1 4
    [(5,0,0),(5,0,1)] (fun result => result∈saved_rows_62820)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_025 hChildren result hResult

def saved_rows_62822 : List EndpointRow := []

theorem saved_node_62822 :
    PlainNodeCoverage [4,0,17,16] [] 0 1 1 0 2 saved_rows_62822 := by
  have hChildren : ∀ e, e∈[(10,1,0),(10,1,1)] →
      PrefixTransitionCover [0,17,16] [] 0 1
        (fun result => result∈saved_rows_62822) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62784 := saved_node_62784 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_62785 := saved_node_62785 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 4 [0,17,16] [] 0 1 1 0 2
    [(10,1,0),(10,1,1)] (fun result => result∈saved_rows_62822)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_026 hChildren result hResult

def saved_rows_62823 : List EndpointRow := [([15,4,3,9],1,0),([15,4,3,14],1,0),([15,9,3,4],1,0),([15,9,3,9],0,0),([15,9,3,9],0,1)]

theorem saved_node_62823 :
    PlainNodeCoverage [4,0,17,16] [] 0 1 1 1 3 saved_rows_62823 := by
  have hChildren : ∀ e, e∈[(15,0,0),(15,0,1)] →
      PrefixTransitionCover [0,17,16] [] 0 1
        (fun result => result∈saved_rows_62823) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62789 := saved_node_62789 child hChild
      have hLift : ((saved_rows_62789).map (prependEndpoint 15)).all
          (fun result => decide (result∈saved_rows_62823))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 15 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_62790 := saved_node_62790 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 4 [0,17,16] [] 0 1 1 1 3
    [(15,0,0),(15,0,1)] (fun result => result∈saved_rows_62823)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_027 hChildren result hResult

def saved_rows_62826 : List EndpointRow := []

theorem saved_node_62826 :
    PlainNodeCoverage [4,0,17,16] [] 1 0 0 0 3 saved_rows_62826 := by
  have hChildren : ∀ e, e∈[(0,0,0),(0,0,1)] →
      PrefixTransitionCover [0,17,16] [] 1 0
        (fun result => result∈saved_rows_62826) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62809 := saved_node_62809 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_62810 := saved_node_62810 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 4 [0,17,16] [] 1 0 0 0 3
    [(0,0,0),(0,0,1)] (fun result => result∈saved_rows_62826)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_029 hChildren result hResult

def saved_rows_62827 : List EndpointRow := [([4,9,13,14],0,0),([4,9,13,18],1,0),([4,9,13,18],1,1),([4,14,13,4],0,0),([4,14,13,9],0,0),([4,14,13,8],1,0),([4,14,13,8],1,1)]

theorem saved_node_62827 :
    PlainNodeCoverage [4,0,17,16] [] 1 0 0 1 4 saved_rows_62827 := by
  have hChildren : ∀ e, e∈[(4,1,0),(4,1,1)] →
      PrefixTransitionCover [0,17,16] [] 1 0
        (fun result => result∈saved_rows_62827) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62813 := saved_node_62813 child hChild
      have hLift : ((saved_rows_62813).map (prependEndpoint 4)).all
          (fun result => decide (result∈saved_rows_62827))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 4 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_62814 := saved_node_62814 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 4 [0,17,16] [] 1 0 0 1 4
    [(4,1,0),(4,1,1)] (fun result => result∈saved_rows_62827)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_030 hChildren result hResult

def saved_rows_62829 : List EndpointRow := []

theorem saved_node_62829 :
    PlainNodeCoverage [4,0,17,16] [] 1 1 1 0 2 saved_rows_62829 := by
  have hChildren : ∀ e, e∈[(10,0,0),(10,0,1)] →
      PrefixTransitionCover [0,17,16] [] 1 1
        (fun result => result∈saved_rows_62829) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62802 := saved_node_62802 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_62803 := saved_node_62803 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 4 [0,17,16] [] 1 1 1 0 2
    [(10,0,0),(10,0,1)] (fun result => result∈saved_rows_62829)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_031 hChildren result hResult

def saved_rows_62830 : List EndpointRow := [([14,14,3,4],1,0),([14,14,3,9],0,0),([14,14,3,9],0,1)]

theorem saved_node_62830 :
    PlainNodeCoverage [4,0,17,16] [] 1 1 1 1 3 saved_rows_62830 := by
  have hChildren : ∀ e, e∈[(14,1,0),(14,1,1)] →
      PrefixTransitionCover [0,17,16] [] 1 1
        (fun result => result∈saved_rows_62830) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62805 := saved_node_62805 child hChild
      have hLift : ((saved_rows_62805).map (prependEndpoint 14)).all
          (fun result => decide (result∈saved_rows_62830))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 14 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_62806 := saved_node_62806 child hChild
      exact False.elim (List.not_mem_nil hMember)
  intro result hResult
  exact prefix_cons_cover_of_edges 4 [0,17,16] [] 1 1 1 1 3
    [(14,1,0),(14,1,1)] (fun result => result∈saved_rows_62830)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_032 hChildren result hResult

def saved_rows_62792 : List EndpointRow := [([1,15,4,3,9],1,0),([1,15,4,3,14],1,0),([1,15,9,3,4],1,0),([1,15,9,3,9],0,0),([1,15,9,3,9],0,1)]

theorem saved_node_62792 :
    PlainNodeCoverage [10,4,0,17,16] [] 0 0 0 0 7 saved_rows_62792 := by
  have hChildren : ∀ e, e∈[(1,1,0),(1,1,1)] →
      PrefixTransitionCover [4,0,17,16] [] 0 0
        (fun result => result∈saved_rows_62792) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62786 := saved_node_62786 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_62791 := saved_node_62791 child hChild
      have hLift : ((saved_rows_62791).map (prependEndpoint 1)).all
          (fun result => decide (result∈saved_rows_62792))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 1 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [4,0,17,16] [] 0 0 0 0 7
    [(1,1,0),(1,1,1)] (fun result => result∈saved_rows_62792)
    UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1248 hChildren result hResult

def saved_rows_62800 : List EndpointRow := [([6,5,4,13,14],0,0),([6,5,4,13,18],1,0),([6,5,4,13,18],1,1)]

theorem saved_node_62800 :
    PlainNodeCoverage [10,4,0,17,16] [] 0 0 0 1 8 saved_rows_62800 := by
  have hChildren : ∀ e, e∈[(6,0,0),(6,0,1)] →
      PrefixTransitionCover [4,0,17,16] [] 0 0
        (fun result => result∈saved_rows_62800) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62795 := saved_node_62795 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_62799 := saved_node_62799 child hChild
      have hLift : ((saved_rows_62799).map (prependEndpoint 6)).all
          (fun result => decide (result∈saved_rows_62800))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 6 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [4,0,17,16] [] 0 0 0 1 8
    [(6,0,0),(6,0,1)] (fun result => result∈saved_rows_62800)
    UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1249 hChildren result hResult

def saved_rows_62808 : List EndpointRow := [([11,14,14,3,4],1,0),([11,14,14,3,9],0,0),([11,14,14,3,9],0,1)]

theorem saved_node_62808 :
    PlainNodeCoverage [10,4,0,17,16] [] 0 1 1 0 6 saved_rows_62808 := by
  have hChildren : ∀ e, e∈[(11,1,0),(11,1,1)] →
      PrefixTransitionCover [4,0,17,16] [] 0 1
        (fun result => result∈saved_rows_62808) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62804 := saved_node_62804 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_62807 := saved_node_62807 child hChild
      have hLift : ((saved_rows_62807).map (prependEndpoint 11)).all
          (fun result => decide (result∈saved_rows_62808))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 11 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [4,0,17,16] [] 0 1 1 0 6
    [(11,1,0),(11,1,1)] (fun result => result∈saved_rows_62808)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_019 hChildren result hResult

def saved_rows_62816 : List EndpointRow := [([16,4,9,13,14],0,0),([16,4,9,13,18],1,0),([16,4,9,13,18],1,1),([16,4,14,13,4],0,0),([16,4,14,13,9],0,0),([16,4,14,13,8],1,0),([16,4,14,13,8],1,1)]

theorem saved_node_62816 :
    PlainNodeCoverage [10,4,0,17,16] [] 0 1 1 1 7 saved_rows_62816 := by
  have hChildren : ∀ e, e∈[(16,0,0),(16,0,1)] →
      PrefixTransitionCover [4,0,17,16] [] 0 1
        (fun result => result∈saved_rows_62816) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62811 := saved_node_62811 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_62815 := saved_node_62815 child hChild
      have hLift : ((saved_rows_62815).map (prependEndpoint 16)).all
          (fun result => decide (result∈saved_rows_62816))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 16 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [4,0,17,16] [] 0 1 1 1 7
    [(16,0,0),(16,0,1)] (fun result => result∈saved_rows_62816)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_022 hChildren result hResult

def saved_rows_62821 : List EndpointRow := [([1,5,4,13,14],0,0),([1,5,4,13,18],1,0),([1,5,4,13,18],1,1)]

theorem saved_node_62821 :
    PlainNodeCoverage [10,4,0,17,16] [] 1 0 0 0 7 saved_rows_62821 := by
  have hChildren : ∀ e, e∈[(1,0,0),(1,0,1)] →
      PrefixTransitionCover [4,0,17,16] [] 1 0
        (fun result => result∈saved_rows_62821) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62819 := saved_node_62819 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_62820 := saved_node_62820 child hChild
      have hLift : ((saved_rows_62820).map (prependEndpoint 1)).all
          (fun result => decide (result∈saved_rows_62821))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 1 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [4,0,17,16] [] 1 0 0 0 7
    [(1,0,0),(1,0,1)] (fun result => result∈saved_rows_62821)
    UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1264 hChildren result hResult

def saved_rows_62824 : List EndpointRow := [([5,15,4,3,9],1,0),([5,15,4,3,14],1,0),([5,15,9,3,4],1,0),([5,15,9,3,9],0,0),([5,15,9,3,9],0,1)]

theorem saved_node_62824 :
    PlainNodeCoverage [10,4,0,17,16] [] 1 0 0 1 8 saved_rows_62824 := by
  have hChildren : ∀ e, e∈[(5,1,0),(5,1,1)] →
      PrefixTransitionCover [4,0,17,16] [] 1 0
        (fun result => result∈saved_rows_62824) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62822 := saved_node_62822 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_62823 := saved_node_62823 child hChild
      have hLift : ((saved_rows_62823).map (prependEndpoint 5)).all
          (fun result => decide (result∈saved_rows_62824))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 5 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [4,0,17,16] [] 1 0 0 1 8
    [(5,1,0),(5,1,1)] (fun result => result∈saved_rows_62824)
    UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1265 hChildren result hResult

def saved_rows_62828 : List EndpointRow := [([11,4,9,13,14],0,0),([11,4,9,13,18],1,0),([11,4,9,13,18],1,1),([11,4,14,13,4],0,0),([11,4,14,13,9],0,0),([11,4,14,13,8],1,0),([11,4,14,13,8],1,1)]

theorem saved_node_62828 :
    PlainNodeCoverage [10,4,0,17,16] [] 1 1 1 0 6 saved_rows_62828 := by
  have hChildren : ∀ e, e∈[(11,0,0),(11,0,1)] →
      PrefixTransitionCover [4,0,17,16] [] 1 1
        (fun result => result∈saved_rows_62828) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62826 := saved_node_62826 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_62827 := saved_node_62827 child hChild
      have hLift : ((saved_rows_62827).map (prependEndpoint 11)).all
          (fun result => decide (result∈saved_rows_62828))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 11 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [4,0,17,16] [] 1 1 1 0 6
    [(11,0,0),(11,0,1)] (fun result => result∈saved_rows_62828)
    UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1267 hChildren result hResult

def saved_rows_62831 : List EndpointRow := [([15,14,14,3,4],1,0),([15,14,14,3,9],0,0),([15,14,14,3,9],0,1)]

theorem saved_node_62831 :
    PlainNodeCoverage [10,4,0,17,16] [] 1 1 1 1 7 saved_rows_62831 := by
  have hChildren : ∀ e, e∈[(15,1,0),(15,1,1)] →
      PrefixTransitionCover [4,0,17,16] [] 1 1
        (fun result => result∈saved_rows_62831) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62829 := saved_node_62829 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_62830 := saved_node_62830 child hChild
      have hLift : ((saved_rows_62830).map (prependEndpoint 15)).all
          (fun result => decide (result∈saved_rows_62831))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 15 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [4,0,17,16] [] 1 1 1 1 7
    [(15,1,0),(15,1,1)] (fun result => result∈saved_rows_62831)
    UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1268 hChildren result hResult

def saved_rows_62835 : List EndpointRow := [([11,14,14,3,4],1,0),([11,14,14,3,9],0,0),([11,14,14,3,9],0,1)]

theorem saved_node_62835 :
    PlainNodeCoverage [10,4,0,17,16] [] 0 0 1 0 7 saved_rows_62835 := by
  have hChildren : ∀ e, e∈[(11,1,0),(11,1,1)] →
      PrefixTransitionCover [4,0,17,16] [] 0 0
        (fun result => result∈saved_rows_62835) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62804 := saved_node_62804 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_62807 := saved_node_62807 child hChild
      have hLift : ((saved_rows_62807).map (prependEndpoint 11)).all
          (fun result => decide (result∈saved_rows_62835))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 11 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [4,0,17,16] [] 0 0 1 0 7
    [(11,1,0),(11,1,1)] (fun result => result∈saved_rows_62835)
    UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1227 hChildren result hResult

def saved_rows_62836 : List EndpointRow := [([16,4,9,13,14],0,0),([16,4,9,13,18],1,0),([16,4,9,13,18],1,1),([16,4,14,13,4],0,0),([16,4,14,13,9],0,0),([16,4,14,13,8],1,0),([16,4,14,13,8],1,1)]

theorem saved_node_62836 :
    PlainNodeCoverage [10,4,0,17,16] [] 0 0 1 1 8 saved_rows_62836 := by
  have hChildren : ∀ e, e∈[(16,0,0),(16,0,1)] →
      PrefixTransitionCover [4,0,17,16] [] 0 0
        (fun result => result∈saved_rows_62836) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62811 := saved_node_62811 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_62815 := saved_node_62815 child hChild
      have hLift : ((saved_rows_62815).map (prependEndpoint 16)).all
          (fun result => decide (result∈saved_rows_62836))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 16 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [4,0,17,16] [] 0 0 1 1 8
    [(16,0,0),(16,0,1)] (fun result => result∈saved_rows_62836)
    UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1231 hChildren result hResult

def saved_rows_62838 : List EndpointRow := [([1,15,4,3,9],1,0),([1,15,4,3,14],1,0),([1,15,9,3,4],1,0),([1,15,9,3,9],0,0),([1,15,9,3,9],0,1)]

theorem saved_node_62838 :
    PlainNodeCoverage [10,4,0,17,16] [] 0 1 0 0 6 saved_rows_62838 := by
  have hChildren : ∀ e, e∈[(1,1,0),(1,1,1)] →
      PrefixTransitionCover [4,0,17,16] [] 0 1
        (fun result => result∈saved_rows_62838) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62786 := saved_node_62786 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_62791 := saved_node_62791 child hChild
      have hLift : ((saved_rows_62791).map (prependEndpoint 1)).all
          (fun result => decide (result∈saved_rows_62838))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 1 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [4,0,17,16] [] 0 1 0 0 6
    [(1,1,0),(1,1,1)] (fun result => result∈saved_rows_62838)
    UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1235 hChildren result hResult

def saved_rows_62839 : List EndpointRow := [([6,5,4,13,14],0,0),([6,5,4,13,18],1,0),([6,5,4,13,18],1,1)]

theorem saved_node_62839 :
    PlainNodeCoverage [10,4,0,17,16] [] 0 1 0 1 7 saved_rows_62839 := by
  have hChildren : ∀ e, e∈[(6,0,0),(6,0,1)] →
      PrefixTransitionCover [4,0,17,16] [] 0 1
        (fun result => result∈saved_rows_62839) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62795 := saved_node_62795 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_62799 := saved_node_62799 child hChild
      have hLift : ((saved_rows_62799).map (prependEndpoint 6)).all
          (fun result => decide (result∈saved_rows_62839))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 6 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [4,0,17,16] [] 0 1 0 1 7
    [(6,0,0),(6,0,1)] (fun result => result∈saved_rows_62839)
    UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1239 hChildren result hResult

def saved_rows_62842 : List EndpointRow := [([11,4,9,13,14],0,0),([11,4,9,13,18],1,0),([11,4,9,13,18],1,1),([11,4,14,13,4],0,0),([11,4,14,13,9],0,0),([11,4,14,13,8],1,0),([11,4,14,13,8],1,1)]

theorem saved_node_62842 :
    PlainNodeCoverage [10,4,0,17,16] [] 1 0 1 0 7 saved_rows_62842 := by
  have hChildren : ∀ e, e∈[(11,0,0),(11,0,1)] →
      PrefixTransitionCover [4,0,17,16] [] 1 0
        (fun result => result∈saved_rows_62842) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62826 := saved_node_62826 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_62827 := saved_node_62827 child hChild
      have hLift : ((saved_rows_62827).map (prependEndpoint 11)).all
          (fun result => decide (result∈saved_rows_62842))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 11 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [4,0,17,16] [] 1 0 1 0 7
    [(11,0,0),(11,0,1)] (fun result => result∈saved_rows_62842)
    UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1218 hChildren result hResult

def saved_rows_62843 : List EndpointRow := [([15,14,14,3,4],1,0),([15,14,14,3,9],0,0),([15,14,14,3,9],0,1)]

theorem saved_node_62843 :
    PlainNodeCoverage [10,4,0,17,16] [] 1 0 1 1 8 saved_rows_62843 := by
  have hChildren : ∀ e, e∈[(15,1,0),(15,1,1)] →
      PrefixTransitionCover [4,0,17,16] [] 1 0
        (fun result => result∈saved_rows_62843) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62829 := saved_node_62829 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_62830 := saved_node_62830 child hChild
      have hLift : ((saved_rows_62830).map (prependEndpoint 15)).all
          (fun result => decide (result∈saved_rows_62843))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 15 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [4,0,17,16] [] 1 0 1 1 8
    [(15,1,0),(15,1,1)] (fun result => result∈saved_rows_62843)
    UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1222 hChildren result hResult

def saved_rows_62845 : List EndpointRow := [([1,5,4,13,14],0,0),([1,5,4,13,18],1,0),([1,5,4,13,18],1,1)]

theorem saved_node_62845 :
    PlainNodeCoverage [10,4,0,17,16] [] 1 1 0 0 6 saved_rows_62845 := by
  have hChildren : ∀ e, e∈[(1,0,0),(1,0,1)] →
      PrefixTransitionCover [4,0,17,16] [] 1 1
        (fun result => result∈saved_rows_62845) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62819 := saved_node_62819 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_62820 := saved_node_62820 child hChild
      have hLift : ((saved_rows_62820).map (prependEndpoint 1)).all
          (fun result => decide (result∈saved_rows_62845))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 1 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [4,0,17,16] [] 1 1 0 0 6
    [(1,0,0),(1,0,1)] (fun result => result∈saved_rows_62845)
    UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1255 hChildren result hResult

def saved_rows_62846 : List EndpointRow := [([5,15,4,3,9],1,0),([5,15,4,3,14],1,0),([5,15,9,3,4],1,0),([5,15,9,3,9],0,0),([5,15,9,3,9],0,1)]

theorem saved_node_62846 :
    PlainNodeCoverage [10,4,0,17,16] [] 1 1 0 1 7 saved_rows_62846 := by
  have hChildren : ∀ e, e∈[(5,1,0),(5,1,1)] →
      PrefixTransitionCover [4,0,17,16] [] 1 1
        (fun result => result∈saved_rows_62846) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62822 := saved_node_62822 child hChild
      exact False.elim (List.not_mem_nil hMember)
    · intro child hChild
      have hMember : child∈saved_rows_62823 := saved_node_62823 child hChild
      have hLift : ((saved_rows_62823).map (prependEndpoint 5)).all
          (fun result => decide (result∈saved_rows_62846))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 5 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [4,0,17,16] [] 1 1 0 1 7
    [(5,1,0),(5,1,1)] (fun result => result∈saved_rows_62846)
    UniformCapLeftTailDynamics.ClosingSavedPairThirtySevenEndpointOne.savedEdges_1259 hChildren result hResult

def saved_rows_62801 : List EndpointRow := [([3,1,15,4,3,9],1,0),([3,1,15,4,3,14],1,0),([3,1,15,9,3,4],1,0),([3,1,15,9,3,9],0,0),([3,1,15,9,3,9],0,1),([3,6,5,4,13,14],0,0),([3,6,5,4,13,18],1,0),([3,6,5,4,13,18],1,1)]

theorem saved_node_62801 :
    PlainNodeCoverage [9,10,4,0,17,16] [] 1 0 0 0 2 saved_rows_62801 := by
  have hChildren : ∀ e, e∈[(3,0,0),(3,0,1)] →
      PrefixTransitionCover [10,4,0,17,16] [] 1 0
        (fun result => result∈saved_rows_62801) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62792 := saved_node_62792 child hChild
      have hLift : ((saved_rows_62792).map (prependEndpoint 3)).all
          (fun result => decide (result∈saved_rows_62801))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 3 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_62800 := saved_node_62800 child hChild
      have hLift : ((saved_rows_62800).map (prependEndpoint 3)).all
          (fun result => decide (result∈saved_rows_62801))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 3 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 9 [10,4,0,17,16] [] 1 0 0 0 2
    [(3,0,0),(3,0,1)] (fun result => result∈saved_rows_62801)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_016 hChildren result hResult

def saved_rows_62817 : List EndpointRow := [([7,11,14,14,3,4],1,0),([7,11,14,14,3,9],0,0),([7,11,14,14,3,9],0,1),([7,16,4,9,13,14],0,0),([7,16,4,9,13,18],1,0),([7,16,4,9,13,18],1,1),([7,16,4,14,13,4],0,0),([7,16,4,14,13,9],0,0),([7,16,4,14,13,8],1,0),([7,16,4,14,13,8],1,1)]

theorem saved_node_62817 :
    PlainNodeCoverage [9,10,4,0,17,16] [] 1 0 0 1 3 saved_rows_62817 := by
  have hChildren : ∀ e, e∈[(7,1,0),(7,1,1)] →
      PrefixTransitionCover [10,4,0,17,16] [] 1 0
        (fun result => result∈saved_rows_62817) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62808 := saved_node_62808 child hChild
      have hLift : ((saved_rows_62808).map (prependEndpoint 7)).all
          (fun result => decide (result∈saved_rows_62817))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 7 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_62816 := saved_node_62816 child hChild
      have hLift : ((saved_rows_62816).map (prependEndpoint 7)).all
          (fun result => decide (result∈saved_rows_62817))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 7 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 9 [10,4,0,17,16] [] 1 0 0 1 3
    [(7,1,0),(7,1,1)] (fun result => result∈saved_rows_62817)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_023 hChildren result hResult

def saved_rows_62825 : List EndpointRow := [([13,1,5,4,13,14],0,0),([13,1,5,4,13,18],1,0),([13,1,5,4,13,18],1,1),([13,5,15,4,3,9],1,0),([13,5,15,4,3,14],1,0),([13,5,15,9,3,4],1,0),([13,5,15,9,3,9],0,0),([13,5,15,9,3,9],0,1)]

theorem saved_node_62825 :
    PlainNodeCoverage [9,10,4,0,17,16] [] 1 1 1 0 1 saved_rows_62825 := by
  have hChildren : ∀ e, e∈[(13,0,0),(13,0,1)] →
      PrefixTransitionCover [10,4,0,17,16] [] 1 1
        (fun result => result∈saved_rows_62825) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62821 := saved_node_62821 child hChild
      have hLift : ((saved_rows_62821).map (prependEndpoint 13)).all
          (fun result => decide (result∈saved_rows_62825))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 13 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_62824 := saved_node_62824 child hChild
      have hLift : ((saved_rows_62824).map (prependEndpoint 13)).all
          (fun result => decide (result∈saved_rows_62825))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 13 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 9 [10,4,0,17,16] [] 1 1 1 0 1
    [(13,0,0),(13,0,1)] (fun result => result∈saved_rows_62825)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_028 hChildren result hResult

def saved_rows_62832 : List EndpointRow := [([17,11,4,9,13,14],0,0),([17,11,4,9,13,18],1,0),([17,11,4,9,13,18],1,1),([17,11,4,14,13,4],0,0),([17,11,4,14,13,9],0,0),([17,11,4,14,13,8],1,0),([17,11,4,14,13,8],1,1),([17,15,14,14,3,4],1,0),([17,15,14,14,3,9],0,0),([17,15,14,14,3,9],0,1)]

theorem saved_node_62832 :
    PlainNodeCoverage [9,10,4,0,17,16] [] 1 1 1 1 2 saved_rows_62832 := by
  have hChildren : ∀ e, e∈[(17,1,0),(17,1,1)] →
      PrefixTransitionCover [10,4,0,17,16] [] 1 1
        (fun result => result∈saved_rows_62832) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62828 := saved_node_62828 child hChild
      have hLift : ((saved_rows_62828).map (prependEndpoint 17)).all
          (fun result => decide (result∈saved_rows_62832))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 17 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_62831 := saved_node_62831 child hChild
      have hLift : ((saved_rows_62831).map (prependEndpoint 17)).all
          (fun result => decide (result∈saved_rows_62832))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 17 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 9 [10,4,0,17,16] [] 1 1 1 1 2
    [(17,1,0),(17,1,1)] (fun result => result∈saved_rows_62832)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_033 hChildren result hResult

def saved_rows_62837 : List EndpointRow := [([3,11,14,14,3,4],1,0),([3,11,14,14,3,9],0,0),([3,11,14,14,3,9],0,1),([3,16,4,9,13,14],0,0),([3,16,4,9,13,18],1,0),([3,16,4,9,13,18],1,1),([3,16,4,14,13,4],0,0),([3,16,4,14,13,9],0,0),([3,16,4,14,13,8],1,0),([3,16,4,14,13,8],1,1)]

theorem saved_node_62837 :
    PlainNodeCoverage [9,10,4,0,17,16] [] 0 0 0 0 2 saved_rows_62837 := by
  have hChildren : ∀ e, e∈[(3,1,0),(3,1,1)] →
      PrefixTransitionCover [10,4,0,17,16] [] 0 0
        (fun result => result∈saved_rows_62837) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62835 := saved_node_62835 child hChild
      have hLift : ((saved_rows_62835).map (prependEndpoint 3)).all
          (fun result => decide (result∈saved_rows_62837))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 3 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_62836 := saved_node_62836 child hChild
      have hLift : ((saved_rows_62836).map (prependEndpoint 3)).all
          (fun result => decide (result∈saved_rows_62837))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 3 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 9 [10,4,0,17,16] [] 0 0 0 0 2
    [(3,1,0),(3,1,1)] (fun result => result∈saved_rows_62837)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_035 hChildren result hResult

def saved_rows_62840 : List EndpointRow := [([8,1,15,4,3,9],1,0),([8,1,15,4,3,14],1,0),([8,1,15,9,3,4],1,0),([8,1,15,9,3,9],0,0),([8,1,15,9,3,9],0,1),([8,6,5,4,13,14],0,0),([8,6,5,4,13,18],1,0),([8,6,5,4,13,18],1,1)]

theorem saved_node_62840 :
    PlainNodeCoverage [9,10,4,0,17,16] [] 0 0 0 1 3 saved_rows_62840 := by
  have hChildren : ∀ e, e∈[(8,0,0),(8,0,1)] →
      PrefixTransitionCover [10,4,0,17,16] [] 0 0
        (fun result => result∈saved_rows_62840) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62838 := saved_node_62838 child hChild
      have hLift : ((saved_rows_62838).map (prependEndpoint 8)).all
          (fun result => decide (result∈saved_rows_62840))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 8 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_62839 := saved_node_62839 child hChild
      have hLift : ((saved_rows_62839).map (prependEndpoint 8)).all
          (fun result => decide (result∈saved_rows_62840))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 8 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 9 [10,4,0,17,16] [] 0 0 0 1 3
    [(8,0,0),(8,0,1)] (fun result => result∈saved_rows_62840)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_036 hChildren result hResult

def saved_rows_62844 : List EndpointRow := [([13,11,4,9,13,14],0,0),([13,11,4,9,13,18],1,0),([13,11,4,9,13,18],1,1),([13,11,4,14,13,4],0,0),([13,11,4,14,13,9],0,0),([13,11,4,14,13,8],1,0),([13,11,4,14,13,8],1,1),([13,15,14,14,3,4],1,0),([13,15,14,14,3,9],0,0),([13,15,14,14,3,9],0,1)]

theorem saved_node_62844 :
    PlainNodeCoverage [9,10,4,0,17,16] [] 0 1 1 0 1 saved_rows_62844 := by
  have hChildren : ∀ e, e∈[(13,1,0),(13,1,1)] →
      PrefixTransitionCover [10,4,0,17,16] [] 0 1
        (fun result => result∈saved_rows_62844) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62842 := saved_node_62842 child hChild
      have hLift : ((saved_rows_62842).map (prependEndpoint 13)).all
          (fun result => decide (result∈saved_rows_62844))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 13 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_62843 := saved_node_62843 child hChild
      have hLift : ((saved_rows_62843).map (prependEndpoint 13)).all
          (fun result => decide (result∈saved_rows_62844))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 13 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 9 [10,4,0,17,16] [] 0 1 1 0 1
    [(13,1,0),(13,1,1)] (fun result => result∈saved_rows_62844)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_037 hChildren result hResult

def saved_rows_62847 : List EndpointRow := [([18,1,5,4,13,14],0,0),([18,1,5,4,13,18],1,0),([18,1,5,4,13,18],1,1),([18,5,15,4,3,9],1,0),([18,5,15,4,3,14],1,0),([18,5,15,9,3,4],1,0),([18,5,15,9,3,9],0,0),([18,5,15,9,3,9],0,1)]

theorem saved_node_62847 :
    PlainNodeCoverage [9,10,4,0,17,16] [] 0 1 1 1 2 saved_rows_62847 := by
  have hChildren : ∀ e, e∈[(18,0,0),(18,0,1)] →
      PrefixTransitionCover [10,4,0,17,16] [] 0 1
        (fun result => result∈saved_rows_62847) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62845 := saved_node_62845 child hChild
      have hLift : ((saved_rows_62845).map (prependEndpoint 18)).all
          (fun result => decide (result∈saved_rows_62847))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 18 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_62846 := saved_node_62846 child hChild
      have hLift : ((saved_rows_62846).map (prependEndpoint 18)).all
          (fun result => decide (result∈saved_rows_62847))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 18 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 9 [10,4,0,17,16] [] 0 1 1 1 2
    [(18,0,0),(18,0,1)] (fun result => result∈saved_rows_62847)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_038 hChildren result hResult

def saved_rows_62851 : List EndpointRow := [([13,1,5,4,13,14],0,0),([13,1,5,4,13,18],1,0),([13,1,5,4,13,18],1,1),([13,5,15,4,3,9],1,0),([13,5,15,4,3,14],1,0),([13,5,15,9,3,4],1,0),([13,5,15,9,3,9],0,0),([13,5,15,9,3,9],0,1)]

theorem saved_node_62851 :
    PlainNodeCoverage [9,10,4,0,17,16] [] 1 0 1 0 2 saved_rows_62851 := by
  have hChildren : ∀ e, e∈[(13,0,0),(13,0,1)] →
      PrefixTransitionCover [10,4,0,17,16] [] 1 0
        (fun result => result∈saved_rows_62851) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62821 := saved_node_62821 child hChild
      have hLift : ((saved_rows_62821).map (prependEndpoint 13)).all
          (fun result => decide (result∈saved_rows_62851))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 13 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_62824 := saved_node_62824 child hChild
      have hLift : ((saved_rows_62824).map (prependEndpoint 13)).all
          (fun result => decide (result∈saved_rows_62851))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 13 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 9 [10,4,0,17,16] [] 1 0 1 0 2
    [(13,0,0),(13,0,1)] (fun result => result∈saved_rows_62851)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_040 hChildren result hResult

def saved_rows_62852 : List EndpointRow := [([17,11,4,9,13,14],0,0),([17,11,4,9,13,18],1,0),([17,11,4,9,13,18],1,1),([17,11,4,14,13,4],0,0),([17,11,4,14,13,9],0,0),([17,11,4,14,13,8],1,0),([17,11,4,14,13,8],1,1),([17,15,14,14,3,4],1,0),([17,15,14,14,3,9],0,0),([17,15,14,14,3,9],0,1)]

theorem saved_node_62852 :
    PlainNodeCoverage [9,10,4,0,17,16] [] 1 0 1 1 3 saved_rows_62852 := by
  have hChildren : ∀ e, e∈[(17,1,0),(17,1,1)] →
      PrefixTransitionCover [10,4,0,17,16] [] 1 0
        (fun result => result∈saved_rows_62852) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62828 := saved_node_62828 child hChild
      have hLift : ((saved_rows_62828).map (prependEndpoint 17)).all
          (fun result => decide (result∈saved_rows_62852))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 17 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_62831 := saved_node_62831 child hChild
      have hLift : ((saved_rows_62831).map (prependEndpoint 17)).all
          (fun result => decide (result∈saved_rows_62852))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 17 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 9 [10,4,0,17,16] [] 1 0 1 1 3
    [(17,1,0),(17,1,1)] (fun result => result∈saved_rows_62852)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_041 hChildren result hResult

def saved_rows_62854 : List EndpointRow := [([3,1,15,4,3,9],1,0),([3,1,15,4,3,14],1,0),([3,1,15,9,3,4],1,0),([3,1,15,9,3,9],0,0),([3,1,15,9,3,9],0,1),([3,6,5,4,13,14],0,0),([3,6,5,4,13,18],1,0),([3,6,5,4,13,18],1,1)]

theorem saved_node_62854 :
    PlainNodeCoverage [9,10,4,0,17,16] [] 1 1 0 0 1 saved_rows_62854 := by
  have hChildren : ∀ e, e∈[(3,0,0),(3,0,1)] →
      PrefixTransitionCover [10,4,0,17,16] [] 1 1
        (fun result => result∈saved_rows_62854) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62792 := saved_node_62792 child hChild
      have hLift : ((saved_rows_62792).map (prependEndpoint 3)).all
          (fun result => decide (result∈saved_rows_62854))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 3 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_62800 := saved_node_62800 child hChild
      have hLift : ((saved_rows_62800).map (prependEndpoint 3)).all
          (fun result => decide (result∈saved_rows_62854))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 3 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 9 [10,4,0,17,16] [] 1 1 0 0 1
    [(3,0,0),(3,0,1)] (fun result => result∈saved_rows_62854)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_042 hChildren result hResult

def saved_rows_62855 : List EndpointRow := [([7,11,14,14,3,4],1,0),([7,11,14,14,3,9],0,0),([7,11,14,14,3,9],0,1),([7,16,4,9,13,14],0,0),([7,16,4,9,13,18],1,0),([7,16,4,9,13,18],1,1),([7,16,4,14,13,4],0,0),([7,16,4,14,13,9],0,0),([7,16,4,14,13,8],1,0),([7,16,4,14,13,8],1,1)]

theorem saved_node_62855 :
    PlainNodeCoverage [9,10,4,0,17,16] [] 1 1 0 1 2 saved_rows_62855 := by
  have hChildren : ∀ e, e∈[(7,1,0),(7,1,1)] →
      PrefixTransitionCover [10,4,0,17,16] [] 1 1
        (fun result => result∈saved_rows_62855) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62808 := saved_node_62808 child hChild
      have hLift : ((saved_rows_62808).map (prependEndpoint 7)).all
          (fun result => decide (result∈saved_rows_62855))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 7 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_62816 := saved_node_62816 child hChild
      have hLift : ((saved_rows_62816).map (prependEndpoint 7)).all
          (fun result => decide (result∈saved_rows_62855))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 7 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 9 [10,4,0,17,16] [] 1 1 0 1 2
    [(7,1,0),(7,1,1)] (fun result => result∈saved_rows_62855)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_043 hChildren result hResult

def saved_rows_62858 : List EndpointRow := [([13,11,4,9,13,14],0,0),([13,11,4,9,13,18],1,0),([13,11,4,9,13,18],1,1),([13,11,4,14,13,4],0,0),([13,11,4,14,13,9],0,0),([13,11,4,14,13,8],1,0),([13,11,4,14,13,8],1,1),([13,15,14,14,3,4],1,0),([13,15,14,14,3,9],0,0),([13,15,14,14,3,9],0,1)]

theorem saved_node_62858 :
    PlainNodeCoverage [9,10,4,0,17,16] [] 0 0 1 0 2 saved_rows_62858 := by
  have hChildren : ∀ e, e∈[(13,1,0),(13,1,1)] →
      PrefixTransitionCover [10,4,0,17,16] [] 0 0
        (fun result => result∈saved_rows_62858) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62842 := saved_node_62842 child hChild
      have hLift : ((saved_rows_62842).map (prependEndpoint 13)).all
          (fun result => decide (result∈saved_rows_62858))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 13 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_62843 := saved_node_62843 child hChild
      have hLift : ((saved_rows_62843).map (prependEndpoint 13)).all
          (fun result => decide (result∈saved_rows_62858))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 13 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 9 [10,4,0,17,16] [] 0 0 1 0 2
    [(13,1,0),(13,1,1)] (fun result => result∈saved_rows_62858)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_045 hChildren result hResult

def saved_rows_62859 : List EndpointRow := [([18,1,5,4,13,14],0,0),([18,1,5,4,13,18],1,0),([18,1,5,4,13,18],1,1),([18,5,15,4,3,9],1,0),([18,5,15,4,3,14],1,0),([18,5,15,9,3,4],1,0),([18,5,15,9,3,9],0,0),([18,5,15,9,3,9],0,1)]

theorem saved_node_62859 :
    PlainNodeCoverage [9,10,4,0,17,16] [] 0 0 1 1 3 saved_rows_62859 := by
  have hChildren : ∀ e, e∈[(18,0,0),(18,0,1)] →
      PrefixTransitionCover [10,4,0,17,16] [] 0 0
        (fun result => result∈saved_rows_62859) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62845 := saved_node_62845 child hChild
      have hLift : ((saved_rows_62845).map (prependEndpoint 18)).all
          (fun result => decide (result∈saved_rows_62859))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 18 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_62846 := saved_node_62846 child hChild
      have hLift : ((saved_rows_62846).map (prependEndpoint 18)).all
          (fun result => decide (result∈saved_rows_62859))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 18 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 9 [10,4,0,17,16] [] 0 0 1 1 3
    [(18,0,0),(18,0,1)] (fun result => result∈saved_rows_62859)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_046 hChildren result hResult

def saved_rows_62861 : List EndpointRow := [([3,11,14,14,3,4],1,0),([3,11,14,14,3,9],0,0),([3,11,14,14,3,9],0,1),([3,16,4,9,13,14],0,0),([3,16,4,9,13,18],1,0),([3,16,4,9,13,18],1,1),([3,16,4,14,13,4],0,0),([3,16,4,14,13,9],0,0),([3,16,4,14,13,8],1,0),([3,16,4,14,13,8],1,1)]

theorem saved_node_62861 :
    PlainNodeCoverage [9,10,4,0,17,16] [] 0 1 0 0 1 saved_rows_62861 := by
  have hChildren : ∀ e, e∈[(3,1,0),(3,1,1)] →
      PrefixTransitionCover [10,4,0,17,16] [] 0 1
        (fun result => result∈saved_rows_62861) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62835 := saved_node_62835 child hChild
      have hLift : ((saved_rows_62835).map (prependEndpoint 3)).all
          (fun result => decide (result∈saved_rows_62861))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 3 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_62836 := saved_node_62836 child hChild
      have hLift : ((saved_rows_62836).map (prependEndpoint 3)).all
          (fun result => decide (result∈saved_rows_62861))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 3 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 9 [10,4,0,17,16] [] 0 1 0 0 1
    [(3,1,0),(3,1,1)] (fun result => result∈saved_rows_62861)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_047 hChildren result hResult

def saved_rows_62862 : List EndpointRow := [([8,1,15,4,3,9],1,0),([8,1,15,4,3,14],1,0),([8,1,15,9,3,4],1,0),([8,1,15,9,3,9],0,0),([8,1,15,9,3,9],0,1),([8,6,5,4,13,14],0,0),([8,6,5,4,13,18],1,0),([8,6,5,4,13,18],1,1)]

theorem saved_node_62862 :
    PlainNodeCoverage [9,10,4,0,17,16] [] 0 1 0 1 2 saved_rows_62862 := by
  have hChildren : ∀ e, e∈[(8,0,0),(8,0,1)] →
      PrefixTransitionCover [10,4,0,17,16] [] 0 1
        (fun result => result∈saved_rows_62862) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62838 := saved_node_62838 child hChild
      have hLift : ((saved_rows_62838).map (prependEndpoint 8)).all
          (fun result => decide (result∈saved_rows_62862))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 8 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_62839 := saved_node_62839 child hChild
      have hLift : ((saved_rows_62839).map (prependEndpoint 8)).all
          (fun result => decide (result∈saved_rows_62862))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 8 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 9 [10,4,0,17,16] [] 0 1 0 1 2
    [(8,0,0),(8,0,1)] (fun result => result∈saved_rows_62862)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_048 hChildren result hResult

def saved_rows_62818 : List EndpointRow := [([11,3,1,15,4,3,9],1,0),([11,3,1,15,4,3,14],1,0),([11,3,1,15,9,3,4],1,0),([11,3,1,15,9,3,9],0,0),([11,3,1,15,9,3,9],0,1),([11,3,6,5,4,13,14],0,0),([11,3,6,5,4,13,18],1,0),([11,3,6,5,4,13,18],1,1),([11,7,11,14,14,3,4],1,0),([11,7,11,14,14,3,9],0,0),([11,7,11,14,14,3,9],0,1),([11,7,16,4,9,13,14],0,0),([11,7,16,4,9,13,18],1,0),([11,7,16,4,9,13,18],1,1),([11,7,16,4,14,13,4],0,0),([11,7,16,4,14,13,9],0,0),([11,7,16,4,14,13,8],1,0),([11,7,16,4,14,13,8],1,1)]

theorem saved_node_62818 :
    PlainNodeCoverage [3,9,10,4,0,17,16] [] 0 0 1 0 1 saved_rows_62818 := by
  have hChildren : ∀ e, e∈[(11,0,0),(11,0,1)] →
      PrefixTransitionCover [9,10,4,0,17,16] [] 0 0
        (fun result => result∈saved_rows_62818) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62801 := saved_node_62801 child hChild
      have hLift : ((saved_rows_62801).map (prependEndpoint 11)).all
          (fun result => decide (result∈saved_rows_62818))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 11 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_62817 := saved_node_62817 child hChild
      have hLift : ((saved_rows_62817).map (prependEndpoint 11)).all
          (fun result => decide (result∈saved_rows_62818))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 11 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [9,10,4,0,17,16] [] 0 0 1 0 1
    [(11,0,0),(11,0,1)] (fun result => result∈saved_rows_62818)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0351 hChildren result hResult

def saved_rows_62833 : List EndpointRow := [([15,13,1,5,4,13,14],0,0),([15,13,1,5,4,13,18],1,0),([15,13,1,5,4,13,18],1,1),([15,13,5,15,4,3,9],1,0),([15,13,5,15,4,3,14],1,0),([15,13,5,15,9,3,4],1,0),([15,13,5,15,9,3,9],0,0),([15,13,5,15,9,3,9],0,1),([15,17,11,4,9,13,14],0,0),([15,17,11,4,9,13,18],1,0),([15,17,11,4,9,13,18],1,1),([15,17,11,4,14,13,4],0,0),([15,17,11,4,14,13,9],0,0),([15,17,11,4,14,13,8],1,0),([15,17,11,4,14,13,8],1,1),([15,17,15,14,14,3,4],1,0),([15,17,15,14,14,3,9],0,0),([15,17,15,14,14,3,9],0,1)]

theorem saved_node_62833 :
    PlainNodeCoverage [3,9,10,4,0,17,16] [] 0 0 1 1 2 saved_rows_62833 := by
  have hChildren : ∀ e, e∈[(15,1,0),(15,1,1)] →
      PrefixTransitionCover [9,10,4,0,17,16] [] 0 0
        (fun result => result∈saved_rows_62833) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62825 := saved_node_62825 child hChild
      have hLift : ((saved_rows_62825).map (prependEndpoint 15)).all
          (fun result => decide (result∈saved_rows_62833))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 15 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_62832 := saved_node_62832 child hChild
      have hLift : ((saved_rows_62832).map (prependEndpoint 15)).all
          (fun result => decide (result∈saved_rows_62833))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 15 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [9,10,4,0,17,16] [] 0 0 1 1 2
    [(15,1,0),(15,1,1)] (fun result => result∈saved_rows_62833)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0354 hChildren result hResult

def saved_rows_62841 : List EndpointRow := [([1,3,11,14,14,3,4],1,0),([1,3,11,14,14,3,9],0,0),([1,3,11,14,14,3,9],0,1),([1,3,16,4,9,13,14],0,0),([1,3,16,4,9,13,18],1,0),([1,3,16,4,9,13,18],1,1),([1,3,16,4,14,13,4],0,0),([1,3,16,4,14,13,9],0,0),([1,3,16,4,14,13,8],1,0),([1,3,16,4,14,13,8],1,1),([1,8,1,15,4,3,9],1,0),([1,8,1,15,4,3,14],1,0),([1,8,1,15,9,3,4],1,0),([1,8,1,15,9,3,9],0,0),([1,8,1,15,9,3,9],0,1),([1,8,6,5,4,13,14],0,0),([1,8,6,5,4,13,18],1,0),([1,8,6,5,4,13,18],1,1)]

theorem saved_node_62841 :
    PlainNodeCoverage [3,9,10,4,0,17,16] [] 0 1 0 0 0 saved_rows_62841 := by
  have hChildren : ∀ e, e∈[(1,0,0),(1,0,1)] →
      PrefixTransitionCover [9,10,4,0,17,16] [] 0 1
        (fun result => result∈saved_rows_62841) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62837 := saved_node_62837 child hChild
      have hLift : ((saved_rows_62837).map (prependEndpoint 1)).all
          (fun result => decide (result∈saved_rows_62841))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 1 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_62840 := saved_node_62840 child hChild
      have hLift : ((saved_rows_62840).map (prependEndpoint 1)).all
          (fun result => decide (result∈saved_rows_62841))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 1 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [9,10,4,0,17,16] [] 0 1 0 0 0
    [(1,0,0),(1,0,1)] (fun result => result∈saved_rows_62841)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0356 hChildren result hResult

def saved_rows_62848 : List EndpointRow := [([5,13,11,4,9,13,14],0,0),([5,13,11,4,9,13,18],1,0),([5,13,11,4,9,13,18],1,1),([5,13,11,4,14,13,4],0,0),([5,13,11,4,14,13,9],0,0),([5,13,11,4,14,13,8],1,0),([5,13,11,4,14,13,8],1,1),([5,13,15,14,14,3,4],1,0),([5,13,15,14,14,3,9],0,0),([5,13,15,14,14,3,9],0,1),([5,18,1,5,4,13,14],0,0),([5,18,1,5,4,13,18],1,0),([5,18,1,5,4,13,18],1,1),([5,18,5,15,4,3,9],1,0),([5,18,5,15,4,3,14],1,0),([5,18,5,15,9,3,4],1,0),([5,18,5,15,9,3,9],0,0),([5,18,5,15,9,3,9],0,1)]

theorem saved_node_62848 :
    PlainNodeCoverage [3,9,10,4,0,17,16] [] 0 1 0 1 1 saved_rows_62848 := by
  have hChildren : ∀ e, e∈[(5,1,0),(5,1,1)] →
      PrefixTransitionCover [9,10,4,0,17,16] [] 0 1
        (fun result => result∈saved_rows_62848) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62844 := saved_node_62844 child hChild
      have hLift : ((saved_rows_62844).map (prependEndpoint 5)).all
          (fun result => decide (result∈saved_rows_62848))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 5 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_62847 := saved_node_62847 child hChild
      have hLift : ((saved_rows_62847).map (prependEndpoint 5)).all
          (fun result => decide (result∈saved_rows_62848))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 5 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [9,10,4,0,17,16] [] 0 1 0 1 1
    [(5,1,0),(5,1,1)] (fun result => result∈saved_rows_62848)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0359 hChildren result hResult

def saved_rows_62853 : List EndpointRow := [([10,13,1,5,4,13,14],0,0),([10,13,1,5,4,13,18],1,0),([10,13,1,5,4,13,18],1,1),([10,13,5,15,4,3,9],1,0),([10,13,5,15,4,3,14],1,0),([10,13,5,15,9,3,4],1,0),([10,13,5,15,9,3,9],0,0),([10,13,5,15,9,3,9],0,1),([10,17,11,4,9,13,14],0,0),([10,17,11,4,9,13,18],1,0),([10,17,11,4,9,13,18],1,1),([10,17,11,4,14,13,4],0,0),([10,17,11,4,14,13,9],0,0),([10,17,11,4,14,13,8],1,0),([10,17,11,4,14,13,8],1,1),([10,17,15,14,14,3,4],1,0),([10,17,15,14,14,3,9],0,0),([10,17,15,14,14,3,9],0,1)]

theorem saved_node_62853 :
    PlainNodeCoverage [3,9,10,4,0,17,16] [] 1 0 1 0 1 saved_rows_62853 := by
  have hChildren : ∀ e, e∈[(10,1,0),(10,1,1)] →
      PrefixTransitionCover [9,10,4,0,17,16] [] 1 0
        (fun result => result∈saved_rows_62853) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62851 := saved_node_62851 child hChild
      have hLift : ((saved_rows_62851).map (prependEndpoint 10)).all
          (fun result => decide (result∈saved_rows_62853))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 10 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_62852 := saved_node_62852 child hChild
      have hLift : ((saved_rows_62852).map (prependEndpoint 10)).all
          (fun result => decide (result∈saved_rows_62853))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 10 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [9,10,4,0,17,16] [] 1 0 1 0 1
    [(10,1,0),(10,1,1)] (fun result => result∈saved_rows_62853)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0374 hChildren result hResult

def saved_rows_62856 : List EndpointRow := [([15,3,1,15,4,3,9],1,0),([15,3,1,15,4,3,14],1,0),([15,3,1,15,9,3,4],1,0),([15,3,1,15,9,3,9],0,0),([15,3,1,15,9,3,9],0,1),([15,3,6,5,4,13,14],0,0),([15,3,6,5,4,13,18],1,0),([15,3,6,5,4,13,18],1,1),([15,7,11,14,14,3,4],1,0),([15,7,11,14,14,3,9],0,0),([15,7,11,14,14,3,9],0,1),([15,7,16,4,9,13,14],0,0),([15,7,16,4,9,13,18],1,0),([15,7,16,4,9,13,18],1,1),([15,7,16,4,14,13,4],0,0),([15,7,16,4,14,13,9],0,0),([15,7,16,4,14,13,8],1,0),([15,7,16,4,14,13,8],1,1)]

theorem saved_node_62856 :
    PlainNodeCoverage [3,9,10,4,0,17,16] [] 1 0 1 1 2 saved_rows_62856 := by
  have hChildren : ∀ e, e∈[(15,0,0),(15,0,1)] →
      PrefixTransitionCover [9,10,4,0,17,16] [] 1 0
        (fun result => result∈saved_rows_62856) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62854 := saved_node_62854 child hChild
      have hLift : ((saved_rows_62854).map (prependEndpoint 15)).all
          (fun result => decide (result∈saved_rows_62856))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 15 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_62855 := saved_node_62855 child hChild
      have hLift : ((saved_rows_62855).map (prependEndpoint 15)).all
          (fun result => decide (result∈saved_rows_62856))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 15 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [9,10,4,0,17,16] [] 1 0 1 1 2
    [(15,0,0),(15,0,1)] (fun result => result∈saved_rows_62856)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0378 hChildren result hResult

def saved_rows_62860 : List EndpointRow := [([0,13,11,4,9,13,14],0,0),([0,13,11,4,9,13,18],1,0),([0,13,11,4,9,13,18],1,1),([0,13,11,4,14,13,4],0,0),([0,13,11,4,14,13,9],0,0),([0,13,11,4,14,13,8],1,0),([0,13,11,4,14,13,8],1,1),([0,13,15,14,14,3,4],1,0),([0,13,15,14,14,3,9],0,0),([0,13,15,14,14,3,9],0,1),([0,18,1,5,4,13,14],0,0),([0,18,1,5,4,13,18],1,0),([0,18,1,5,4,13,18],1,1),([0,18,5,15,4,3,9],1,0),([0,18,5,15,4,3,14],1,0),([0,18,5,15,9,3,4],1,0),([0,18,5,15,9,3,9],0,0),([0,18,5,15,9,3,9],0,1)]

theorem saved_node_62860 :
    PlainNodeCoverage [3,9,10,4,0,17,16] [] 1 1 0 0 0 saved_rows_62860 := by
  have hChildren : ∀ e, e∈[(0,1,0),(0,1,1)] →
      PrefixTransitionCover [9,10,4,0,17,16] [] 1 1
        (fun result => result∈saved_rows_62860) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62858 := saved_node_62858 child hChild
      have hLift : ((saved_rows_62858).map (prependEndpoint 0)).all
          (fun result => decide (result∈saved_rows_62860))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 0 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_62859 := saved_node_62859 child hChild
      have hLift : ((saved_rows_62859).map (prependEndpoint 0)).all
          (fun result => decide (result∈saved_rows_62860))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 0 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [9,10,4,0,17,16] [] 1 1 0 0 0
    [(0,1,0),(0,1,1)] (fun result => result∈saved_rows_62860)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0380 hChildren result hResult

def saved_rows_62863 : List EndpointRow := [([5,3,11,14,14,3,4],1,0),([5,3,11,14,14,3,9],0,0),([5,3,11,14,14,3,9],0,1),([5,3,16,4,9,13,14],0,0),([5,3,16,4,9,13,18],1,0),([5,3,16,4,9,13,18],1,1),([5,3,16,4,14,13,4],0,0),([5,3,16,4,14,13,9],0,0),([5,3,16,4,14,13,8],1,0),([5,3,16,4,14,13,8],1,1),([5,8,1,15,4,3,9],1,0),([5,8,1,15,4,3,14],1,0),([5,8,1,15,9,3,4],1,0),([5,8,1,15,9,3,9],0,0),([5,8,1,15,9,3,9],0,1),([5,8,6,5,4,13,14],0,0),([5,8,6,5,4,13,18],1,0),([5,8,6,5,4,13,18],1,1)]

theorem saved_node_62863 :
    PlainNodeCoverage [3,9,10,4,0,17,16] [] 1 1 0 1 1 saved_rows_62863 := by
  have hChildren : ∀ e, e∈[(5,0,0),(5,0,1)] →
      PrefixTransitionCover [9,10,4,0,17,16] [] 1 1
        (fun result => result∈saved_rows_62863) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62861 := saved_node_62861 child hChild
      have hLift : ((saved_rows_62861).map (prependEndpoint 5)).all
          (fun result => decide (result∈saved_rows_62863))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 5 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_62862 := saved_node_62862 child hChild
      have hLift : ((saved_rows_62862).map (prependEndpoint 5)).all
          (fun result => decide (result∈saved_rows_62863))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 5 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [9,10,4,0,17,16] [] 1 1 0 1 1
    [(5,0,0),(5,0,1)] (fun result => result∈saved_rows_62863)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0383 hChildren result hResult

def saved_rows_62869 : List EndpointRow := [([1,3,11,14,14,3,4],1,0),([1,3,11,14,14,3,9],0,0),([1,3,11,14,14,3,9],0,1),([1,3,16,4,9,13,14],0,0),([1,3,16,4,9,13,18],1,0),([1,3,16,4,9,13,18],1,1),([1,3,16,4,14,13,4],0,0),([1,3,16,4,14,13,9],0,0),([1,3,16,4,14,13,8],1,0),([1,3,16,4,14,13,8],1,1),([1,8,1,15,4,3,9],1,0),([1,8,1,15,4,3,14],1,0),([1,8,1,15,9,3,4],1,0),([1,8,1,15,9,3,9],0,0),([1,8,1,15,9,3,9],0,1),([1,8,6,5,4,13,14],0,0),([1,8,6,5,4,13,18],1,0),([1,8,6,5,4,13,18],1,1)]

theorem saved_node_62869 :
    PlainNodeCoverage [3,9,10,4,0,17,16] [] 0 0 0 0 1 saved_rows_62869 := by
  have hChildren : ∀ e, e∈[(1,0,0),(1,0,1)] →
      PrefixTransitionCover [9,10,4,0,17,16] [] 0 0
        (fun result => result∈saved_rows_62869) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62837 := saved_node_62837 child hChild
      have hLift : ((saved_rows_62837).map (prependEndpoint 1)).all
          (fun result => decide (result∈saved_rows_62869))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 1 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_62840 := saved_node_62840 child hChild
      have hLift : ((saved_rows_62840).map (prependEndpoint 1)).all
          (fun result => decide (result∈saved_rows_62869))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 1 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [9,10,4,0,17,16] [] 0 0 0 0 1
    [(1,0,0),(1,0,1)] (fun result => result∈saved_rows_62869)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0345 hChildren result hResult

def saved_rows_62870 : List EndpointRow := [([5,13,11,4,9,13,14],0,0),([5,13,11,4,9,13,18],1,0),([5,13,11,4,9,13,18],1,1),([5,13,11,4,14,13,4],0,0),([5,13,11,4,14,13,9],0,0),([5,13,11,4,14,13,8],1,0),([5,13,11,4,14,13,8],1,1),([5,13,15,14,14,3,4],1,0),([5,13,15,14,14,3,9],0,0),([5,13,15,14,14,3,9],0,1),([5,18,1,5,4,13,14],0,0),([5,18,1,5,4,13,18],1,0),([5,18,1,5,4,13,18],1,1),([5,18,5,15,4,3,9],1,0),([5,18,5,15,4,3,14],1,0),([5,18,5,15,9,3,4],1,0),([5,18,5,15,9,3,9],0,0),([5,18,5,15,9,3,9],0,1)]

theorem saved_node_62870 :
    PlainNodeCoverage [3,9,10,4,0,17,16] [] 0 0 0 1 2 saved_rows_62870 := by
  have hChildren : ∀ e, e∈[(5,1,0),(5,1,1)] →
      PrefixTransitionCover [9,10,4,0,17,16] [] 0 0
        (fun result => result∈saved_rows_62870) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62844 := saved_node_62844 child hChild
      have hLift : ((saved_rows_62844).map (prependEndpoint 5)).all
          (fun result => decide (result∈saved_rows_62870))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 5 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_62847 := saved_node_62847 child hChild
      have hLift : ((saved_rows_62847).map (prependEndpoint 5)).all
          (fun result => decide (result∈saved_rows_62870))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 5 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [9,10,4,0,17,16] [] 0 0 0 1 2
    [(5,1,0),(5,1,1)] (fun result => result∈saved_rows_62870)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0349 hChildren result hResult

def saved_rows_62872 : List EndpointRow := [([11,3,1,15,4,3,9],1,0),([11,3,1,15,4,3,14],1,0),([11,3,1,15,9,3,4],1,0),([11,3,1,15,9,3,9],0,0),([11,3,1,15,9,3,9],0,1),([11,3,6,5,4,13,14],0,0),([11,3,6,5,4,13,18],1,0),([11,3,6,5,4,13,18],1,1),([11,7,11,14,14,3,4],1,0),([11,7,11,14,14,3,9],0,0),([11,7,11,14,14,3,9],0,1),([11,7,16,4,9,13,14],0,0),([11,7,16,4,9,13,18],1,0),([11,7,16,4,9,13,18],1,1),([11,7,16,4,14,13,4],0,0),([11,7,16,4,14,13,9],0,0),([11,7,16,4,14,13,8],1,0),([11,7,16,4,14,13,8],1,1)]

theorem saved_node_62872 :
    PlainNodeCoverage [3,9,10,4,0,17,16] [] 0 1 1 0 0 saved_rows_62872 := by
  have hChildren : ∀ e, e∈[(11,0,0),(11,0,1)] →
      PrefixTransitionCover [9,10,4,0,17,16] [] 0 1
        (fun result => result∈saved_rows_62872) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62801 := saved_node_62801 child hChild
      have hLift : ((saved_rows_62801).map (prependEndpoint 11)).all
          (fun result => decide (result∈saved_rows_62872))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 11 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_62817 := saved_node_62817 child hChild
      have hLift : ((saved_rows_62817).map (prependEndpoint 11)).all
          (fun result => decide (result∈saved_rows_62872))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 11 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [9,10,4,0,17,16] [] 0 1 1 0 0
    [(11,0,0),(11,0,1)] (fun result => result∈saved_rows_62872)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0361 hChildren result hResult

def saved_rows_62873 : List EndpointRow := [([15,13,1,5,4,13,14],0,0),([15,13,1,5,4,13,18],1,0),([15,13,1,5,4,13,18],1,1),([15,13,5,15,4,3,9],1,0),([15,13,5,15,4,3,14],1,0),([15,13,5,15,9,3,4],1,0),([15,13,5,15,9,3,9],0,0),([15,13,5,15,9,3,9],0,1),([15,17,11,4,9,13,14],0,0),([15,17,11,4,9,13,18],1,0),([15,17,11,4,9,13,18],1,1),([15,17,11,4,14,13,4],0,0),([15,17,11,4,14,13,9],0,0),([15,17,11,4,14,13,8],1,0),([15,17,11,4,14,13,8],1,1),([15,17,15,14,14,3,4],1,0),([15,17,15,14,14,3,9],0,0),([15,17,15,14,14,3,9],0,1)]

theorem saved_node_62873 :
    PlainNodeCoverage [3,9,10,4,0,17,16] [] 0 1 1 1 1 saved_rows_62873 := by
  have hChildren : ∀ e, e∈[(15,1,0),(15,1,1)] →
      PrefixTransitionCover [9,10,4,0,17,16] [] 0 1
        (fun result => result∈saved_rows_62873) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62825 := saved_node_62825 child hChild
      have hLift : ((saved_rows_62825).map (prependEndpoint 15)).all
          (fun result => decide (result∈saved_rows_62873))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 15 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_62832 := saved_node_62832 child hChild
      have hLift : ((saved_rows_62832).map (prependEndpoint 15)).all
          (fun result => decide (result∈saved_rows_62873))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 15 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [9,10,4,0,17,16] [] 0 1 1 1 1
    [(15,1,0),(15,1,1)] (fun result => result∈saved_rows_62873)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0364 hChildren result hResult

def saved_rows_62876 : List EndpointRow := [([0,13,11,4,9,13,14],0,0),([0,13,11,4,9,13,18],1,0),([0,13,11,4,9,13,18],1,1),([0,13,11,4,14,13,4],0,0),([0,13,11,4,14,13,9],0,0),([0,13,11,4,14,13,8],1,0),([0,13,11,4,14,13,8],1,1),([0,13,15,14,14,3,4],1,0),([0,13,15,14,14,3,9],0,0),([0,13,15,14,14,3,9],0,1),([0,18,1,5,4,13,14],0,0),([0,18,1,5,4,13,18],1,0),([0,18,1,5,4,13,18],1,1),([0,18,5,15,4,3,9],1,0),([0,18,5,15,4,3,14],1,0),([0,18,5,15,9,3,4],1,0),([0,18,5,15,9,3,9],0,0),([0,18,5,15,9,3,9],0,1)]

theorem saved_node_62876 :
    PlainNodeCoverage [3,9,10,4,0,17,16] [] 1 0 0 0 1 saved_rows_62876 := by
  have hChildren : ∀ e, e∈[(0,1,0),(0,1,1)] →
      PrefixTransitionCover [9,10,4,0,17,16] [] 1 0
        (fun result => result∈saved_rows_62876) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62858 := saved_node_62858 child hChild
      have hLift : ((saved_rows_62858).map (prependEndpoint 0)).all
          (fun result => decide (result∈saved_rows_62876))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 0 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_62859 := saved_node_62859 child hChild
      have hLift : ((saved_rows_62859).map (prependEndpoint 0)).all
          (fun result => decide (result∈saved_rows_62876))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 0 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [9,10,4,0,17,16] [] 1 0 0 0 1
    [(0,1,0),(0,1,1)] (fun result => result∈saved_rows_62876)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0367 hChildren result hResult

def saved_rows_62877 : List EndpointRow := [([5,3,11,14,14,3,4],1,0),([5,3,11,14,14,3,9],0,0),([5,3,11,14,14,3,9],0,1),([5,3,16,4,9,13,14],0,0),([5,3,16,4,9,13,18],1,0),([5,3,16,4,9,13,18],1,1),([5,3,16,4,14,13,4],0,0),([5,3,16,4,14,13,9],0,0),([5,3,16,4,14,13,8],1,0),([5,3,16,4,14,13,8],1,1),([5,8,1,15,4,3,9],1,0),([5,8,1,15,4,3,14],1,0),([5,8,1,15,9,3,4],1,0),([5,8,1,15,9,3,9],0,0),([5,8,1,15,9,3,9],0,1),([5,8,6,5,4,13,14],0,0),([5,8,6,5,4,13,18],1,0),([5,8,6,5,4,13,18],1,1)]

theorem saved_node_62877 :
    PlainNodeCoverage [3,9,10,4,0,17,16] [] 1 0 0 1 2 saved_rows_62877 := by
  have hChildren : ∀ e, e∈[(5,0,0),(5,0,1)] →
      PrefixTransitionCover [9,10,4,0,17,16] [] 1 0
        (fun result => result∈saved_rows_62877) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62861 := saved_node_62861 child hChild
      have hLift : ((saved_rows_62861).map (prependEndpoint 5)).all
          (fun result => decide (result∈saved_rows_62877))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 5 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_62862 := saved_node_62862 child hChild
      have hLift : ((saved_rows_62862).map (prependEndpoint 5)).all
          (fun result => decide (result∈saved_rows_62877))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 5 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [9,10,4,0,17,16] [] 1 0 0 1 2
    [(5,0,0),(5,0,1)] (fun result => result∈saved_rows_62877)
    UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionLocal03.localEdges_0371 hChildren result hResult

def saved_rows_62879 : List EndpointRow := [([10,13,1,5,4,13,14],0,0),([10,13,1,5,4,13,18],1,0),([10,13,1,5,4,13,18],1,1),([10,13,5,15,4,3,9],1,0),([10,13,5,15,4,3,14],1,0),([10,13,5,15,9,3,4],1,0),([10,13,5,15,9,3,9],0,0),([10,13,5,15,9,3,9],0,1),([10,17,11,4,9,13,14],0,0),([10,17,11,4,9,13,18],1,0),([10,17,11,4,9,13,18],1,1),([10,17,11,4,14,13,4],0,0),([10,17,11,4,14,13,9],0,0),([10,17,11,4,14,13,8],1,0),([10,17,11,4,14,13,8],1,1),([10,17,15,14,14,3,4],1,0),([10,17,15,14,14,3,9],0,0),([10,17,15,14,14,3,9],0,1)]

theorem saved_node_62879 :
    PlainNodeCoverage [3,9,10,4,0,17,16] [] 1 1 1 0 0 saved_rows_62879 := by
  have hChildren : ∀ e, e∈[(10,1,0),(10,1,1)] →
      PrefixTransitionCover [9,10,4,0,17,16] [] 1 1
        (fun result => result∈saved_rows_62879) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62851 := saved_node_62851 child hChild
      have hLift : ((saved_rows_62851).map (prependEndpoint 10)).all
          (fun result => decide (result∈saved_rows_62879))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 10 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_62852 := saved_node_62852 child hChild
      have hLift : ((saved_rows_62852).map (prependEndpoint 10)).all
          (fun result => decide (result∈saved_rows_62879))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 10 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [9,10,4,0,17,16] [] 1 1 1 0 0
    [(10,1,0),(10,1,1)] (fun result => result∈saved_rows_62879)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_056 hChildren result hResult

def saved_rows_62880 : List EndpointRow := [([15,3,1,15,4,3,9],1,0),([15,3,1,15,4,3,14],1,0),([15,3,1,15,9,3,4],1,0),([15,3,1,15,9,3,9],0,0),([15,3,1,15,9,3,9],0,1),([15,3,6,5,4,13,14],0,0),([15,3,6,5,4,13,18],1,0),([15,3,6,5,4,13,18],1,1),([15,7,11,14,14,3,4],1,0),([15,7,11,14,14,3,9],0,0),([15,7,11,14,14,3,9],0,1),([15,7,16,4,9,13,14],0,0),([15,7,16,4,9,13,18],1,0),([15,7,16,4,9,13,18],1,1),([15,7,16,4,14,13,4],0,0),([15,7,16,4,14,13,9],0,0),([15,7,16,4,14,13,8],1,0),([15,7,16,4,14,13,8],1,1)]

theorem saved_node_62880 :
    PlainNodeCoverage [3,9,10,4,0,17,16] [] 1 1 1 1 1 saved_rows_62880 := by
  have hChildren : ∀ e, e∈[(15,0,0),(15,0,1)] →
      PrefixTransitionCover [9,10,4,0,17,16] [] 1 1
        (fun result => result∈saved_rows_62880) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62854 := saved_node_62854 child hChild
      have hLift : ((saved_rows_62854).map (prependEndpoint 15)).all
          (fun result => decide (result∈saved_rows_62880))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 15 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_62855 := saved_node_62855 child hChild
      have hLift : ((saved_rows_62855).map (prependEndpoint 15)).all
          (fun result => decide (result∈saved_rows_62880))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 15 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 3 [9,10,4,0,17,16] [] 1 1 1 1 1
    [(15,0,0),(15,0,1)] (fun result => result∈saved_rows_62880)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_057 hChildren result hResult

def saved_rows_62834 : List EndpointRow := [([0,11,3,1,15,4,3,9],1,0),([0,11,3,1,15,4,3,14],1,0),([0,11,3,1,15,9,3,4],1,0),([0,11,3,1,15,9,3,9],0,0),([0,11,3,1,15,9,3,9],0,1),([0,11,3,6,5,4,13,14],0,0),([0,11,3,6,5,4,13,18],1,0),([0,11,3,6,5,4,13,18],1,1),([0,11,7,11,14,14,3,4],1,0),([0,11,7,11,14,14,3,9],0,0),([0,11,7,11,14,14,3,9],0,1),([0,11,7,16,4,9,13,14],0,0),([0,11,7,16,4,9,13,18],1,0),([0,11,7,16,4,9,13,18],1,1),([0,11,7,16,4,14,13,4],0,0),([0,11,7,16,4,14,13,9],0,0),([0,11,7,16,4,14,13,8],1,0),([0,11,7,16,4,14,13,8],1,1),([0,15,13,1,5,4,13,14],0,0),([0,15,13,1,5,4,13,18],1,0),([0,15,13,1,5,4,13,18],1,1),([0,15,13,5,15,4,3,9],1,0),([0,15,13,5,15,4,3,14],1,0),([0,15,13,5,15,9,3,4],1,0),([0,15,13,5,15,9,3,9],0,0),([0,15,13,5,15,9,3,9],0,1),([0,15,17,11,4,9,13,14],0,0),([0,15,17,11,4,9,13,18],1,0),([0,15,17,11,4,9,13,18],1,1),([0,15,17,11,4,14,13,4],0,0),([0,15,17,11,4,14,13,9],0,0),([0,15,17,11,4,14,13,8],1,0),([0,15,17,11,4,14,13,8],1,1),([0,15,17,15,14,14,3,4],1,0),([0,15,17,15,14,14,3,9],0,0),([0,15,17,15,14,14,3,9],0,1)]

theorem saved_node_62834 :
    PlainNodeCoverage [7,3,9,10,4,0,17,16] [] 0 0 0 0 6 saved_rows_62834 := by
  have hChildren : ∀ e, e∈[(0,1,0),(0,1,1)] →
      PrefixTransitionCover [3,9,10,4,0,17,16] [] 0 0
        (fun result => result∈saved_rows_62834) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62818 := saved_node_62818 child hChild
      have hLift : ((saved_rows_62818).map (prependEndpoint 0)).all
          (fun result => decide (result∈saved_rows_62834))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 0 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_62833 := saved_node_62833 child hChild
      have hLift : ((saved_rows_62833).map (prependEndpoint 0)).all
          (fun result => decide (result∈saved_rows_62834))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 0 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 7 [3,9,10,4,0,17,16] [] 0 0 0 0 6
    [(0,1,0),(0,1,1)] (fun result => result∈saved_rows_62834)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_034 hChildren result hResult

def saved_rows_62849 : List EndpointRow := [([5,1,3,11,14,14,3,4],1,0),([5,1,3,11,14,14,3,9],0,0),([5,1,3,11,14,14,3,9],0,1),([5,1,3,16,4,9,13,14],0,0),([5,1,3,16,4,9,13,18],1,0),([5,1,3,16,4,9,13,18],1,1),([5,1,3,16,4,14,13,4],0,0),([5,1,3,16,4,14,13,9],0,0),([5,1,3,16,4,14,13,8],1,0),([5,1,3,16,4,14,13,8],1,1),([5,1,8,1,15,4,3,9],1,0),([5,1,8,1,15,4,3,14],1,0),([5,1,8,1,15,9,3,4],1,0),([5,1,8,1,15,9,3,9],0,0),([5,1,8,1,15,9,3,9],0,1),([5,1,8,6,5,4,13,14],0,0),([5,1,8,6,5,4,13,18],1,0),([5,1,8,6,5,4,13,18],1,1),([5,5,13,11,4,9,13,14],0,0),([5,5,13,11,4,9,13,18],1,0),([5,5,13,11,4,9,13,18],1,1),([5,5,13,11,4,14,13,4],0,0),([5,5,13,11,4,14,13,9],0,0),([5,5,13,11,4,14,13,8],1,0),([5,5,13,11,4,14,13,8],1,1),([5,5,13,15,14,14,3,4],1,0),([5,5,13,15,14,14,3,9],0,0),([5,5,13,15,14,14,3,9],0,1),([5,5,18,1,5,4,13,14],0,0),([5,5,18,1,5,4,13,18],1,0),([5,5,18,1,5,4,13,18],1,1),([5,5,18,5,15,4,3,9],1,0),([5,5,18,5,15,4,3,14],1,0),([5,5,18,5,15,9,3,4],1,0),([5,5,18,5,15,9,3,9],0,0),([5,5,18,5,15,9,3,9],0,1)]

theorem saved_node_62849 :
    PlainNodeCoverage [7,3,9,10,4,0,17,16] [] 0 0 0 1 7 saved_rows_62849 := by
  have hChildren : ∀ e, e∈[(5,0,0),(5,0,1)] →
      PrefixTransitionCover [3,9,10,4,0,17,16] [] 0 0
        (fun result => result∈saved_rows_62849) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62841 := saved_node_62841 child hChild
      have hLift : ((saved_rows_62841).map (prependEndpoint 5)).all
          (fun result => decide (result∈saved_rows_62849))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 5 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_62848 := saved_node_62848 child hChild
      have hLift : ((saved_rows_62848).map (prependEndpoint 5)).all
          (fun result => decide (result∈saved_rows_62849))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 5 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 7 [3,9,10,4,0,17,16] [] 0 0 0 1 7
    [(5,0,0),(5,0,1)] (fun result => result∈saved_rows_62849)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_039 hChildren result hResult

def saved_rows_62857 : List EndpointRow := [([10,10,13,1,5,4,13,14],0,0),([10,10,13,1,5,4,13,18],1,0),([10,10,13,1,5,4,13,18],1,1),([10,10,13,5,15,4,3,9],1,0),([10,10,13,5,15,4,3,14],1,0),([10,10,13,5,15,9,3,4],1,0),([10,10,13,5,15,9,3,9],0,0),([10,10,13,5,15,9,3,9],0,1),([10,10,17,11,4,9,13,14],0,0),([10,10,17,11,4,9,13,18],1,0),([10,10,17,11,4,9,13,18],1,1),([10,10,17,11,4,14,13,4],0,0),([10,10,17,11,4,14,13,9],0,0),([10,10,17,11,4,14,13,8],1,0),([10,10,17,11,4,14,13,8],1,1),([10,10,17,15,14,14,3,4],1,0),([10,10,17,15,14,14,3,9],0,0),([10,10,17,15,14,14,3,9],0,1),([10,15,3,1,15,4,3,9],1,0),([10,15,3,1,15,4,3,14],1,0),([10,15,3,1,15,9,3,4],1,0),([10,15,3,1,15,9,3,9],0,0),([10,15,3,1,15,9,3,9],0,1),([10,15,3,6,5,4,13,14],0,0),([10,15,3,6,5,4,13,18],1,0),([10,15,3,6,5,4,13,18],1,1),([10,15,7,11,14,14,3,4],1,0),([10,15,7,11,14,14,3,9],0,0),([10,15,7,11,14,14,3,9],0,1),([10,15,7,16,4,9,13,14],0,0),([10,15,7,16,4,9,13,18],1,0),([10,15,7,16,4,9,13,18],1,1),([10,15,7,16,4,14,13,4],0,0),([10,15,7,16,4,14,13,9],0,0),([10,15,7,16,4,14,13,8],1,0),([10,15,7,16,4,14,13,8],1,1)]

theorem saved_node_62857 :
    PlainNodeCoverage [7,3,9,10,4,0,17,16] [] 0 1 1 0 5 saved_rows_62857 := by
  have hChildren : ∀ e, e∈[(10,1,0),(10,1,1)] →
      PrefixTransitionCover [3,9,10,4,0,17,16] [] 0 1
        (fun result => result∈saved_rows_62857) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62853 := saved_node_62853 child hChild
      have hLift : ((saved_rows_62853).map (prependEndpoint 10)).all
          (fun result => decide (result∈saved_rows_62857))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 10 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_62856 := saved_node_62856 child hChild
      have hLift : ((saved_rows_62856).map (prependEndpoint 10)).all
          (fun result => decide (result∈saved_rows_62857))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 10 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 7 [3,9,10,4,0,17,16] [] 0 1 1 0 5
    [(10,1,0),(10,1,1)] (fun result => result∈saved_rows_62857)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_044 hChildren result hResult

def saved_rows_62864 : List EndpointRow := [([15,0,13,11,4,9,13,14],0,0),([15,0,13,11,4,9,13,18],1,0),([15,0,13,11,4,9,13,18],1,1),([15,0,13,11,4,14,13,4],0,0),([15,0,13,11,4,14,13,9],0,0),([15,0,13,11,4,14,13,8],1,0),([15,0,13,11,4,14,13,8],1,1),([15,0,13,15,14,14,3,4],1,0),([15,0,13,15,14,14,3,9],0,0),([15,0,13,15,14,14,3,9],0,1),([15,0,18,1,5,4,13,14],0,0),([15,0,18,1,5,4,13,18],1,0),([15,0,18,1,5,4,13,18],1,1),([15,0,18,5,15,4,3,9],1,0),([15,0,18,5,15,4,3,14],1,0),([15,0,18,5,15,9,3,4],1,0),([15,0,18,5,15,9,3,9],0,0),([15,0,18,5,15,9,3,9],0,1),([15,5,3,11,14,14,3,4],1,0),([15,5,3,11,14,14,3,9],0,0),([15,5,3,11,14,14,3,9],0,1),([15,5,3,16,4,9,13,14],0,0),([15,5,3,16,4,9,13,18],1,0),([15,5,3,16,4,9,13,18],1,1),([15,5,3,16,4,14,13,4],0,0),([15,5,3,16,4,14,13,9],0,0),([15,5,3,16,4,14,13,8],1,0),([15,5,3,16,4,14,13,8],1,1),([15,5,8,1,15,4,3,9],1,0),([15,5,8,1,15,4,3,14],1,0),([15,5,8,1,15,9,3,4],1,0),([15,5,8,1,15,9,3,9],0,0),([15,5,8,1,15,9,3,9],0,1),([15,5,8,6,5,4,13,14],0,0),([15,5,8,6,5,4,13,18],1,0),([15,5,8,6,5,4,13,18],1,1)]

theorem saved_node_62864 :
    PlainNodeCoverage [7,3,9,10,4,0,17,16] [] 0 1 1 1 6 saved_rows_62864 := by
  have hChildren : ∀ e, e∈[(15,0,0),(15,0,1)] →
      PrefixTransitionCover [3,9,10,4,0,17,16] [] 0 1
        (fun result => result∈saved_rows_62864) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62860 := saved_node_62860 child hChild
      have hLift : ((saved_rows_62860).map (prependEndpoint 15)).all
          (fun result => decide (result∈saved_rows_62864))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 15 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_62863 := saved_node_62863 child hChild
      have hLift : ((saved_rows_62863).map (prependEndpoint 15)).all
          (fun result => decide (result∈saved_rows_62864))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 15 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 7 [3,9,10,4,0,17,16] [] 0 1 1 1 6
    [(15,0,0),(15,0,1)] (fun result => result∈saved_rows_62864)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_049 hChildren result hResult

def saved_rows_62871 : List EndpointRow := [([0,1,3,11,14,14,3,4],1,0),([0,1,3,11,14,14,3,9],0,0),([0,1,3,11,14,14,3,9],0,1),([0,1,3,16,4,9,13,14],0,0),([0,1,3,16,4,9,13,18],1,0),([0,1,3,16,4,9,13,18],1,1),([0,1,3,16,4,14,13,4],0,0),([0,1,3,16,4,14,13,9],0,0),([0,1,3,16,4,14,13,8],1,0),([0,1,3,16,4,14,13,8],1,1),([0,1,8,1,15,4,3,9],1,0),([0,1,8,1,15,4,3,14],1,0),([0,1,8,1,15,9,3,4],1,0),([0,1,8,1,15,9,3,9],0,0),([0,1,8,1,15,9,3,9],0,1),([0,1,8,6,5,4,13,14],0,0),([0,1,8,6,5,4,13,18],1,0),([0,1,8,6,5,4,13,18],1,1),([0,5,13,11,4,9,13,14],0,0),([0,5,13,11,4,9,13,18],1,0),([0,5,13,11,4,9,13,18],1,1),([0,5,13,11,4,14,13,4],0,0),([0,5,13,11,4,14,13,9],0,0),([0,5,13,11,4,14,13,8],1,0),([0,5,13,11,4,14,13,8],1,1),([0,5,13,15,14,14,3,4],1,0),([0,5,13,15,14,14,3,9],0,0),([0,5,13,15,14,14,3,9],0,1),([0,5,18,1,5,4,13,14],0,0),([0,5,18,1,5,4,13,18],1,0),([0,5,18,1,5,4,13,18],1,1),([0,5,18,5,15,4,3,9],1,0),([0,5,18,5,15,4,3,14],1,0),([0,5,18,5,15,9,3,4],1,0),([0,5,18,5,15,9,3,9],0,0),([0,5,18,5,15,9,3,9],0,1)]

theorem saved_node_62871 :
    PlainNodeCoverage [7,3,9,10,4,0,17,16] [] 1 0 0 0 6 saved_rows_62871 := by
  have hChildren : ∀ e, e∈[(0,0,0),(0,0,1)] →
      PrefixTransitionCover [3,9,10,4,0,17,16] [] 1 0
        (fun result => result∈saved_rows_62871) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62869 := saved_node_62869 child hChild
      have hLift : ((saved_rows_62869).map (prependEndpoint 0)).all
          (fun result => decide (result∈saved_rows_62871))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 0 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_62870 := saved_node_62870 child hChild
      have hLift : ((saved_rows_62870).map (prependEndpoint 0)).all
          (fun result => decide (result∈saved_rows_62871))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 0 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 7 [3,9,10,4,0,17,16] [] 1 0 0 0 6
    [(0,0,0),(0,0,1)] (fun result => result∈saved_rows_62871)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_053 hChildren result hResult

def saved_rows_62874 : List EndpointRow := [([4,11,3,1,15,4,3,9],1,0),([4,11,3,1,15,4,3,14],1,0),([4,11,3,1,15,9,3,4],1,0),([4,11,3,1,15,9,3,9],0,0),([4,11,3,1,15,9,3,9],0,1),([4,11,3,6,5,4,13,14],0,0),([4,11,3,6,5,4,13,18],1,0),([4,11,3,6,5,4,13,18],1,1),([4,11,7,11,14,14,3,4],1,0),([4,11,7,11,14,14,3,9],0,0),([4,11,7,11,14,14,3,9],0,1),([4,11,7,16,4,9,13,14],0,0),([4,11,7,16,4,9,13,18],1,0),([4,11,7,16,4,9,13,18],1,1),([4,11,7,16,4,14,13,4],0,0),([4,11,7,16,4,14,13,9],0,0),([4,11,7,16,4,14,13,8],1,0),([4,11,7,16,4,14,13,8],1,1),([4,15,13,1,5,4,13,14],0,0),([4,15,13,1,5,4,13,18],1,0),([4,15,13,1,5,4,13,18],1,1),([4,15,13,5,15,4,3,9],1,0),([4,15,13,5,15,4,3,14],1,0),([4,15,13,5,15,9,3,4],1,0),([4,15,13,5,15,9,3,9],0,0),([4,15,13,5,15,9,3,9],0,1),([4,15,17,11,4,9,13,14],0,0),([4,15,17,11,4,9,13,18],1,0),([4,15,17,11,4,9,13,18],1,1),([4,15,17,11,4,14,13,4],0,0),([4,15,17,11,4,14,13,9],0,0),([4,15,17,11,4,14,13,8],1,0),([4,15,17,11,4,14,13,8],1,1),([4,15,17,15,14,14,3,4],1,0),([4,15,17,15,14,14,3,9],0,0),([4,15,17,15,14,14,3,9],0,1)]

theorem saved_node_62874 :
    PlainNodeCoverage [7,3,9,10,4,0,17,16] [] 1 0 0 1 7 saved_rows_62874 := by
  have hChildren : ∀ e, e∈[(4,1,0),(4,1,1)] →
      PrefixTransitionCover [3,9,10,4,0,17,16] [] 1 0
        (fun result => result∈saved_rows_62874) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62872 := saved_node_62872 child hChild
      have hLift : ((saved_rows_62872).map (prependEndpoint 4)).all
          (fun result => decide (result∈saved_rows_62874))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 4 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_62873 := saved_node_62873 child hChild
      have hLift : ((saved_rows_62873).map (prependEndpoint 4)).all
          (fun result => decide (result∈saved_rows_62874))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 4 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 7 [3,9,10,4,0,17,16] [] 1 0 0 1 7
    [(4,1,0),(4,1,1)] (fun result => result∈saved_rows_62874)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_054 hChildren result hResult

def saved_rows_62878 : List EndpointRow := [([10,0,13,11,4,9,13,14],0,0),([10,0,13,11,4,9,13,18],1,0),([10,0,13,11,4,9,13,18],1,1),([10,0,13,11,4,14,13,4],0,0),([10,0,13,11,4,14,13,9],0,0),([10,0,13,11,4,14,13,8],1,0),([10,0,13,11,4,14,13,8],1,1),([10,0,13,15,14,14,3,4],1,0),([10,0,13,15,14,14,3,9],0,0),([10,0,13,15,14,14,3,9],0,1),([10,0,18,1,5,4,13,14],0,0),([10,0,18,1,5,4,13,18],1,0),([10,0,18,1,5,4,13,18],1,1),([10,0,18,5,15,4,3,9],1,0),([10,0,18,5,15,4,3,14],1,0),([10,0,18,5,15,9,3,4],1,0),([10,0,18,5,15,9,3,9],0,0),([10,0,18,5,15,9,3,9],0,1),([10,5,3,11,14,14,3,4],1,0),([10,5,3,11,14,14,3,9],0,0),([10,5,3,11,14,14,3,9],0,1),([10,5,3,16,4,9,13,14],0,0),([10,5,3,16,4,9,13,18],1,0),([10,5,3,16,4,9,13,18],1,1),([10,5,3,16,4,14,13,4],0,0),([10,5,3,16,4,14,13,9],0,0),([10,5,3,16,4,14,13,8],1,0),([10,5,3,16,4,14,13,8],1,1),([10,5,8,1,15,4,3,9],1,0),([10,5,8,1,15,4,3,14],1,0),([10,5,8,1,15,9,3,4],1,0),([10,5,8,1,15,9,3,9],0,0),([10,5,8,1,15,9,3,9],0,1),([10,5,8,6,5,4,13,14],0,0),([10,5,8,6,5,4,13,18],1,0),([10,5,8,6,5,4,13,18],1,1)]

theorem saved_node_62878 :
    PlainNodeCoverage [7,3,9,10,4,0,17,16] [] 1 1 1 0 5 saved_rows_62878 := by
  have hChildren : ∀ e, e∈[(10,0,0),(10,0,1)] →
      PrefixTransitionCover [3,9,10,4,0,17,16] [] 1 1
        (fun result => result∈saved_rows_62878) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62876 := saved_node_62876 child hChild
      have hLift : ((saved_rows_62876).map (prependEndpoint 10)).all
          (fun result => decide (result∈saved_rows_62878))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 10 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_62877 := saved_node_62877 child hChild
      have hLift : ((saved_rows_62877).map (prependEndpoint 10)).all
          (fun result => decide (result∈saved_rows_62878))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 10 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 7 [3,9,10,4,0,17,16] [] 1 1 1 0 5
    [(10,0,0),(10,0,1)] (fun result => result∈saved_rows_62878)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_055 hChildren result hResult

def saved_rows_62881 : List EndpointRow := [([14,10,13,1,5,4,13,14],0,0),([14,10,13,1,5,4,13,18],1,0),([14,10,13,1,5,4,13,18],1,1),([14,10,13,5,15,4,3,9],1,0),([14,10,13,5,15,4,3,14],1,0),([14,10,13,5,15,9,3,4],1,0),([14,10,13,5,15,9,3,9],0,0),([14,10,13,5,15,9,3,9],0,1),([14,10,17,11,4,9,13,14],0,0),([14,10,17,11,4,9,13,18],1,0),([14,10,17,11,4,9,13,18],1,1),([14,10,17,11,4,14,13,4],0,0),([14,10,17,11,4,14,13,9],0,0),([14,10,17,11,4,14,13,8],1,0),([14,10,17,11,4,14,13,8],1,1),([14,10,17,15,14,14,3,4],1,0),([14,10,17,15,14,14,3,9],0,0),([14,10,17,15,14,14,3,9],0,1),([14,15,3,1,15,4,3,9],1,0),([14,15,3,1,15,4,3,14],1,0),([14,15,3,1,15,9,3,4],1,0),([14,15,3,1,15,9,3,9],0,0),([14,15,3,1,15,9,3,9],0,1),([14,15,3,6,5,4,13,14],0,0),([14,15,3,6,5,4,13,18],1,0),([14,15,3,6,5,4,13,18],1,1),([14,15,7,11,14,14,3,4],1,0),([14,15,7,11,14,14,3,9],0,0),([14,15,7,11,14,14,3,9],0,1),([14,15,7,16,4,9,13,14],0,0),([14,15,7,16,4,9,13,18],1,0),([14,15,7,16,4,9,13,18],1,1),([14,15,7,16,4,14,13,4],0,0),([14,15,7,16,4,14,13,9],0,0),([14,15,7,16,4,14,13,8],1,0),([14,15,7,16,4,14,13,8],1,1)]

theorem saved_node_62881 :
    PlainNodeCoverage [7,3,9,10,4,0,17,16] [] 1 1 1 1 6 saved_rows_62881 := by
  have hChildren : ∀ e, e∈[(14,1,0),(14,1,1)] →
      PrefixTransitionCover [3,9,10,4,0,17,16] [] 1 1
        (fun result => result∈saved_rows_62881) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62879 := saved_node_62879 child hChild
      have hLift : ((saved_rows_62879).map (prependEndpoint 14)).all
          (fun result => decide (result∈saved_rows_62881))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 14 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_62880 := saved_node_62880 child hChild
      have hLift : ((saved_rows_62880).map (prependEndpoint 14)).all
          (fun result => decide (result∈saved_rows_62881))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 14 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 7 [3,9,10,4,0,17,16] [] 1 1 1 1 6
    [(14,1,0),(14,1,1)] (fun result => result∈saved_rows_62881)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_058 hChildren result hResult

def saved_rows_62850 : List EndpointRow := [([3,0,11,3,1,15,4,3,9],1,0),([3,0,11,3,1,15,4,3,14],1,0),([3,0,11,3,1,15,9,3,4],1,0),([3,0,11,3,1,15,9,3,9],0,0),([3,0,11,3,1,15,9,3,9],0,1),([3,0,11,3,6,5,4,13,14],0,0),([3,0,11,3,6,5,4,13,18],1,0),([3,0,11,3,6,5,4,13,18],1,1),([3,0,11,7,11,14,14,3,4],1,0),([3,0,11,7,11,14,14,3,9],0,0),([3,0,11,7,11,14,14,3,9],0,1),([3,0,11,7,16,4,9,13,14],0,0),([3,0,11,7,16,4,9,13,18],1,0),([3,0,11,7,16,4,9,13,18],1,1),([3,0,11,7,16,4,14,13,4],0,0),([3,0,11,7,16,4,14,13,9],0,0),([3,0,11,7,16,4,14,13,8],1,0),([3,0,11,7,16,4,14,13,8],1,1),([3,0,15,13,1,5,4,13,14],0,0),([3,0,15,13,1,5,4,13,18],1,0),([3,0,15,13,1,5,4,13,18],1,1),([3,0,15,13,5,15,4,3,9],1,0),([3,0,15,13,5,15,4,3,14],1,0),([3,0,15,13,5,15,9,3,4],1,0),([3,0,15,13,5,15,9,3,9],0,0),([3,0,15,13,5,15,9,3,9],0,1),([3,0,15,17,11,4,9,13,14],0,0),([3,0,15,17,11,4,9,13,18],1,0),([3,0,15,17,11,4,9,13,18],1,1),([3,0,15,17,11,4,14,13,4],0,0),([3,0,15,17,11,4,14,13,9],0,0),([3,0,15,17,11,4,14,13,8],1,0),([3,0,15,17,11,4,14,13,8],1,1),([3,0,15,17,15,14,14,3,4],1,0),([3,0,15,17,15,14,14,3,9],0,0),([3,0,15,17,15,14,14,3,9],0,1),([3,5,1,3,11,14,14,3,4],1,0),([3,5,1,3,11,14,14,3,9],0,0),([3,5,1,3,11,14,14,3,9],0,1),([3,5,1,3,16,4,9,13,14],0,0),([3,5,1,3,16,4,9,13,18],1,0),([3,5,1,3,16,4,9,13,18],1,1),([3,5,1,3,16,4,14,13,4],0,0),([3,5,1,3,16,4,14,13,9],0,0),([3,5,1,3,16,4,14,13,8],1,0),([3,5,1,3,16,4,14,13,8],1,1),([3,5,1,8,1,15,4,3,9],1,0),([3,5,1,8,1,15,4,3,14],1,0),([3,5,1,8,1,15,9,3,4],1,0),([3,5,1,8,1,15,9,3,9],0,0),([3,5,1,8,1,15,9,3,9],0,1),([3,5,1,8,6,5,4,13,14],0,0),([3,5,1,8,6,5,4,13,18],1,0),([3,5,1,8,6,5,4,13,18],1,1),([3,5,5,13,11,4,9,13,14],0,0),([3,5,5,13,11,4,9,13,18],1,0),([3,5,5,13,11,4,9,13,18],1,1),([3,5,5,13,11,4,14,13,4],0,0),([3,5,5,13,11,4,14,13,9],0,0),([3,5,5,13,11,4,14,13,8],1,0),([3,5,5,13,11,4,14,13,8],1,1),([3,5,5,13,15,14,14,3,4],1,0),([3,5,5,13,15,14,14,3,9],0,0),([3,5,5,13,15,14,14,3,9],0,1),([3,5,5,18,1,5,4,13,14],0,0),([3,5,5,18,1,5,4,13,18],1,0),([3,5,5,18,1,5,4,13,18],1,1),([3,5,5,18,5,15,4,3,9],1,0),([3,5,5,18,5,15,4,3,14],1,0),([3,5,5,18,5,15,9,3,4],1,0),([3,5,5,18,5,15,9,3,9],0,0),([3,5,5,18,5,15,9,3,9],0,1)]

theorem saved_node_62850 :
    PlainNodeCoverage [10,7,3,9,10,4,0,17,16] [] 0 0 0 0 4 saved_rows_62850 := by
  have hChildren : ∀ e, e∈[(3,0,0),(3,0,1)] →
      PrefixTransitionCover [7,3,9,10,4,0,17,16] [] 0 0
        (fun result => result∈saved_rows_62850) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62834 := saved_node_62834 child hChild
      have hLift : ((saved_rows_62834).map (prependEndpoint 3)).all
          (fun result => decide (result∈saved_rows_62850))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 3 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_62849 := saved_node_62849 child hChild
      have hLift : ((saved_rows_62849).map (prependEndpoint 3)).all
          (fun result => decide (result∈saved_rows_62850))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 3 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [7,3,9,10,4,0,17,16] [] 0 0 0 0 4
    [(3,0,0),(3,0,1)] (fun result => result∈saved_rows_62850)
    UniformCapLeftTailDynamics.Q7Query2174Cells02.cell_096 hChildren result hResult

def saved_rows_62865 : List EndpointRow := [([7,10,10,13,1,5,4,13,14],0,0),([7,10,10,13,1,5,4,13,18],1,0),([7,10,10,13,1,5,4,13,18],1,1),([7,10,10,13,5,15,4,3,9],1,0),([7,10,10,13,5,15,4,3,14],1,0),([7,10,10,13,5,15,9,3,4],1,0),([7,10,10,13,5,15,9,3,9],0,0),([7,10,10,13,5,15,9,3,9],0,1),([7,10,10,17,11,4,9,13,14],0,0),([7,10,10,17,11,4,9,13,18],1,0),([7,10,10,17,11,4,9,13,18],1,1),([7,10,10,17,11,4,14,13,4],0,0),([7,10,10,17,11,4,14,13,9],0,0),([7,10,10,17,11,4,14,13,8],1,0),([7,10,10,17,11,4,14,13,8],1,1),([7,10,10,17,15,14,14,3,4],1,0),([7,10,10,17,15,14,14,3,9],0,0),([7,10,10,17,15,14,14,3,9],0,1),([7,10,15,3,1,15,4,3,9],1,0),([7,10,15,3,1,15,4,3,14],1,0),([7,10,15,3,1,15,9,3,4],1,0),([7,10,15,3,1,15,9,3,9],0,0),([7,10,15,3,1,15,9,3,9],0,1),([7,10,15,3,6,5,4,13,14],0,0),([7,10,15,3,6,5,4,13,18],1,0),([7,10,15,3,6,5,4,13,18],1,1),([7,10,15,7,11,14,14,3,4],1,0),([7,10,15,7,11,14,14,3,9],0,0),([7,10,15,7,11,14,14,3,9],0,1),([7,10,15,7,16,4,9,13,14],0,0),([7,10,15,7,16,4,9,13,18],1,0),([7,10,15,7,16,4,9,13,18],1,1),([7,10,15,7,16,4,14,13,4],0,0),([7,10,15,7,16,4,14,13,9],0,0),([7,10,15,7,16,4,14,13,8],1,0),([7,10,15,7,16,4,14,13,8],1,1),([7,15,0,13,11,4,9,13,14],0,0),([7,15,0,13,11,4,9,13,18],1,0),([7,15,0,13,11,4,9,13,18],1,1),([7,15,0,13,11,4,14,13,4],0,0),([7,15,0,13,11,4,14,13,9],0,0),([7,15,0,13,11,4,14,13,8],1,0),([7,15,0,13,11,4,14,13,8],1,1),([7,15,0,13,15,14,14,3,4],1,0),([7,15,0,13,15,14,14,3,9],0,0),([7,15,0,13,15,14,14,3,9],0,1),([7,15,0,18,1,5,4,13,14],0,0),([7,15,0,18,1,5,4,13,18],1,0),([7,15,0,18,1,5,4,13,18],1,1),([7,15,0,18,5,15,4,3,9],1,0),([7,15,0,18,5,15,4,3,14],1,0),([7,15,0,18,5,15,9,3,4],1,0),([7,15,0,18,5,15,9,3,9],0,0),([7,15,0,18,5,15,9,3,9],0,1),([7,15,5,3,11,14,14,3,4],1,0),([7,15,5,3,11,14,14,3,9],0,0),([7,15,5,3,11,14,14,3,9],0,1),([7,15,5,3,16,4,9,13,14],0,0),([7,15,5,3,16,4,9,13,18],1,0),([7,15,5,3,16,4,9,13,18],1,1),([7,15,5,3,16,4,14,13,4],0,0),([7,15,5,3,16,4,14,13,9],0,0),([7,15,5,3,16,4,14,13,8],1,0),([7,15,5,3,16,4,14,13,8],1,1),([7,15,5,8,1,15,4,3,9],1,0),([7,15,5,8,1,15,4,3,14],1,0),([7,15,5,8,1,15,9,3,4],1,0),([7,15,5,8,1,15,9,3,9],0,0),([7,15,5,8,1,15,9,3,9],0,1),([7,15,5,8,6,5,4,13,14],0,0),([7,15,5,8,6,5,4,13,18],1,0),([7,15,5,8,6,5,4,13,18],1,1)]

theorem saved_node_62865 :
    PlainNodeCoverage [10,7,3,9,10,4,0,17,16] [] 0 0 0 1 5 saved_rows_62865 := by
  have hChildren : ∀ e, e∈[(7,1,0),(7,1,1)] →
      PrefixTransitionCover [7,3,9,10,4,0,17,16] [] 0 0
        (fun result => result∈saved_rows_62865) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62857 := saved_node_62857 child hChild
      have hLift : ((saved_rows_62857).map (prependEndpoint 7)).all
          (fun result => decide (result∈saved_rows_62865))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 7 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_62864 := saved_node_62864 child hChild
      have hLift : ((saved_rows_62864).map (prependEndpoint 7)).all
          (fun result => decide (result∈saved_rows_62865))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 7 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [7,3,9,10,4,0,17,16] [] 0 0 0 1 5
    [(7,1,0),(7,1,1)] (fun result => result∈saved_rows_62865)
    UniformCapLeftTailDynamics.Q7Query2174Cells02.cell_097 hChildren result hResult

def saved_rows_62875 : List EndpointRow := [([13,0,1,3,11,14,14,3,4],1,0),([13,0,1,3,11,14,14,3,9],0,0),([13,0,1,3,11,14,14,3,9],0,1),([13,0,1,3,16,4,9,13,14],0,0),([13,0,1,3,16,4,9,13,18],1,0),([13,0,1,3,16,4,9,13,18],1,1),([13,0,1,3,16,4,14,13,4],0,0),([13,0,1,3,16,4,14,13,9],0,0),([13,0,1,3,16,4,14,13,8],1,0),([13,0,1,3,16,4,14,13,8],1,1),([13,0,1,8,1,15,4,3,9],1,0),([13,0,1,8,1,15,4,3,14],1,0),([13,0,1,8,1,15,9,3,4],1,0),([13,0,1,8,1,15,9,3,9],0,0),([13,0,1,8,1,15,9,3,9],0,1),([13,0,1,8,6,5,4,13,14],0,0),([13,0,1,8,6,5,4,13,18],1,0),([13,0,1,8,6,5,4,13,18],1,1),([13,0,5,13,11,4,9,13,14],0,0),([13,0,5,13,11,4,9,13,18],1,0),([13,0,5,13,11,4,9,13,18],1,1),([13,0,5,13,11,4,14,13,4],0,0),([13,0,5,13,11,4,14,13,9],0,0),([13,0,5,13,11,4,14,13,8],1,0),([13,0,5,13,11,4,14,13,8],1,1),([13,0,5,13,15,14,14,3,4],1,0),([13,0,5,13,15,14,14,3,9],0,0),([13,0,5,13,15,14,14,3,9],0,1),([13,0,5,18,1,5,4,13,14],0,0),([13,0,5,18,1,5,4,13,18],1,0),([13,0,5,18,1,5,4,13,18],1,1),([13,0,5,18,5,15,4,3,9],1,0),([13,0,5,18,5,15,4,3,14],1,0),([13,0,5,18,5,15,9,3,4],1,0),([13,0,5,18,5,15,9,3,9],0,0),([13,0,5,18,5,15,9,3,9],0,1),([13,4,11,3,1,15,4,3,9],1,0),([13,4,11,3,1,15,4,3,14],1,0),([13,4,11,3,1,15,9,3,4],1,0),([13,4,11,3,1,15,9,3,9],0,0),([13,4,11,3,1,15,9,3,9],0,1),([13,4,11,3,6,5,4,13,14],0,0),([13,4,11,3,6,5,4,13,18],1,0),([13,4,11,3,6,5,4,13,18],1,1),([13,4,11,7,11,14,14,3,4],1,0),([13,4,11,7,11,14,14,3,9],0,0),([13,4,11,7,11,14,14,3,9],0,1),([13,4,11,7,16,4,9,13,14],0,0),([13,4,11,7,16,4,9,13,18],1,0),([13,4,11,7,16,4,9,13,18],1,1),([13,4,11,7,16,4,14,13,4],0,0),([13,4,11,7,16,4,14,13,9],0,0),([13,4,11,7,16,4,14,13,8],1,0),([13,4,11,7,16,4,14,13,8],1,1),([13,4,15,13,1,5,4,13,14],0,0),([13,4,15,13,1,5,4,13,18],1,0),([13,4,15,13,1,5,4,13,18],1,1),([13,4,15,13,5,15,4,3,9],1,0),([13,4,15,13,5,15,4,3,14],1,0),([13,4,15,13,5,15,9,3,4],1,0),([13,4,15,13,5,15,9,3,9],0,0),([13,4,15,13,5,15,9,3,9],0,1),([13,4,15,17,11,4,9,13,14],0,0),([13,4,15,17,11,4,9,13,18],1,0),([13,4,15,17,11,4,9,13,18],1,1),([13,4,15,17,11,4,14,13,4],0,0),([13,4,15,17,11,4,14,13,9],0,0),([13,4,15,17,11,4,14,13,8],1,0),([13,4,15,17,11,4,14,13,8],1,1),([13,4,15,17,15,14,14,3,4],1,0),([13,4,15,17,15,14,14,3,9],0,0),([13,4,15,17,15,14,14,3,9],0,1)]

theorem saved_node_62875 :
    PlainNodeCoverage [10,7,3,9,10,4,0,17,16] [] 0 1 1 0 3 saved_rows_62875 := by
  have hChildren : ∀ e, e∈[(13,0,0),(13,0,1)] →
      PrefixTransitionCover [7,3,9,10,4,0,17,16] [] 0 1
        (fun result => result∈saved_rows_62875) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62871 := saved_node_62871 child hChild
      have hLift : ((saved_rows_62871).map (prependEndpoint 13)).all
          (fun result => decide (result∈saved_rows_62875))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 13 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_62874 := saved_node_62874 child hChild
      have hLift : ((saved_rows_62874).map (prependEndpoint 13)).all
          (fun result => decide (result∈saved_rows_62875))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 13 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [7,3,9,10,4,0,17,16] [] 0 1 1 0 3
    [(13,0,0),(13,0,1)] (fun result => result∈saved_rows_62875)
    UniformCapLeftTailDynamics.Q7Query2174Cells02.cell_098 hChildren result hResult

def saved_rows_62882 : List EndpointRow := [([17,10,0,13,11,4,9,13,14],0,0),([17,10,0,13,11,4,9,13,18],1,0),([17,10,0,13,11,4,9,13,18],1,1),([17,10,0,13,11,4,14,13,4],0,0),([17,10,0,13,11,4,14,13,9],0,0),([17,10,0,13,11,4,14,13,8],1,0),([17,10,0,13,11,4,14,13,8],1,1),([17,10,0,13,15,14,14,3,4],1,0),([17,10,0,13,15,14,14,3,9],0,0),([17,10,0,13,15,14,14,3,9],0,1),([17,10,0,18,1,5,4,13,14],0,0),([17,10,0,18,1,5,4,13,18],1,0),([17,10,0,18,1,5,4,13,18],1,1),([17,10,0,18,5,15,4,3,9],1,0),([17,10,0,18,5,15,4,3,14],1,0),([17,10,0,18,5,15,9,3,4],1,0),([17,10,0,18,5,15,9,3,9],0,0),([17,10,0,18,5,15,9,3,9],0,1),([17,10,5,3,11,14,14,3,4],1,0),([17,10,5,3,11,14,14,3,9],0,0),([17,10,5,3,11,14,14,3,9],0,1),([17,10,5,3,16,4,9,13,14],0,0),([17,10,5,3,16,4,9,13,18],1,0),([17,10,5,3,16,4,9,13,18],1,1),([17,10,5,3,16,4,14,13,4],0,0),([17,10,5,3,16,4,14,13,9],0,0),([17,10,5,3,16,4,14,13,8],1,0),([17,10,5,3,16,4,14,13,8],1,1),([17,10,5,8,1,15,4,3,9],1,0),([17,10,5,8,1,15,4,3,14],1,0),([17,10,5,8,1,15,9,3,4],1,0),([17,10,5,8,1,15,9,3,9],0,0),([17,10,5,8,1,15,9,3,9],0,1),([17,10,5,8,6,5,4,13,14],0,0),([17,10,5,8,6,5,4,13,18],1,0),([17,10,5,8,6,5,4,13,18],1,1),([17,14,10,13,1,5,4,13,14],0,0),([17,14,10,13,1,5,4,13,18],1,0),([17,14,10,13,1,5,4,13,18],1,1),([17,14,10,13,5,15,4,3,9],1,0),([17,14,10,13,5,15,4,3,14],1,0),([17,14,10,13,5,15,9,3,4],1,0),([17,14,10,13,5,15,9,3,9],0,0),([17,14,10,13,5,15,9,3,9],0,1),([17,14,10,17,11,4,9,13,14],0,0),([17,14,10,17,11,4,9,13,18],1,0),([17,14,10,17,11,4,9,13,18],1,1),([17,14,10,17,11,4,14,13,4],0,0),([17,14,10,17,11,4,14,13,9],0,0),([17,14,10,17,11,4,14,13,8],1,0),([17,14,10,17,11,4,14,13,8],1,1),([17,14,10,17,15,14,14,3,4],1,0),([17,14,10,17,15,14,14,3,9],0,0),([17,14,10,17,15,14,14,3,9],0,1),([17,14,15,3,1,15,4,3,9],1,0),([17,14,15,3,1,15,4,3,14],1,0),([17,14,15,3,1,15,9,3,4],1,0),([17,14,15,3,1,15,9,3,9],0,0),([17,14,15,3,1,15,9,3,9],0,1),([17,14,15,3,6,5,4,13,14],0,0),([17,14,15,3,6,5,4,13,18],1,0),([17,14,15,3,6,5,4,13,18],1,1),([17,14,15,7,11,14,14,3,4],1,0),([17,14,15,7,11,14,14,3,9],0,0),([17,14,15,7,11,14,14,3,9],0,1),([17,14,15,7,16,4,9,13,14],0,0),([17,14,15,7,16,4,9,13,18],1,0),([17,14,15,7,16,4,9,13,18],1,1),([17,14,15,7,16,4,14,13,4],0,0),([17,14,15,7,16,4,14,13,9],0,0),([17,14,15,7,16,4,14,13,8],1,0),([17,14,15,7,16,4,14,13,8],1,1)]

theorem saved_node_62882 :
    PlainNodeCoverage [10,7,3,9,10,4,0,17,16] [] 0 1 1 1 4 saved_rows_62882 := by
  have hChildren : ∀ e, e∈[(17,1,0),(17,1,1)] →
      PrefixTransitionCover [7,3,9,10,4,0,17,16] [] 0 1
        (fun result => result∈saved_rows_62882) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62878 := saved_node_62878 child hChild
      have hLift : ((saved_rows_62878).map (prependEndpoint 17)).all
          (fun result => decide (result∈saved_rows_62882))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 17 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_62881 := saved_node_62881 child hChild
      have hLift : ((saved_rows_62881).map (prependEndpoint 17)).all
          (fun result => decide (result∈saved_rows_62882))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 17 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 10 [7,3,9,10,4,0,17,16] [] 0 1 1 1 4
    [(17,1,0),(17,1,1)] (fun result => result∈saved_rows_62882)
    UniformCapLeftTailDynamics.Q7Query2174Cells02.cell_099 hChildren result hResult

def saved_rows_62866 : List EndpointRow := [([2,3,0,11,3,1,15,4,3,9],1,0),([2,3,0,11,3,1,15,4,3,14],1,0),([2,3,0,11,3,1,15,9,3,4],1,0),([2,3,0,11,3,1,15,9,3,9],0,0),([2,3,0,11,3,1,15,9,3,9],0,1),([2,3,0,11,3,6,5,4,13,14],0,0),([2,3,0,11,3,6,5,4,13,18],1,0),([2,3,0,11,3,6,5,4,13,18],1,1),([2,3,0,11,7,11,14,14,3,4],1,0),([2,3,0,11,7,11,14,14,3,9],0,0),([2,3,0,11,7,11,14,14,3,9],0,1),([2,3,0,11,7,16,4,9,13,14],0,0),([2,3,0,11,7,16,4,9,13,18],1,0),([2,3,0,11,7,16,4,9,13,18],1,1),([2,3,0,11,7,16,4,14,13,4],0,0),([2,3,0,11,7,16,4,14,13,9],0,0),([2,3,0,11,7,16,4,14,13,8],1,0),([2,3,0,11,7,16,4,14,13,8],1,1),([2,3,0,15,13,1,5,4,13,14],0,0),([2,3,0,15,13,1,5,4,13,18],1,0),([2,3,0,15,13,1,5,4,13,18],1,1),([2,3,0,15,13,5,15,4,3,9],1,0),([2,3,0,15,13,5,15,4,3,14],1,0),([2,3,0,15,13,5,15,9,3,4],1,0),([2,3,0,15,13,5,15,9,3,9],0,0),([2,3,0,15,13,5,15,9,3,9],0,1),([2,3,0,15,17,11,4,9,13,14],0,0),([2,3,0,15,17,11,4,9,13,18],1,0),([2,3,0,15,17,11,4,9,13,18],1,1),([2,3,0,15,17,11,4,14,13,4],0,0),([2,3,0,15,17,11,4,14,13,9],0,0),([2,3,0,15,17,11,4,14,13,8],1,0),([2,3,0,15,17,11,4,14,13,8],1,1),([2,3,0,15,17,15,14,14,3,4],1,0),([2,3,0,15,17,15,14,14,3,9],0,0),([2,3,0,15,17,15,14,14,3,9],0,1),([2,3,5,1,3,11,14,14,3,4],1,0),([2,3,5,1,3,11,14,14,3,9],0,0),([2,3,5,1,3,11,14,14,3,9],0,1),([2,3,5,1,3,16,4,9,13,14],0,0),([2,3,5,1,3,16,4,9,13,18],1,0),([2,3,5,1,3,16,4,9,13,18],1,1),([2,3,5,1,3,16,4,14,13,4],0,0),([2,3,5,1,3,16,4,14,13,9],0,0),([2,3,5,1,3,16,4,14,13,8],1,0),([2,3,5,1,3,16,4,14,13,8],1,1),([2,3,5,1,8,1,15,4,3,9],1,0),([2,3,5,1,8,1,15,4,3,14],1,0),([2,3,5,1,8,1,15,9,3,4],1,0),([2,3,5,1,8,1,15,9,3,9],0,0),([2,3,5,1,8,1,15,9,3,9],0,1),([2,3,5,1,8,6,5,4,13,14],0,0),([2,3,5,1,8,6,5,4,13,18],1,0),([2,3,5,1,8,6,5,4,13,18],1,1),([2,3,5,5,13,11,4,9,13,14],0,0),([2,3,5,5,13,11,4,9,13,18],1,0),([2,3,5,5,13,11,4,9,13,18],1,1),([2,3,5,5,13,11,4,14,13,4],0,0),([2,3,5,5,13,11,4,14,13,9],0,0),([2,3,5,5,13,11,4,14,13,8],1,0),([2,3,5,5,13,11,4,14,13,8],1,1),([2,3,5,5,13,15,14,14,3,4],1,0),([2,3,5,5,13,15,14,14,3,9],0,0),([2,3,5,5,13,15,14,14,3,9],0,1),([2,3,5,5,18,1,5,4,13,14],0,0),([2,3,5,5,18,1,5,4,13,18],1,0),([2,3,5,5,18,1,5,4,13,18],1,1),([2,3,5,5,18,5,15,4,3,9],1,0),([2,3,5,5,18,5,15,4,3,14],1,0),([2,3,5,5,18,5,15,9,3,4],1,0),([2,3,5,5,18,5,15,9,3,9],0,0),([2,3,5,5,18,5,15,9,3,9],0,1),([2,7,10,10,13,1,5,4,13,14],0,0),([2,7,10,10,13,1,5,4,13,18],1,0),([2,7,10,10,13,1,5,4,13,18],1,1),([2,7,10,10,13,5,15,4,3,9],1,0),([2,7,10,10,13,5,15,4,3,14],1,0),([2,7,10,10,13,5,15,9,3,4],1,0),([2,7,10,10,13,5,15,9,3,9],0,0),([2,7,10,10,13,5,15,9,3,9],0,1),([2,7,10,10,17,11,4,9,13,14],0,0),([2,7,10,10,17,11,4,9,13,18],1,0),([2,7,10,10,17,11,4,9,13,18],1,1),([2,7,10,10,17,11,4,14,13,4],0,0),([2,7,10,10,17,11,4,14,13,9],0,0),([2,7,10,10,17,11,4,14,13,8],1,0),([2,7,10,10,17,11,4,14,13,8],1,1),([2,7,10,10,17,15,14,14,3,4],1,0),([2,7,10,10,17,15,14,14,3,9],0,0),([2,7,10,10,17,15,14,14,3,9],0,1),([2,7,10,15,3,1,15,4,3,9],1,0),([2,7,10,15,3,1,15,4,3,14],1,0),([2,7,10,15,3,1,15,9,3,4],1,0),([2,7,10,15,3,1,15,9,3,9],0,0),([2,7,10,15,3,1,15,9,3,9],0,1),([2,7,10,15,3,6,5,4,13,14],0,0),([2,7,10,15,3,6,5,4,13,18],1,0),([2,7,10,15,3,6,5,4,13,18],1,1),([2,7,10,15,7,11,14,14,3,4],1,0),([2,7,10,15,7,11,14,14,3,9],0,0),([2,7,10,15,7,11,14,14,3,9],0,1),([2,7,10,15,7,16,4,9,13,14],0,0),([2,7,10,15,7,16,4,9,13,18],1,0),([2,7,10,15,7,16,4,9,13,18],1,1),([2,7,10,15,7,16,4,14,13,4],0,0),([2,7,10,15,7,16,4,14,13,9],0,0),([2,7,10,15,7,16,4,14,13,8],1,0),([2,7,10,15,7,16,4,14,13,8],1,1),([2,7,15,0,13,11,4,9,13,14],0,0),([2,7,15,0,13,11,4,9,13,18],1,0),([2,7,15,0,13,11,4,9,13,18],1,1),([2,7,15,0,13,11,4,14,13,4],0,0),([2,7,15,0,13,11,4,14,13,9],0,0),([2,7,15,0,13,11,4,14,13,8],1,0),([2,7,15,0,13,11,4,14,13,8],1,1),([2,7,15,0,13,15,14,14,3,4],1,0),([2,7,15,0,13,15,14,14,3,9],0,0),([2,7,15,0,13,15,14,14,3,9],0,1),([2,7,15,0,18,1,5,4,13,14],0,0),([2,7,15,0,18,1,5,4,13,18],1,0),([2,7,15,0,18,1,5,4,13,18],1,1),([2,7,15,0,18,5,15,4,3,9],1,0),([2,7,15,0,18,5,15,4,3,14],1,0),([2,7,15,0,18,5,15,9,3,4],1,0),([2,7,15,0,18,5,15,9,3,9],0,0),([2,7,15,0,18,5,15,9,3,9],0,1),([2,7,15,5,3,11,14,14,3,4],1,0),([2,7,15,5,3,11,14,14,3,9],0,0),([2,7,15,5,3,11,14,14,3,9],0,1),([2,7,15,5,3,16,4,9,13,14],0,0),([2,7,15,5,3,16,4,9,13,18],1,0),([2,7,15,5,3,16,4,9,13,18],1,1),([2,7,15,5,3,16,4,14,13,4],0,0),([2,7,15,5,3,16,4,14,13,9],0,0),([2,7,15,5,3,16,4,14,13,8],1,0),([2,7,15,5,3,16,4,14,13,8],1,1),([2,7,15,5,8,1,15,4,3,9],1,0),([2,7,15,5,8,1,15,4,3,14],1,0),([2,7,15,5,8,1,15,9,3,4],1,0),([2,7,15,5,8,1,15,9,3,9],0,0),([2,7,15,5,8,1,15,9,3,9],0,1),([2,7,15,5,8,6,5,4,13,14],0,0),([2,7,15,5,8,6,5,4,13,18],1,0),([2,7,15,5,8,6,5,4,13,18],1,1)]

theorem saved_node_62866 :
    PlainNodeCoverage [11,10,7,3,9,10,4,0,17,16] [2] 0 0 0 0 7 saved_rows_62866 := by
  have hChildren : ∀ e, e∈[(2,0,0),(2,0,1)] →
      PrefixTransitionCover [10,7,3,9,10,4,0,17,16] [2] 0 0
        (fun result => result∈saved_rows_62866) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62850 := saved_node_62850 child hChild
      have hLift : ((saved_rows_62850).map (prependEndpoint 2)).all
          (fun result => decide (result∈saved_rows_62866))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 2 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_62865 := saved_node_62865 child hChild
      have hLift : ((saved_rows_62865).map (prependEndpoint 2)).all
          (fun result => decide (result∈saved_rows_62866))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 2 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 11 [10,7,3,9,10,4,0,17,16] [2] 0 0 0 0 7
    [(2,0,0),(2,0,1)] (fun result => result∈saved_rows_62866)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_050 hChildren result hResult

def saved_rows_62867 : List EndpointRow := []

theorem saved_node_62867 :
    PlainNodeCoverage [11,10,7,3,9,10,4,0,17,16] [2] 0 0 0 1 8 saved_rows_62867 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [10,7,3,9,10,4,0,17,16] [2] 0 0
        (fun result => result∈saved_rows_62867) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 11 [10,7,3,9,10,4,0,17,16] [2] 0 0 0 1 8
    [] (fun result => result∈saved_rows_62867)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_051 hChildren result hResult

def saved_rows_62868 : List EndpointRow := []

theorem saved_node_62868 :
    PlainNodeCoverage [11,10,7,3,9,10,4,0,17,16] [6] 0 0 0 0 7 saved_rows_62868 := by
  have hChildren : ∀ e, e∈[] →
      PrefixTransitionCover [10,7,3,9,10,4,0,17,16] [6] 0 0
        (fun result => result∈saved_rows_62868) e := by
    intro e hEdge
    exact False.elim (List.not_mem_nil hEdge)
  intro result hResult
  exact prefix_cons_cover_of_edges 11 [10,7,3,9,10,4,0,17,16] [6] 0 0 0 0 7
    [] (fun result => result∈saved_rows_62868)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_052 hChildren result hResult

def saved_rows_62883 : List EndpointRow := [([6,13,0,1,3,11,14,14,3,4],1,0),([6,13,0,1,3,11,14,14,3,9],0,0),([6,13,0,1,3,11,14,14,3,9],0,1),([6,13,0,1,3,16,4,9,13,14],0,0),([6,13,0,1,3,16,4,9,13,18],1,0),([6,13,0,1,3,16,4,9,13,18],1,1),([6,13,0,1,3,16,4,14,13,4],0,0),([6,13,0,1,3,16,4,14,13,9],0,0),([6,13,0,1,3,16,4,14,13,8],1,0),([6,13,0,1,3,16,4,14,13,8],1,1),([6,13,0,1,8,1,15,4,3,9],1,0),([6,13,0,1,8,1,15,4,3,14],1,0),([6,13,0,1,8,1,15,9,3,4],1,0),([6,13,0,1,8,1,15,9,3,9],0,0),([6,13,0,1,8,1,15,9,3,9],0,1),([6,13,0,1,8,6,5,4,13,14],0,0),([6,13,0,1,8,6,5,4,13,18],1,0),([6,13,0,1,8,6,5,4,13,18],1,1),([6,13,0,5,13,11,4,9,13,14],0,0),([6,13,0,5,13,11,4,9,13,18],1,0),([6,13,0,5,13,11,4,9,13,18],1,1),([6,13,0,5,13,11,4,14,13,4],0,0),([6,13,0,5,13,11,4,14,13,9],0,0),([6,13,0,5,13,11,4,14,13,8],1,0),([6,13,0,5,13,11,4,14,13,8],1,1),([6,13,0,5,13,15,14,14,3,4],1,0),([6,13,0,5,13,15,14,14,3,9],0,0),([6,13,0,5,13,15,14,14,3,9],0,1),([6,13,0,5,18,1,5,4,13,14],0,0),([6,13,0,5,18,1,5,4,13,18],1,0),([6,13,0,5,18,1,5,4,13,18],1,1),([6,13,0,5,18,5,15,4,3,9],1,0),([6,13,0,5,18,5,15,4,3,14],1,0),([6,13,0,5,18,5,15,9,3,4],1,0),([6,13,0,5,18,5,15,9,3,9],0,0),([6,13,0,5,18,5,15,9,3,9],0,1),([6,13,4,11,3,1,15,4,3,9],1,0),([6,13,4,11,3,1,15,4,3,14],1,0),([6,13,4,11,3,1,15,9,3,4],1,0),([6,13,4,11,3,1,15,9,3,9],0,0),([6,13,4,11,3,1,15,9,3,9],0,1),([6,13,4,11,3,6,5,4,13,14],0,0),([6,13,4,11,3,6,5,4,13,18],1,0),([6,13,4,11,3,6,5,4,13,18],1,1),([6,13,4,11,7,11,14,14,3,4],1,0),([6,13,4,11,7,11,14,14,3,9],0,0),([6,13,4,11,7,11,14,14,3,9],0,1),([6,13,4,11,7,16,4,9,13,14],0,0),([6,13,4,11,7,16,4,9,13,18],1,0),([6,13,4,11,7,16,4,9,13,18],1,1),([6,13,4,11,7,16,4,14,13,4],0,0),([6,13,4,11,7,16,4,14,13,9],0,0),([6,13,4,11,7,16,4,14,13,8],1,0),([6,13,4,11,7,16,4,14,13,8],1,1),([6,13,4,15,13,1,5,4,13,14],0,0),([6,13,4,15,13,1,5,4,13,18],1,0),([6,13,4,15,13,1,5,4,13,18],1,1),([6,13,4,15,13,5,15,4,3,9],1,0),([6,13,4,15,13,5,15,4,3,14],1,0),([6,13,4,15,13,5,15,9,3,4],1,0),([6,13,4,15,13,5,15,9,3,9],0,0),([6,13,4,15,13,5,15,9,3,9],0,1),([6,13,4,15,17,11,4,9,13,14],0,0),([6,13,4,15,17,11,4,9,13,18],1,0),([6,13,4,15,17,11,4,9,13,18],1,1),([6,13,4,15,17,11,4,14,13,4],0,0),([6,13,4,15,17,11,4,14,13,9],0,0),([6,13,4,15,17,11,4,14,13,8],1,0),([6,13,4,15,17,11,4,14,13,8],1,1),([6,13,4,15,17,15,14,14,3,4],1,0),([6,13,4,15,17,15,14,14,3,9],0,0),([6,13,4,15,17,15,14,14,3,9],0,1),([6,17,10,0,13,11,4,9,13,14],0,0),([6,17,10,0,13,11,4,9,13,18],1,0),([6,17,10,0,13,11,4,9,13,18],1,1),([6,17,10,0,13,11,4,14,13,4],0,0),([6,17,10,0,13,11,4,14,13,9],0,0),([6,17,10,0,13,11,4,14,13,8],1,0),([6,17,10,0,13,11,4,14,13,8],1,1),([6,17,10,0,13,15,14,14,3,4],1,0),([6,17,10,0,13,15,14,14,3,9],0,0),([6,17,10,0,13,15,14,14,3,9],0,1),([6,17,10,0,18,1,5,4,13,14],0,0),([6,17,10,0,18,1,5,4,13,18],1,0),([6,17,10,0,18,1,5,4,13,18],1,1),([6,17,10,0,18,5,15,4,3,9],1,0),([6,17,10,0,18,5,15,4,3,14],1,0),([6,17,10,0,18,5,15,9,3,4],1,0),([6,17,10,0,18,5,15,9,3,9],0,0),([6,17,10,0,18,5,15,9,3,9],0,1),([6,17,10,5,3,11,14,14,3,4],1,0),([6,17,10,5,3,11,14,14,3,9],0,0),([6,17,10,5,3,11,14,14,3,9],0,1),([6,17,10,5,3,16,4,9,13,14],0,0),([6,17,10,5,3,16,4,9,13,18],1,0),([6,17,10,5,3,16,4,9,13,18],1,1),([6,17,10,5,3,16,4,14,13,4],0,0),([6,17,10,5,3,16,4,14,13,9],0,0),([6,17,10,5,3,16,4,14,13,8],1,0),([6,17,10,5,3,16,4,14,13,8],1,1),([6,17,10,5,8,1,15,4,3,9],1,0),([6,17,10,5,8,1,15,4,3,14],1,0),([6,17,10,5,8,1,15,9,3,4],1,0),([6,17,10,5,8,1,15,9,3,9],0,0),([6,17,10,5,8,1,15,9,3,9],0,1),([6,17,10,5,8,6,5,4,13,14],0,0),([6,17,10,5,8,6,5,4,13,18],1,0),([6,17,10,5,8,6,5,4,13,18],1,1),([6,17,14,10,13,1,5,4,13,14],0,0),([6,17,14,10,13,1,5,4,13,18],1,0),([6,17,14,10,13,1,5,4,13,18],1,1),([6,17,14,10,13,5,15,4,3,9],1,0),([6,17,14,10,13,5,15,4,3,14],1,0),([6,17,14,10,13,5,15,9,3,4],1,0),([6,17,14,10,13,5,15,9,3,9],0,0),([6,17,14,10,13,5,15,9,3,9],0,1),([6,17,14,10,17,11,4,9,13,14],0,0),([6,17,14,10,17,11,4,9,13,18],1,0),([6,17,14,10,17,11,4,9,13,18],1,1),([6,17,14,10,17,11,4,14,13,4],0,0),([6,17,14,10,17,11,4,14,13,9],0,0),([6,17,14,10,17,11,4,14,13,8],1,0),([6,17,14,10,17,11,4,14,13,8],1,1),([6,17,14,10,17,15,14,14,3,4],1,0),([6,17,14,10,17,15,14,14,3,9],0,0),([6,17,14,10,17,15,14,14,3,9],0,1),([6,17,14,15,3,1,15,4,3,9],1,0),([6,17,14,15,3,1,15,4,3,14],1,0),([6,17,14,15,3,1,15,9,3,4],1,0),([6,17,14,15,3,1,15,9,3,9],0,0),([6,17,14,15,3,1,15,9,3,9],0,1),([6,17,14,15,3,6,5,4,13,14],0,0),([6,17,14,15,3,6,5,4,13,18],1,0),([6,17,14,15,3,6,5,4,13,18],1,1),([6,17,14,15,7,11,14,14,3,4],1,0),([6,17,14,15,7,11,14,14,3,9],0,0),([6,17,14,15,7,11,14,14,3,9],0,1),([6,17,14,15,7,16,4,9,13,14],0,0),([6,17,14,15,7,16,4,9,13,18],1,0),([6,17,14,15,7,16,4,9,13,18],1,1),([6,17,14,15,7,16,4,14,13,4],0,0),([6,17,14,15,7,16,4,14,13,9],0,0),([6,17,14,15,7,16,4,14,13,8],1,0),([6,17,14,15,7,16,4,14,13,8],1,1)]

theorem saved_node_62883 :
    PlainNodeCoverage [11,10,7,3,9,10,4,0,17,16] [6] 0 0 0 1 8 saved_rows_62883 := by
  have hChildren : ∀ e, e∈[(6,1,0),(6,1,1)] →
      PrefixTransitionCover [10,7,3,9,10,4,0,17,16] [6] 0 0
        (fun result => result∈saved_rows_62883) e := by
    intro e hEdge
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge
    rcases hEdge with rfl | rfl
    · intro child hChild
      have hMember : child∈saved_rows_62875 := saved_node_62875 child hChild
      have hLift : ((saved_rows_62875).map (prependEndpoint 6)).all
          (fun result => decide (result∈saved_rows_62883))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 6 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
    · intro child hChild
      have hMember : child∈saved_rows_62882 := saved_node_62882 child hChild
      have hLift : ((saved_rows_62882).map (prependEndpoint 6)).all
          (fun result => decide (result∈saved_rows_62883))=true := by decide +kernel
      exact of_decide_eq_true ((List.all_eq_true.mp hLift) (prependEndpoint 6 child)
        (List.mem_map.mpr ⟨child,hMember,rfl⟩))
  intro result hResult
  exact prefix_cons_cover_of_edges 11 [10,7,3,9,10,4,0,17,16] [6] 0 0 0 1 8
    [(6,1,0),(6,1,1)] (fun result => result∈saved_rows_62883)
    UniformCapLeftTailDynamics.PhaseThirteenB663Cells.cell_059 hChildren result hResult

def savedB : List Nat := [10,7,3,9,10,4,0,17,16]

def savedTarget : List Nat := 11::savedB

def savedTwoRows : List EndpointRow := [([2,3,0,11,3,1,15,4,3,9],1,0),([2,3,0,11,3,1,15,4,3,14],1,0),([2,3,0,11,3,1,15,9,3,4],1,0),([2,3,0,11,3,1,15,9,3,9],0,0),([2,3,0,11,3,1,15,9,3,9],0,1),([2,3,0,11,3,6,5,4,13,14],0,0),([2,3,0,11,3,6,5,4,13,18],1,0),([2,3,0,11,3,6,5,4,13,18],1,1),([2,3,0,11,7,11,14,14,3,4],1,0),([2,3,0,11,7,11,14,14,3,9],0,0),([2,3,0,11,7,11,14,14,3,9],0,1),([2,3,0,11,7,16,4,9,13,14],0,0),([2,3,0,11,7,16,4,9,13,18],1,0),([2,3,0,11,7,16,4,9,13,18],1,1),([2,3,0,11,7,16,4,14,13,4],0,0),([2,3,0,11,7,16,4,14,13,9],0,0),([2,3,0,11,7,16,4,14,13,8],1,0),([2,3,0,11,7,16,4,14,13,8],1,1),([2,3,0,15,13,1,5,4,13,14],0,0),([2,3,0,15,13,1,5,4,13,18],1,0),([2,3,0,15,13,1,5,4,13,18],1,1),([2,3,0,15,13,5,15,4,3,9],1,0),([2,3,0,15,13,5,15,4,3,14],1,0),([2,3,0,15,13,5,15,9,3,4],1,0),([2,3,0,15,13,5,15,9,3,9],0,0),([2,3,0,15,13,5,15,9,3,9],0,1),([2,3,0,15,17,11,4,9,13,14],0,0),([2,3,0,15,17,11,4,9,13,18],1,0),([2,3,0,15,17,11,4,9,13,18],1,1),([2,3,0,15,17,11,4,14,13,4],0,0),([2,3,0,15,17,11,4,14,13,9],0,0),([2,3,0,15,17,11,4,14,13,8],1,0),([2,3,0,15,17,11,4,14,13,8],1,1),([2,3,0,15,17,15,14,14,3,4],1,0),([2,3,0,15,17,15,14,14,3,9],0,0),([2,3,0,15,17,15,14,14,3,9],0,1),([2,3,5,1,3,11,14,14,3,4],1,0),([2,3,5,1,3,11,14,14,3,9],0,0),([2,3,5,1,3,11,14,14,3,9],0,1),([2,3,5,1,3,16,4,9,13,14],0,0),([2,3,5,1,3,16,4,9,13,18],1,0),([2,3,5,1,3,16,4,9,13,18],1,1),([2,3,5,1,3,16,4,14,13,4],0,0),([2,3,5,1,3,16,4,14,13,9],0,0),([2,3,5,1,3,16,4,14,13,8],1,0),([2,3,5,1,3,16,4,14,13,8],1,1),([2,3,5,1,8,1,15,4,3,9],1,0),([2,3,5,1,8,1,15,4,3,14],1,0),([2,3,5,1,8,1,15,9,3,4],1,0),([2,3,5,1,8,1,15,9,3,9],0,0),([2,3,5,1,8,1,15,9,3,9],0,1),([2,3,5,1,8,6,5,4,13,14],0,0),([2,3,5,1,8,6,5,4,13,18],1,0),([2,3,5,1,8,6,5,4,13,18],1,1),([2,3,5,5,13,11,4,9,13,14],0,0),([2,3,5,5,13,11,4,9,13,18],1,0),([2,3,5,5,13,11,4,9,13,18],1,1),([2,3,5,5,13,11,4,14,13,4],0,0),([2,3,5,5,13,11,4,14,13,9],0,0),([2,3,5,5,13,11,4,14,13,8],1,0),([2,3,5,5,13,11,4,14,13,8],1,1),([2,3,5,5,13,15,14,14,3,4],1,0),([2,3,5,5,13,15,14,14,3,9],0,0),([2,3,5,5,13,15,14,14,3,9],0,1),([2,3,5,5,18,1,5,4,13,14],0,0),([2,3,5,5,18,1,5,4,13,18],1,0),([2,3,5,5,18,1,5,4,13,18],1,1),([2,3,5,5,18,5,15,4,3,9],1,0),([2,3,5,5,18,5,15,4,3,14],1,0),([2,3,5,5,18,5,15,9,3,4],1,0),([2,3,5,5,18,5,15,9,3,9],0,0),([2,3,5,5,18,5,15,9,3,9],0,1),([2,7,10,10,13,1,5,4,13,14],0,0),([2,7,10,10,13,1,5,4,13,18],1,0),([2,7,10,10,13,1,5,4,13,18],1,1),([2,7,10,10,13,5,15,4,3,9],1,0),([2,7,10,10,13,5,15,4,3,14],1,0),([2,7,10,10,13,5,15,9,3,4],1,0),([2,7,10,10,13,5,15,9,3,9],0,0),([2,7,10,10,13,5,15,9,3,9],0,1),([2,7,10,10,17,11,4,9,13,14],0,0),([2,7,10,10,17,11,4,9,13,18],1,0),([2,7,10,10,17,11,4,9,13,18],1,1),([2,7,10,10,17,11,4,14,13,4],0,0),([2,7,10,10,17,11,4,14,13,9],0,0),([2,7,10,10,17,11,4,14,13,8],1,0),([2,7,10,10,17,11,4,14,13,8],1,1),([2,7,10,10,17,15,14,14,3,4],1,0),([2,7,10,10,17,15,14,14,3,9],0,0),([2,7,10,10,17,15,14,14,3,9],0,1),([2,7,10,15,3,1,15,4,3,9],1,0),([2,7,10,15,3,1,15,4,3,14],1,0),([2,7,10,15,3,1,15,9,3,4],1,0),([2,7,10,15,3,1,15,9,3,9],0,0),([2,7,10,15,3,1,15,9,3,9],0,1),([2,7,10,15,3,6,5,4,13,14],0,0),([2,7,10,15,3,6,5,4,13,18],1,0),([2,7,10,15,3,6,5,4,13,18],1,1),([2,7,10,15,7,11,14,14,3,4],1,0),([2,7,10,15,7,11,14,14,3,9],0,0),([2,7,10,15,7,11,14,14,3,9],0,1),([2,7,10,15,7,16,4,9,13,14],0,0),([2,7,10,15,7,16,4,9,13,18],1,0),([2,7,10,15,7,16,4,9,13,18],1,1),([2,7,10,15,7,16,4,14,13,4],0,0),([2,7,10,15,7,16,4,14,13,9],0,0),([2,7,10,15,7,16,4,14,13,8],1,0),([2,7,10,15,7,16,4,14,13,8],1,1),([2,7,15,0,13,11,4,9,13,14],0,0),([2,7,15,0,13,11,4,9,13,18],1,0),([2,7,15,0,13,11,4,9,13,18],1,1),([2,7,15,0,13,11,4,14,13,4],0,0),([2,7,15,0,13,11,4,14,13,9],0,0),([2,7,15,0,13,11,4,14,13,8],1,0),([2,7,15,0,13,11,4,14,13,8],1,1),([2,7,15,0,13,15,14,14,3,4],1,0),([2,7,15,0,13,15,14,14,3,9],0,0),([2,7,15,0,13,15,14,14,3,9],0,1),([2,7,15,0,18,1,5,4,13,14],0,0),([2,7,15,0,18,1,5,4,13,18],1,0),([2,7,15,0,18,1,5,4,13,18],1,1),([2,7,15,0,18,5,15,4,3,9],1,0),([2,7,15,0,18,5,15,4,3,14],1,0),([2,7,15,0,18,5,15,9,3,4],1,0),([2,7,15,0,18,5,15,9,3,9],0,0),([2,7,15,0,18,5,15,9,3,9],0,1),([2,7,15,5,3,11,14,14,3,4],1,0),([2,7,15,5,3,11,14,14,3,9],0,0),([2,7,15,5,3,11,14,14,3,9],0,1),([2,7,15,5,3,16,4,9,13,14],0,0),([2,7,15,5,3,16,4,9,13,18],1,0),([2,7,15,5,3,16,4,9,13,18],1,1),([2,7,15,5,3,16,4,14,13,4],0,0),([2,7,15,5,3,16,4,14,13,9],0,0),([2,7,15,5,3,16,4,14,13,8],1,0),([2,7,15,5,3,16,4,14,13,8],1,1),([2,7,15,5,8,1,15,4,3,9],1,0),([2,7,15,5,8,1,15,4,3,14],1,0),([2,7,15,5,8,1,15,9,3,4],1,0),([2,7,15,5,8,1,15,9,3,9],0,0),([2,7,15,5,8,1,15,9,3,9],0,1),([2,7,15,5,8,6,5,4,13,14],0,0),([2,7,15,5,8,6,5,4,13,18],1,0),([2,7,15,5,8,6,5,4,13,18],1,1)]

def savedSixRows : List EndpointRow := [([6,13,0,1,3,11,14,14,3,4],1,0),([6,13,0,1,3,11,14,14,3,9],0,0),([6,13,0,1,3,11,14,14,3,9],0,1),([6,13,0,1,3,16,4,9,13,14],0,0),([6,13,0,1,3,16,4,9,13,18],1,0),([6,13,0,1,3,16,4,9,13,18],1,1),([6,13,0,1,3,16,4,14,13,4],0,0),([6,13,0,1,3,16,4,14,13,9],0,0),([6,13,0,1,3,16,4,14,13,8],1,0),([6,13,0,1,3,16,4,14,13,8],1,1),([6,13,0,1,8,1,15,4,3,9],1,0),([6,13,0,1,8,1,15,4,3,14],1,0),([6,13,0,1,8,1,15,9,3,4],1,0),([6,13,0,1,8,1,15,9,3,9],0,0),([6,13,0,1,8,1,15,9,3,9],0,1),([6,13,0,1,8,6,5,4,13,14],0,0),([6,13,0,1,8,6,5,4,13,18],1,0),([6,13,0,1,8,6,5,4,13,18],1,1),([6,13,0,5,13,11,4,9,13,14],0,0),([6,13,0,5,13,11,4,9,13,18],1,0),([6,13,0,5,13,11,4,9,13,18],1,1),([6,13,0,5,13,11,4,14,13,4],0,0),([6,13,0,5,13,11,4,14,13,9],0,0),([6,13,0,5,13,11,4,14,13,8],1,0),([6,13,0,5,13,11,4,14,13,8],1,1),([6,13,0,5,13,15,14,14,3,4],1,0),([6,13,0,5,13,15,14,14,3,9],0,0),([6,13,0,5,13,15,14,14,3,9],0,1),([6,13,0,5,18,1,5,4,13,14],0,0),([6,13,0,5,18,1,5,4,13,18],1,0),([6,13,0,5,18,1,5,4,13,18],1,1),([6,13,0,5,18,5,15,4,3,9],1,0),([6,13,0,5,18,5,15,4,3,14],1,0),([6,13,0,5,18,5,15,9,3,4],1,0),([6,13,0,5,18,5,15,9,3,9],0,0),([6,13,0,5,18,5,15,9,3,9],0,1),([6,13,4,11,3,1,15,4,3,9],1,0),([6,13,4,11,3,1,15,4,3,14],1,0),([6,13,4,11,3,1,15,9,3,4],1,0),([6,13,4,11,3,1,15,9,3,9],0,0),([6,13,4,11,3,1,15,9,3,9],0,1),([6,13,4,11,3,6,5,4,13,14],0,0),([6,13,4,11,3,6,5,4,13,18],1,0),([6,13,4,11,3,6,5,4,13,18],1,1),([6,13,4,11,7,11,14,14,3,4],1,0),([6,13,4,11,7,11,14,14,3,9],0,0),([6,13,4,11,7,11,14,14,3,9],0,1),([6,13,4,11,7,16,4,9,13,14],0,0),([6,13,4,11,7,16,4,9,13,18],1,0),([6,13,4,11,7,16,4,9,13,18],1,1),([6,13,4,11,7,16,4,14,13,4],0,0),([6,13,4,11,7,16,4,14,13,9],0,0),([6,13,4,11,7,16,4,14,13,8],1,0),([6,13,4,11,7,16,4,14,13,8],1,1),([6,13,4,15,13,1,5,4,13,14],0,0),([6,13,4,15,13,1,5,4,13,18],1,0),([6,13,4,15,13,1,5,4,13,18],1,1),([6,13,4,15,13,5,15,4,3,9],1,0),([6,13,4,15,13,5,15,4,3,14],1,0),([6,13,4,15,13,5,15,9,3,4],1,0),([6,13,4,15,13,5,15,9,3,9],0,0),([6,13,4,15,13,5,15,9,3,9],0,1),([6,13,4,15,17,11,4,9,13,14],0,0),([6,13,4,15,17,11,4,9,13,18],1,0),([6,13,4,15,17,11,4,9,13,18],1,1),([6,13,4,15,17,11,4,14,13,4],0,0),([6,13,4,15,17,11,4,14,13,9],0,0),([6,13,4,15,17,11,4,14,13,8],1,0),([6,13,4,15,17,11,4,14,13,8],1,1),([6,13,4,15,17,15,14,14,3,4],1,0),([6,13,4,15,17,15,14,14,3,9],0,0),([6,13,4,15,17,15,14,14,3,9],0,1),([6,17,10,0,13,11,4,9,13,14],0,0),([6,17,10,0,13,11,4,9,13,18],1,0),([6,17,10,0,13,11,4,9,13,18],1,1),([6,17,10,0,13,11,4,14,13,4],0,0),([6,17,10,0,13,11,4,14,13,9],0,0),([6,17,10,0,13,11,4,14,13,8],1,0),([6,17,10,0,13,11,4,14,13,8],1,1),([6,17,10,0,13,15,14,14,3,4],1,0),([6,17,10,0,13,15,14,14,3,9],0,0),([6,17,10,0,13,15,14,14,3,9],0,1),([6,17,10,0,18,1,5,4,13,14],0,0),([6,17,10,0,18,1,5,4,13,18],1,0),([6,17,10,0,18,1,5,4,13,18],1,1),([6,17,10,0,18,5,15,4,3,9],1,0),([6,17,10,0,18,5,15,4,3,14],1,0),([6,17,10,0,18,5,15,9,3,4],1,0),([6,17,10,0,18,5,15,9,3,9],0,0),([6,17,10,0,18,5,15,9,3,9],0,1),([6,17,10,5,3,11,14,14,3,4],1,0),([6,17,10,5,3,11,14,14,3,9],0,0),([6,17,10,5,3,11,14,14,3,9],0,1),([6,17,10,5,3,16,4,9,13,14],0,0),([6,17,10,5,3,16,4,9,13,18],1,0),([6,17,10,5,3,16,4,9,13,18],1,1),([6,17,10,5,3,16,4,14,13,4],0,0),([6,17,10,5,3,16,4,14,13,9],0,0),([6,17,10,5,3,16,4,14,13,8],1,0),([6,17,10,5,3,16,4,14,13,8],1,1),([6,17,10,5,8,1,15,4,3,9],1,0),([6,17,10,5,8,1,15,4,3,14],1,0),([6,17,10,5,8,1,15,9,3,4],1,0),([6,17,10,5,8,1,15,9,3,9],0,0),([6,17,10,5,8,1,15,9,3,9],0,1),([6,17,10,5,8,6,5,4,13,14],0,0),([6,17,10,5,8,6,5,4,13,18],1,0),([6,17,10,5,8,6,5,4,13,18],1,1),([6,17,14,10,13,1,5,4,13,14],0,0),([6,17,14,10,13,1,5,4,13,18],1,0),([6,17,14,10,13,1,5,4,13,18],1,1),([6,17,14,10,13,5,15,4,3,9],1,0),([6,17,14,10,13,5,15,4,3,14],1,0),([6,17,14,10,13,5,15,9,3,4],1,0),([6,17,14,10,13,5,15,9,3,9],0,0),([6,17,14,10,13,5,15,9,3,9],0,1),([6,17,14,10,17,11,4,9,13,14],0,0),([6,17,14,10,17,11,4,9,13,18],1,0),([6,17,14,10,17,11,4,9,13,18],1,1),([6,17,14,10,17,11,4,14,13,4],0,0),([6,17,14,10,17,11,4,14,13,9],0,0),([6,17,14,10,17,11,4,14,13,8],1,0),([6,17,14,10,17,11,4,14,13,8],1,1),([6,17,14,10,17,15,14,14,3,4],1,0),([6,17,14,10,17,15,14,14,3,9],0,0),([6,17,14,10,17,15,14,14,3,9],0,1),([6,17,14,15,3,1,15,4,3,9],1,0),([6,17,14,15,3,1,15,4,3,14],1,0),([6,17,14,15,3,1,15,9,3,4],1,0),([6,17,14,15,3,1,15,9,3,9],0,0),([6,17,14,15,3,1,15,9,3,9],0,1),([6,17,14,15,3,6,5,4,13,14],0,0),([6,17,14,15,3,6,5,4,13,18],1,0),([6,17,14,15,3,6,5,4,13,18],1,1),([6,17,14,15,7,11,14,14,3,4],1,0),([6,17,14,15,7,11,14,14,3,9],0,0),([6,17,14,15,7,11,14,14,3,9],0,1),([6,17,14,15,7,16,4,9,13,14],0,0),([6,17,14,15,7,16,4,9,13,18],1,0),([6,17,14,15,7,16,4,9,13,18],1,1),([6,17,14,15,7,16,4,14,13,4],0,0),([6,17,14,15,7,16,4,14,13,9],0,0),([6,17,14,15,7,16,4,14,13,8],1,0),([6,17,14,15,7,16,4,14,13,8],1,1)]

def savedRawRows : List EndpointRow := savedTwoRows++savedSixRows

def savedOutputs : List EndpointRow := [([2,7,10,10,13,5,15,4,3,9],1,0),([2,7,10,10,13,5,15,4,3,14],1,0),([2,7,10,10,13,5,15,9,3,4],1,0),([2,7,10,10,13,5,15,9,3,9],0,0),([2,7,10,10,13,5,15,9,3,9],0,1)]

theorem saved_two_raw_coverage :
    ∀ result, result∈invWithPorts savedTarget [2] 0 0 7 → result∈savedTwoRows := by
  exact inv_with_ports_cover savedTarget [2] 0 0 7 (fun result => result∈savedTwoRows)
    (by intro result hResult; exact saved_node_62866 result hResult)
    (by
      intro result hResult
      have hEmpty : result∈([] : List EndpointRow) := saved_node_62867 result hResult
      exact False.elim (List.not_mem_nil hEmpty))

theorem saved_six_raw_coverage :
    ∀ result, result∈invWithPorts savedTarget [6] 0 0 7 → result∈savedSixRows := by
  exact inv_with_ports_cover savedTarget [6] 0 0 7 (fun result => result∈savedSixRows)
    (by
      intro result hResult
      have hEmpty : result∈([] : List EndpointRow) := saved_node_62868 result hResult
      exact False.elim (List.not_mem_nil hEmpty))
    (by intro result hResult; exact saved_node_62883 result hResult)

theorem saved_raw_coverage (result : EndpointRow)
    (hResult : result∈invWithPorts savedTarget [2] 0 0 7 ++
      invWithPorts savedTarget [6] 0 0 7) : result∈savedRawRows := by
  rcases List.mem_append.mp hResult with hTwo | hSix
  · exact List.mem_append.mpr (Or.inl (saved_two_raw_coverage result hTwo))
  · exact List.mem_append.mpr (Or.inr (saved_six_raw_coverage result hSix))

theorem saved_terminal_filter :
    savedRawRows.filter (fun result => terminal16ExactPrefixPossible result.1 2 result.2.1)=savedOutputs := by
  decide +kernel

theorem saved_query663_coverage (result : EndpointRow)
    (hResult : result∈invWithPorts savedTarget [2] 0 0 7 ++
      invWithPorts savedTarget [6] 0 0 7)
    (hTerminal : terminal16ExactPrefixPossible result.1 2 result.2.1=true) :
    result∈savedOutputs := by
  have hFiltered : result∈savedRawRows.filter
      (fun entry => terminal16ExactPrefixPossible entry.1 2 entry.2.1) :=
    List.mem_filter.mpr ⟨saved_raw_coverage result hResult,hTerminal⟩
  rw [saved_terminal_filter] at hFiltered
  exact hFiltered


#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_828
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_829
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_834
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_835
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_839
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_841
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_842
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_846
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_847
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_859
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_4186
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_4187
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_4193
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_4194
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_4201
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_4202
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_4208
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_4209
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62787
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62788
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62796
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62812
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62784
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62785
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62789
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62790
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62793
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62794
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62797
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62798
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62802
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62803
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62805
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62806
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62809
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62810
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62813
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62814
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62786
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62791
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62795
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62799
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62804
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62807
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62811
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62815
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62819
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62820
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62822
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62823
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62826
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62827
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62829
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62830
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62792
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62800
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62808
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62816
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62821
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62824
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62828
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62831
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62835
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62836
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62838
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62839
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62842
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62843
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62845
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62846
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62801
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62817
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62825
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62832
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62837
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62840
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62844
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62847
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62851
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62852
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62854
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62855
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62858
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62859
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62861
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62862
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62818
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62833
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62841
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62848
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62853
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62856
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62860
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62863
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62869
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62870
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62872
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62873
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62876
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62877
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62879
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62880
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62834
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62849
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62857
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62864
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62871
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62874
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62878
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62881
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62850
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62865
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62875
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62882
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62866
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62867
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62868
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_node_62883
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_two_raw_coverage
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_six_raw_coverage
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_raw_coverage
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_terminal_filter
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery663Coverage.saved_query663_coverage
end PhaseThirteenQuery663Coverage
end UniformCapLeftTailDynamics
