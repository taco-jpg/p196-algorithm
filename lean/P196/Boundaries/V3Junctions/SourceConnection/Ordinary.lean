import P196.Boundaries.V3Junctions.SourceConnection.OuterHeadControl
import P196.Boundaries.V3Junctions.MovingRecharge.Ordinary

/-! Ordinary decimal meaning of the complete source-attainment/refill block.
The existing MovingWall checker and soundness theorem supply the decimal
steps. Four nonpalindromic sources do not establish an infinite orbit. -/
namespace V3SourceConnection.Ordinary
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NineRefill V3RefillFibre
open V3ComplementBuffer.Transport V3ComplementBuffer.Buffer
open V3RefillFibre.BufferedPair V3SourceConnection.WeakRefill
open V3SourceConnection.Integration V3MovingRecharge.Ordinary
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def number (t : Nat) (J : List Nat) (a k : Nat) : Nat :=
  val 10 (mwtm (B t) (U t) J (V t) (C t) a k)

private theorem append_bound (P Q : List Nat)
    (hP : ∀ v ∈ P, v≤18) (hQ : ∀ v ∈ Q, v≤18) :
    ∀ v ∈ P++Q, v≤18 := by
  intro v hv
  rcases List.mem_append.mp hv with hv | hv
  · exact hP v hv
  · exact hQ v hv

private theorem dual_bound (R : List Nat) : ∀ v ∈ dual R, v≤18 := by
  intro v hv
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hv
  omega

private theorem junction_bounds (q : Nat) (m : RefillGauge) :
    (∀ v ∈ startState 4 q m [2], v≤18) ∧
    (∀ v ∈ cutState 4 q [2], v≤18) ∧
    (∀ v ∈ attainedState 4 q [2], v≤18) ∧
    (∀ v ∈ refillState 4 q [2], v≤18) := by
  have hP0 : ∀ v ∈ [2]++buffer 4, v≤18 := by decide +kernel
  have hP1 : ∀ v ∈ secondPrefix 4 [2]++dual Cuts.shortMiddle, v≤18 := by decide +kernel
  have hP2 : ∀ v ∈ returnedPrefix 4 [2]++dual attained, v≤18 := by decide +kernel
  have hP3 : ∀ v ∈ (weakMiddle 6 (balancedPrefix 4 [2])++buffer 7)++
      dual (nineEntryTarget 5), v≤18 := by decide +kernel
  refine ⟨?_,?_,?_,?_⟩
  · exact V3MovingRecharge.word_bound _ _ _
      (append_bound _ _ hP0 (dual_bound _)) (producer_bounded m)
  · exact V3MovingRecharge.word_bound _ _ _ hP1 (by decide +kernel)
  · exact V3MovingRecharge.word_bound _ _ _ hP2 (by decide +kernel)
  · exact V3MovingRecharge.word_bound _ _ _ hP3 (by decide +kernel)

/-- All four actual original MovingWall checks, with their exact inner
cuts. Every binary producer gauge and every neutral parameter is allowed. -/
theorem concrete_edges (q : Nat) (m : RefillGauge) :
    mwedgeOK 10 (trimEdge 4 2 (startState 4 q m [2]) (cutState 4 q [2]))=true ∧
    mwedgeOK 10 (trimEdge 5 0 (cutState 4 q [2]) (attainedState 4 q [2]))=true ∧
    mwedgeOK 10 (trimEdge 6 2 (attainedState 4 q [2]) (refillState 4 q [2]))=true ∧
    mwedgeOK 10 (trimEdge 7 1 (refillState 4 q [2]) (finishState 4 q [2]))=true := by
  have h := OuterHeadControl.concrete_prefix_block q m
  have hb := junction_bounds q m
  refine ⟨?_,?_,?_,?_⟩
  · exact (trim_edge_iff_junction 4 2 _ _ hb.1).2 h.1
  · apply (trim_edge_iff_junction 5 0 _ _ hb.2.1).2
    simpa only [rp_zero,List.append_nil] using h.2.1
  · exact (trim_edge_iff_junction 6 2 _ _ hb.2.2.1).2 h.2.2.1
  · apply (trim_edge_iff_junction 7 1 _ _ hb.2.2.2).2
    simpa only [rp_succ,rp_zero,List.append_nil] using h.2.2.2

/-- Four genuine ordinary decimal reverse-and-add steps. The outer count
is fixed and the inner count changes k,k+1,k,k+2,k+2. The neutral reserve
decreases by2, and this theorem supplies no returning producer. -/
theorem ordinary_block (a k q : Nat) (m : RefillGauge)
    (ha : 2≤a) (hk : 2≤k) :
    ¬ IsPal 10 (number 4 (startState 4 q m [2]) a k) ∧
    ¬ IsPal 10 (number 5 (cutState 4 q [2]) a (k+1)) ∧
    ¬ IsPal 10 (number 6 (attainedState 4 q [2]) a k) ∧
    ¬ IsPal 10 (number 7 (refillState 4 q [2]) a (k+2)) ∧
    step 10 (step 10 (step 10 (step 10 (number 4 (startState 4 q m [2]) a k))))=
      number 8 (finishState 4 q [2]) a (k+2) := by
  have he := concrete_edges q m
  have h0 := mwedge_step he.1 a k ha hk
  have h1 := mwedge_step he.2.1 a (k+1) ha (by omega)
  have h2 := mwedge_step he.2.2.1 a k ha hk
  have h3 := mwedge_step he.2.2.2 a (k+2) ha (by omega)
  have pc4 : pC 4=1 := by decide +kernel
  have pc5 : pC 5=1 := by decide +kernel
  have pc6 : pC 6=2 := by decide +kernel
  have pc7 : pC 7=1 := by decide +kernel
  have aa : a+1+1-2=a := by omega
  have kk0 : k+2+1-2=k+1 := by omega
  have kk1 : (k+1)+0+1-2=k := by omega
  have kk2 : k+2+2-2=k+2 := by omega
  have kk3 : (k+2)+1+1-2=k+2 := by omega
  simp only [trimEdge,edge,Nat.reduceAdd,pc4,pc5,pc6,pc7,aa,kk0,kk1,kk2,kk3] at h0 h1 h2 h3
  refine ⟨h0.1,h1.1,h2.1,h3.1,?_⟩
  unfold number
  rw [h0.2,h1.2,h2.2,h3.2]

#print axioms concrete_edges
#print axioms ordinary_block
end V3SourceConnection.Ordinary
