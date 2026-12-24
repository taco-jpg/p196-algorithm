import P196.Boundaries.V3Junctions.ReturnContract.Coupled
import P196.Boundaries.V3Junctions.SourceConnection.Ordinary

/-! Ordinary decimal meaning of the exact actual-remainder predicate for
all bounded prefix remainders. Intermediate source bounds follow from the
complete original raw equations, not from a presumed returning domain. -/
namespace V3RefillDomain.Ordinary
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NineRefill V3RefillFibre
open V3ComplementBuffer.Transport V3ComplementBuffer.Buffer
open V3SourceConnection V3SourceConnection.Integration
open V3SourceConnection.Ordinary V3MovingRecharge.Ordinary
open V3ReturnContract.OuterPort V3ReturnContract.Coupled
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

private theorem digit_bound (D : List Nat) (c v : Nat)
    (hv : v ∈ (norm 10 D c).1) : v≤9 := by
  have h := norm_digit_lt 10 (by decide) D c v hv
  omega

private theorem raw_bound (t : Nat) (J : List Nat) :
    ∀ v ∈ mwNextJ 10 (B t) (U t) J (V t) (C t), v≤18 := by
  unfold mwNextJ
  apply Agent2Exterior.zip_digit_bound
  · intro v hv
    simp only [mwYU,mwMlo,mwDJ,mwXV1,List.mem_append] at hv
    rcases hv with hv | hv | hv <;> exact digit_bound _ _ _ hv
  · intro v hv
    simp only [List.mem_append,List.mem_reverse] at hv
    rcases hv with hv | hv | hv
    · exact digit_bound _ _ _ (List.mem_of_mem_take hv)
    · simp only [mwMhi,List.mem_append] at hv
      rcases hv with hv | hv <;> exact digit_bound _ _ _ hv
    · exact digit_bound _ _ _ (List.mem_of_mem_drop hv)

private theorem target_bound (t : Nat) (J K R : List Nat)
    (hs : mwNextJ 10 (B t) (U t) J (V t) (C t)=U (t+1)++(K++R)) :
    ∀ v ∈ K, v≤18 := by
  intro v hv
  apply raw_bound t J v
  rw [hs]
  exact List.mem_append_right _ (List.mem_append_left _ hv)

private theorem start_bound (q : Nat) (m : RefillGauge) (A : List Nat)
    (hA : ∀ v ∈ A, v≤18) : ∀ v ∈ startState 4 q m (source A), v≤18 := by
  apply V3MovingRecharge.word_bound
  · intro v hv
    simp only [source,List.mem_append,List.mem_cons] at hv
    rcases hv with ((rfl | hv) | hv) | hv
    · decide
    · exact hA _ hv
    · have hb : ∀ x ∈ buffer 4, x≤18 := by decide +kernel
      exact hb _ hv
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp hv
      omega
  · exact producer_bounded m

def acceptedEdges (q : Nat) (m : RefillGauge) (A : List Nat) : Prop :=
    mwedgeOK 10 (trimEdge 4 2 (startState 4 q m (source A)) (cutState 4 q (source A)))=true ∧
    mwedgeOK 10 (trimEdge 5 0 (cutState 4 q (source A)) (attainedState 4 q (source A)))=true ∧
    mwedgeOK 10 (trimEdge 6 2 (attainedState 4 q (source A)) (refillState 4 q (source A)))=true ∧
    mwedgeOK 10 (trimEdge 7 1 (refillState 4 q (source A)) (finishState 4 q (source A)))=true

/-- The full original checker accepts the symbolic four-edge block exactly
under the actual complete-remainder inequality. The bounded prefix A is
arbitrary; no concrete prefix enumeration is used. -/
theorem accepted_edges_iff (q : Nat) (m : RefillGauge) (A : List Nat)
    (hA : ∀ v ∈ A, v≤18) :
    acceptedEdges q m A ↔ firstCarry A+secondCarry A≤1 := by
  have hb0 := start_bound q m A hA
  constructor
  · intro he
    have h0 := (trim_edge_iff_junction 4 2 _ _ hb0).mp he.1
    have hb1 := target_bound 4 _ _ _ h0
    have h1 := (trim_edge_iff_junction 5 0 _ _ hb1).mp he.2.1
    have hb2 := target_bound 5 _ _ _ h1
    have h2 := (trim_edge_iff_junction 6 2 _ _ hb2).mp he.2.2.1
    have hb3 := target_bound 6 _ _ _ h2
    have h3 := (trim_edge_iff_junction 7 1 _ _ hb3).mp he.2.2.2
    apply (four_splices_iff_actual_remainders q m A hA).mp
    exact ⟨h0,by simpa only [rp_zero,List.append_nil] using h1,h2,
      by simpa only [rp_succ,rp_zero,List.append_nil] using h3⟩
  · intro hc
    have hs := (four_splices_iff_actual_remainders q m A hA).mpr hc
    have hb1 := target_bound 4 _ _ _ hs.1
    have hs1 : mwNextJ 10 (B 5) (U 5) (cutState 4 q (source A)) (V 5) (C 5)=
        U 6++(attainedState 4 q (source A)++[]) := by simpa using hs.2.1
    have hb2 := target_bound 5 _ _ _ hs1
    have hb3 := target_bound 6 _ _ _ hs.2.2.1
    refine ⟨(trim_edge_iff_junction 4 2 _ _ hb0).mpr hs.1,?_,
      (trim_edge_iff_junction 6 2 _ _ hb2).mpr hs.2.2.1,?_⟩
    · apply (trim_edge_iff_junction 5 0 _ _ hb1).mpr
      simpa only [rp_zero,List.append_nil] using hs.2.1
    · apply (trim_edge_iff_junction 7 1 _ _ hb3).mpr
      simpa only [rp_succ,rp_zero,List.append_nil] using hs.2.2.2

/-- Every bounded accepted prefix in the exact remainder domain gives the
ordinary decimal block. This is the physical interpretation of a local
acceptance domain, not an assertion that the domain returns or persists. -/
theorem ordinary_block_of_remainders (a k q : Nat) (m : RefillGauge)
    (A : List Nat) (ha : 2≤a) (hk : 2≤k) (hA : ∀ v ∈ A, v≤18)
    (hc : firstCarry A+secondCarry A≤1) :
    ¬ IsPal 10 (number 4 (startState 4 q m (source A)) a k) ∧
    ¬ IsPal 10 (number 5 (cutState 4 q (source A)) a (k+1)) ∧
    ¬ IsPal 10 (number 6 (attainedState 4 q (source A)) a k) ∧
    ¬ IsPal 10 (number 7 (refillState 4 q (source A)) a (k+2)) ∧
    step 10 (step 10 (step 10 (step 10 (number 4 (startState 4 q m (source A)) a k))))=
      number 8 (finishState 4 q (source A)) a (k+2) := by
  have he := (accepted_edges_iff q m A hA).mpr hc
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

#print axioms accepted_edges_iff
#print axioms ordinary_block_of_remainders
end V3RefillDomain.Ordinary
