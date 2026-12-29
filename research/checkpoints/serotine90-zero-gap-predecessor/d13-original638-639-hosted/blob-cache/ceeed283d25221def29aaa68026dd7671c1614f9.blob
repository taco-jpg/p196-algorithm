import P196.UniformSixRelaxationProbe.StationaryGraphCertificateCore

/-! Semantics of the exact finite-row arithmetic used by the saved-graph
certificate. Original stationary steps map to complete computed adjacency
rows. No recurrent-core membership or physical-path lift is assumed. -/
namespace UniformSixRelaxationProbe.StationaryGraphCertificate

open StationaryTripleCycle StationaryTripleProjection

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem wChoices_mem_iff (p : Phase) (s : Vertex) (w : Nat) :
    w∈wChoices p s ↔
      (if p.val%2=0 then ∃ d : Fin 10, w=(s.w+s.b)%10+d.val
       else w=oddW p s) := by
  by_cases he : p.val%2=0
  · simp only [wChoices,if_pos he,List.mem_map,List.mem_range]
    constructor
    · rintro ⟨d,hd,hw⟩
      exact ⟨⟨d,hd⟩,hw.symm⟩
    · rintro ⟨d,hd⟩
      exact ⟨d.val,d.isLt,hd.symm⟩
  · simp only [wChoices,if_neg he,List.mem_singleton]

theorem candidates_mem_iff (p : Phase) (s t : Vertex) :
    t∈candidates p s ↔ t.w∈wChoices p s ∧
      t.z=StationaryTripleProjection.nextZ p s ∧
      t.x=StationaryTripleProjection.nextX p s ∧ t.b≤1 := by
  constructor
  · intro h
    simp only [candidates,List.mem_flatMap,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at h
    rcases h with ⟨w,hw,ht|ht⟩
    · subst t
      exact ⟨hw,rfl,rfl,by change 0≤1; decide⟩
    · subst t
      exact ⟨hw,rfl,rfl,by change 1≤1; decide⟩
  · rintro ⟨hw,hz,hx,hb⟩
    apply List.mem_flatMap.mpr
    refine ⟨t.w,hw,?_⟩
    simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false]
    have hb' : t.b=0 ∨ t.b=1 := by omega
    rcases hb' with hb'|hb'
    · left
      cases t
      simp_all
    · right
      cases t
      simp_all

theorem edge_iff_candidates (p : Phase) (s t : Vertex) :
    Edge p s t ↔ ValidNode p s ∧ ValidNode (next p) t ∧ t∈candidates p s := by
  constructor
  · rintro ⟨hs,ht,hz,hx,hw⟩
    exact ⟨hs,ht,(candidates_mem_iff p s t).mpr
      ⟨(wChoices_mem_iff p s t.w).mpr hw,hz,hx,ht.2.2.2.1⟩⟩
  · rintro ⟨hs,ht,hc⟩
    obtain ⟨hw,hz,hx,_⟩ := (candidates_mem_iff p s t).mp hc
    exact ⟨hs,ht,hz,hx,(wChoices_mem_iff p s t.w).mp hw⟩

theorem edge_successor (p : Phase) (s t : Vertex) (h : Edge p s t) :
    encode (next p) t∈successors p s := by
  have ht := h.2.1
  have hc := ((edge_iff_candidates p s t).mp h).2.2
  apply List.mem_map.mpr
  exact ⟨t,List.mem_filter.mpr ⟨hc,by simpa using ht⟩,rfl⟩

theorem successor_edge_iff (p : Phase) (s t : Vertex)
    (hs : ValidNode p s) (ht : Bounded t) :
    encode (next p) t∈successors p s ↔ Edge p s t := by
  constructor
  · intro h
    obtain ⟨u,hu,he⟩ := List.mem_map.mp h
    have hc := List.mem_filter.mp hu
    have hv : ValidNode (next p) u := by simpa using hc.2
    have hut : u=t := encode_injective (next p) u t
      (valid_bounded (next p) u hv) ht he
    subst u
    exact (edge_iff_candidates p s t).mpr ⟨hs,hv,hc.1⟩
  · exact edge_successor p s t

theorem computedRow_encode (p : Phase) (s : Vertex) (h : ValidNode p s) :
    computedRow (encode p s)=some (successors p s) := by
  unfold computedRow
  rw [phaseOf_encode p s (valid_bounded p s h),
    vertexOf_encode p s (valid_bounded p s h)]
  exact if_pos h

theorem edge_computedRow (p : Phase) (s t : Vertex) (h : Edge p s t) :
    computedRow (encode p s)=some (successors p s) ∧
    encode (next p) t∈successors p s :=
  ⟨computedRow_encode p s h.1,edge_successor p s t h⟩

/-- The actual original source and target, with their own joint fourth
coefficient/inlet witnesses, enter the full computed adjacency row. -/
theorem original_step_computedRow (p : Phase) (a b : Row) (h : Step p a b) :
    computedRow (encode p (project a))=some (successors p (project a)) ∧
    encode (next p) (project b)∈successors p (project a) :=
  edge_computedRow p (project a) (project b) (step_project p a b h)

theorem original_step_encoded_bounds (p : Phase) (a b : Row) (h : Step p a b) :
    encode p (project a)<82308 ∧ encode (next p) (project b)<82308 :=
  ⟨encode_lt p (project a) (valid_bounded p _ (valid_project p a h.1)),
   encode_lt (next p) (project b)
     (valid_bounded (next p) _ (valid_project (next p) b h.2.1))⟩

#print axioms wChoices_mem_iff
#print axioms candidates_mem_iff
#print axioms edge_iff_candidates
#print axioms edge_successor
#print axioms successor_edge_iff
#print axioms computedRow_encode
#print axioms edge_computedRow
#print axioms original_step_computedRow
#print axioms original_step_encoded_bounds

end UniformSixRelaxationProbe.StationaryGraphCertificate
