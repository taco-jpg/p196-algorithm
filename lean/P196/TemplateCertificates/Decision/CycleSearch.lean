import P196.TemplateCertificates.ClosedWalkBound.Counts

/-! Executable finite cycle search. The vertex-count cutoff is proved
from actual directed paths, including self-loops and parallel labels. -/

namespace PaperTemplateDecision

open P196.PaperAdjacentTransferCounts

def endpointRelation {V E : Type} (G : FiniteGraph V E) (s t : V) : Prop :=
  ∃ e, e∈G.edges ∧ G.source e=s ∧ G.target e=t

theorem chain_endpoint_path {V E : Type} [DecidableEq V] (G : FiniteGraph V E)
    (s t : V) (es : List E) (h : G.Chain s t es) :
    PaperFiniteArithmetic.Chain (endpointRelation G) s (es.map G.target) t := by
  induction es generalizing s with
  | nil => exact h
  | cons e es ih => exact ⟨⟨e,h.1,h.2.1,rfl⟩,ih _ h.2.2⟩

theorem endpoint_path_chain {V E : Type} [DecidableEq V] (G : FiniteGraph V E)
    (s t : V) (vs : List V) (h : PaperFiniteArithmetic.Chain (endpointRelation G) s vs t) :
    ∃ es : List E, G.Chain s t es ∧ es.length=vs.length := by
  induction vs generalizing s with
  | nil => exact ⟨[],h,rfl⟩
  | cons v vs ih =>
    obtain ⟨e,he,hes,het⟩ := h.1
    obtain ⟨es,hc,hl⟩ := ih v h.2
    refine ⟨e::es,⟨he,hes,?_⟩,by simp only [List.length_cons,hl]⟩
    rwa [het]

theorem closed_start_vertex {V E : Type} [DecidableEq V] (G : FiniteGraph V E)
    (s : V) (es : List E) (h : G.Chain s s es) (hne : es≠[]) : s∈G.vertices := by
  cases es with
  | nil => exact False.elim (hne rfl)
  | cons e es =>
    have hh := (G.edge_vertices e h.1).1
    rwa [h.2.1] at hh

theorem vertex_bounded_cycle {V E : Type} [DecidableEq V] (G : FiniteGraph V E)
    (s : V) (es : List E) (h : G.Chain s s es) (hne : es≠[]) :
    ∃ out : List E, G.Chain s s out ∧ 0<out.length ∧ out.length≤G.vertices.length := by
  cases es with
  | nil => exact False.elim (hne rfl)
  | cons e es =>
    have hp := chain_endpoint_path G (G.target e) s es h.2.2
    have hvs : G.target e::es.map G.target⊆G.vertices := by
      intro v hv
      rcases List.mem_cons.mp hv with he | ht
      · exact he ▸ (G.edge_vertices e h.1).2
      · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
        exact (G.edge_vertices a (PaperClosedWalkBound.chain_edges G _ _ _ h.2.2 ha)).2
    obtain ⟨vs,hpath,_,hlen⟩ := PaperFiniteArithmetic.finite_path_bound G.vertices hp hvs
    obtain ⟨tail,htail,htlen⟩ := endpoint_path_chain G (G.target e) s vs hpath
    exact ⟨e::tail,⟨h.1,h.2.1,htail⟩,by simp,by simp only [List.length_cons]; omega⟩

def cycleSearch {V E : Type} [DecidableEq V] (G : FiniteGraph V E) : Bool :=
  (List.range G.vertices.length).any (fun j => (G.closedWalks (j+1)).any (fun _ => true))

theorem cycleSearch_iff {V E : Type} [DecidableEq V] (G : FiniteGraph V E) :
    cycleSearch G=true ↔ ∃ s es, G.Chain s s es ∧ es≠[] := by
  constructor
  · intro h
    obtain ⟨j,hj,hh⟩ := List.any_eq_true.mp h
    obtain ⟨⟨s,es⟩,hm,_⟩ := List.any_eq_true.mp hh
    obtain ⟨_,hlen,hchain⟩ := (G.mem_closedWalks (j+1) s es).mp hm
    refine ⟨s,es,hchain,?_⟩
    intro he
    simp only [he,List.length_nil] at hlen
    omega
  · rintro ⟨s,es,hchain,hne⟩
    have hs := closed_start_vertex G s es hchain hne
    obtain ⟨out,hout,hpos,hlen⟩ := vertex_bounded_cycle G s es hchain hne
    apply List.any_eq_true.mpr
    refine ⟨out.length-1,List.mem_range.mpr (by omega),?_⟩
    apply List.any_eq_true.mpr
    exact ⟨(s,out),(G.mem_closedWalks _ s out).mpr ⟨hs,by omega,hout⟩,rfl⟩

end PaperTemplateDecision
