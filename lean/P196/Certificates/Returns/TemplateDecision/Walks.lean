import P196.Certificates.Graphs.BoundedTemplateGraph.Main
import P196.Certificates.Graphs.ClosedWalkBound.Main

/-! Exact conversion between the original indexed template walks and
the labelled edge lists used by the proved closed-walk shortening theorem. -/

namespace PaperTemplateDecision

open Agent109 Agent109.Cert Agent110.Accounting
open PaperBoundedTemplateGraph PaperClosedWalkBound P196.PaperAdjacentTransferCounts

def graph (b : Nat) : FiniteGraph State Arc :=
  ⟨states b,edges b,Arc.source,Arc.dest,states_nodup b,edges_nodup b,edge_vertices b⟩

def gainBound (b : Nat) : Nat := 2*b+2
def lengthBound (b : Nat) : Nat := ((edgeBound b+1)*gainBound b)^(edgeBound b+1)
def budget (b : Nat) : Nat := gainBound b*lengthBound b

theorem lengthBound_source (b : Nat) :
    lengthBound b=PaperClosedWalkBound.walkBound (edgeBound b) (gainBound b) := by
  unfold lengthBound PaperClosedWalkBound.walkBound
  rw [Nat.max_eq_right (by unfold gainBound; omega : 1≤gainBound b)]

def arcWeight (i : Nat) (e : Arc) : Int :=
  if i=0 then gainG e.source e.trims else gainH e.source e.trims

theorem arc_weight_bound (b i : Nat) (e : Arc) (he : e∈(graph b).edges) :
    (arcWeight i e).natAbs≤gainBound b := by
  have hh := (mem_edges b e).mp he
  have hb := gain_absolute_bounds b e.source e.dest e.trims hh.1 hh.2.2.1
  unfold arcWeight
  split
  · exact hb.1
  · exact hb.2

theorem indexed_chain {V E : Type} [DecidableEq V] [DecidableEq E]
    (G : FiniteGraph V E) (v : Nat → V) (e : Nat → E) (n : Nat)
    (h : ∀ i, i<n → e i∈G.edges ∧ G.source (e i)=v i ∧ G.target (e i)=v (i+1)) :
    G.Chain (v 0) (v n) ((List.range n).map e) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ht := ih (fun i hi => h i (by omega))
    have hh := h n (by omega)
    have hc : G.Chain (v n) (v (n+1)) [e n] := hh
    have hs := Euler.chain_append G ht hc
    simpa only [List.range_succ,List.map_append,List.map_cons,List.map_nil] using hs

def toList (W : Walk) : List Arc :=
  (List.range W.P).map (fun i => ⟨W.states i,W.states ((i+1)%W.P),W.trims i⟩)

theorem toList_length (W : Walk) : (toList W).length=W.P := by
  simp only [toList,List.length_map,List.length_range]

theorem toList_chain (b : Nat) (W : Walk) (hw : ClosedWalk b W) :
    (graph b).Chain (W.states 0) (W.states 0) (toList W) := by
  have hh := indexed_chain (graph b) (fun i => W.states (i%W.P))
    (fun i => Arc.mk (W.states i) (W.states ((i+1)%W.P)) (W.trims i)) W.P (by
      intro i hi
      refine ⟨hw.2 i hi,?_,rfl⟩
      simp only [graph,Nat.mod_eq_of_lt hi])
  simpa only [Nat.zero_mod,Nat.mod_self] using hh

theorem sumPrefix_eq_sumOn_range (f : Nat → Int) (n : Nat) :
    sumPrefix f n=sumOn (List.range n) f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumPrefix,sumOn_range_succ,ih]

theorem toList_totals (W : Walk) :
    sumOn (toList W) (arcWeight 0)=PaperBoundedTemplateGraph.totalG W ∧
    sumOn (toList W) (arcWeight 1)=PaperBoundedTemplateGraph.totalH W := by
  constructor
  · simp only [toList,sumOn_map,arcWeight,if_pos rfl,ite_true,PaperBoundedTemplateGraph.totalG,
      sumPrefix_eq_sumOn_range]
  · simp only [toList,sumOn_map,arcWeight,if_neg (by decide : (1:Nat)≠0),
      PaperBoundedTemplateGraph.totalH,sumPrefix_eq_sumOn_range]

theorem chain_getD {V E : Type} [DecidableEq V] (G : FiniteGraph V E)
    (s t : V) (xs : List E) (d : E) (h : G.Chain s t xs) (i : Nat) (hi : i<xs.length) :
    xs.getD i d∈G.edges ∧ (i=0 → G.source (xs.getD i d)=s) ∧
      G.target (xs.getD i d)=if i+1<xs.length then G.source (xs.getD (i+1) d) else t := by
  induction xs generalizing s i with
  | nil => simp at hi
  | cons e es ih =>
    cases i with
    | zero =>
      refine ⟨h.1,fun _ => h.2.1,?_⟩
      cases es with
      | nil => simpa only [List.getD_cons_zero,List.length_cons,List.length_nil,
          Nat.lt_irrefl,if_false] using h.2.2
      | cons f fs =>
        simpa only [List.getD_cons_zero,List.getD_cons_succ,List.length_cons,
          Nat.zero_add,if_pos (by omega : 1<fs.length+1+1)] using h.2.2.2.1.symm
    | succ i =>
      have hi' : i<es.length := by simp only [List.length_cons] at hi; omega
      have ht := ih (G.target e) h.2.2 i hi'
      refine ⟨by simpa only [List.getD_cons_succ] using ht.1,
        (by intro he; omega),?_⟩
      simpa only [List.getD_cons_succ,List.length_cons,Nat.add_lt_add_iff_right]
        using ht.2.2

theorem closed_getD_next {V E : Type} [DecidableEq V] (G : FiniteGraph V E)
    (s : V) (xs : List E) (d : E) (h : G.Chain s s xs)
    (i : Nat) (hi : i<xs.length) :
    xs.getD i d∈G.edges ∧ G.target (xs.getD i d)=G.source (xs.getD ((i+1)%xs.length) d) := by
  have hh := chain_getD G s s xs d h i hi
  have hpos : 0<xs.length := by omega
  have hfirst := (chain_getD G s s xs d h 0 hpos).2.1 rfl
  refine ⟨hh.1,?_⟩
  by_cases hnext : i+1<xs.length
  · rw [Nat.mod_eq_of_lt hnext]
    simpa only [if_pos hnext] using hh.2.2
  · have he : i+1=xs.length := by omega
    rw [he,Nat.mod_self,hfirst]
    simpa only [if_neg hnext] using hh.2.2

def defaultArc : Arc :=
  ⟨⟨0,[],[],[]⟩,⟨0,[],[],[]⟩,⟨0,0,0,0⟩⟩

def ofList (xs : List Arc) : Walk :=
  ⟨xs.length,fun i => (xs.getD i defaultArc).source,fun i => (xs.getD i defaultArc).trims⟩

theorem ofList_closed (b : Nat) (s : State) (xs : List Arc)
    (h : (graph b).Chain s s xs) (hne : xs≠[]) : ClosedWalk b (ofList xs) := by
  refine ⟨List.length_pos_iff.mpr hne,?_⟩
  intro i hi
  have hh := closed_getD_next (graph b) s xs defaultArc h i hi
  have he : (xs.getD i defaultArc).dest=(xs.getD ((i+1)%xs.length) defaultArc).source := hh.2
  change Arc.mk (xs.getD i defaultArc).source
    (xs.getD ((i+1)%xs.length) defaultArc).source (xs.getD i defaultArc).trims∈edges b
  rw [←he]
  exact hh.1

theorem ofList_totals (xs : List Arc) :
    PaperBoundedTemplateGraph.totalG (ofList xs)=sumOn xs (arcWeight 0) ∧
    PaperBoundedTemplateGraph.totalH (ofList xs)=sumOn xs (arcWeight 1) := by
  constructor
  · unfold PaperBoundedTemplateGraph.totalG
    rw [sumPrefix_eq_sumOn_range]
    exact sumOn_index xs defaultArc (arcWeight 0)
  · unfold PaperBoundedTemplateGraph.totalH
    rw [sumPrefix_eq_sumOn_range]
    exact sumOn_index xs defaultArc (arcWeight 1)

theorem shorten_template_walk (b : Nat) (W : Walk) (hw : ClosedWalk b W)
    (hg : 0≤PaperBoundedTemplateGraph.totalG W) (hh : 0≤PaperBoundedTemplateGraph.totalH W) :
    ∃ U : Walk, ClosedWalk b U ∧ U.P≤lengthBound b ∧
      0≤PaperBoundedTemplateGraph.totalG U ∧ 0≤PaperBoundedTemplateGraph.totalH U := by
  have hne : toList W≠[] := by
    intro he
    have hl := toList_length W
    rw [he,List.length_nil] at hl
    have hp:=hw.1
    omega
  obtain ⟨xs,hxs,hpos,hlen,hweights⟩ := closed_walk_nonnegative_bound (graph b) arcWeight
    2 (edgeBound b) (gainBound b) (edges_length_bound b)
    (by intro i _ e he; exact arc_weight_bound b i e he)
    (W.states 0) (toList W) (toList_chain b W hw) hne (by
      intro i hi
      by_cases he : i=0
      · subst i; rw [(toList_totals W).1]; exact hg
      · have hi1 : i=1 := by omega
        subst i; rw [(toList_totals W).2]; exact hh)
  refine ⟨ofList xs,ofList_closed b (W.states 0) xs hxs (List.length_pos_iff.mp hpos),?_,?_,?_⟩
  · change xs.length≤lengthBound b
    rwa [lengthBound_source]
  · rw [(ofList_totals xs).1]
    exact hweights 0 (by decide)
  · rw [(ofList_totals xs).2]
    exact hweights 1 (by decide)

theorem bounded_acceptance_iff_short_walk (b : Nat) :
    (∃ cert : Certificate, check cert=true ∧ CappedCertificate b cert) ↔
    (∃ W : Walk, ClosedWalk b W ∧ W.P≤lengthBound b ∧
      0≤PaperBoundedTemplateGraph.totalG W ∧ 0≤PaperBoundedTemplateGraph.totalH W) := by
  rw [bounded_acceptance_iff_nonnegative_walk]
  constructor
  · rintro ⟨W,hw,hg,hh⟩
    exact shorten_template_walk b W hw hg hh
  · rintro ⟨W,hw,_,hg,hh⟩
    exact ⟨W,hw,hg,hh⟩

end PaperTemplateDecision
