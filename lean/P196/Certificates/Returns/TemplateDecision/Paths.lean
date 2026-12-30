import P196.Certificates.Returns.TemplateDecision.Augmented

/-! Exact reset-graph/short-walk equivalence. A reset starts a fresh
literal accumulated-weight path; every directed cycle contains a reset. -/

namespace PaperTemplateDecision

open Agent109 Agent109.Cert Agent110.Accounting PaperBoundedTemplateGraph PaperClosedWalkBound

def Represented (b : Nat) (s : State) (a : AugState) : Prop :=
  a.origin=s ∧ ∃ es : List Arc, (graph b).Chain s a.current es ∧ es.length=a.clock ∧
    sumOn es (arcWeight 0)=a.driftG ∧ sumOn es (arcWeight 1)=a.driftH

theorem represented_start (b : Nat) (s : State) : Represented b s (start s) :=
  ⟨rfl,[],rfl,rfl,rfl,rfl⟩

theorem represented_step (b : Nat) (s : State) (e : AugArc)
    (hr : Represented b s e.1) (he : e∈(augmentedGraph b).edges) :
    Represented b s (augTarget e) := by
  obtain ⟨ho,es,hc,hlen,hg,hh⟩ := hr
  have hed := ((mem_augEdges b e).mp he).2
  cases ht : e.2 with
  | none =>
    simpa only [augTarget,ht,ho] using represented_start b s
  | some a =>
    simp only [augTarget,ht]
    have ha : a∈edges b ∧ a.source=e.1.current ∧ e.1.clock<lengthBound b ∧ AugValid b (advance e.1 a) := by
      simpa only [AugEdgeOK,ht] using hed
    have hsingle : (graph b).Chain e.1.current a.dest [a] := ⟨ha.1,ha.2.1,rfl⟩
    refine ⟨ho,es++[a],Euler.chain_append (graph b) hc hsingle,?_,?_,?_⟩
    · simp only [List.length_append,List.length_singleton,hlen,augTarget,ht,advance]
    · simp only [sumOn_append,sumOn,Int.add_zero,hg,augTarget,ht,advance,arcWeight]
      simp
    · simp only [sumOn_append,sumOn,Int.add_zero,hh,augTarget,ht,advance,arcWeight]
      simp

theorem represented_path (b : Nat) (s : State) (a c : AugState) (es : List AugArc)
    (h : (augmentedGraph b).Chain a c es) (hr : Represented b s a) : Represented b s c := by
  induction es generalizing a with
  | nil => have he : a=c := h; exact he ▸ hr
  | cons e es ih =>
    have hs : e.1=a := h.2.1
    have hre : Represented b s e.1 := by rwa [hs]
    exact ih _ h.2.2 (represented_step b s e hre h.1)

theorem nonreset_clock_growth (b : Nat) (a c : AugState) (es : List AugArc)
    (h : (augmentedGraph b).Chain a c es) (hn : ∀ e, e∈es → e.2≠none) :
    c.clock=a.clock+es.length := by
  induction es generalizing a with
  | nil => have he : a=c := h; subst a; simp
  | cons e es ih =>
    have ht := ih _ h.2.2 (fun f hf => hn f (by simp [hf]))
    have he : e.2≠none := hn e (by simp)
    have hs : e.1=a := h.2.1
    have hclock : (augTarget e).clock=a.clock+1 := by
      cases hlabel : e.2 with
      | none => exact False.elim (he hlabel)
      | some f => simp only [augTarget,hlabel,advance,hs]
    change c.clock=(augTarget e).clock+es.length at ht
    rw [hclock] at ht
    simp only [List.length_cons]
    omega

theorem augmented_cycle_has_reset (b : Nat) (a : AugState) (es : List AugArc)
    (h : (augmentedGraph b).Chain a a es) (hne : es≠[]) :
    ∃ e, e∈es ∧ e.2=none := by
  classical
  apply Classical.byContradiction
  intro hno
  have hn : ∀ e, e∈es → e.2≠none := fun e he hz => hno ⟨e,he,hz⟩
  have hg := nonreset_clock_growth b a a es h hn
  have hp := List.length_pos_iff.mpr hne
  omega

theorem augmented_cycle_extract (b : Nat) (a : AugState) (es : List AugArc)
    (h : (augmentedGraph b).Chain a a es) (hne : es≠[]) :
    ∃ W : Walk, ClosedWalk b W ∧ W.P≤lengthBound b ∧
      0≤PaperBoundedTemplateGraph.totalG W ∧ 0≤PaperBoundedTemplateGraph.totalH W := by
  obtain ⟨e,he,hreset⟩ := augmented_cycle_has_reset b a es h hne
  obtain ⟨pre,post,_,hpre,heg,hpost⟩ := Euler.split_edge (augmentedGraph b) h he
  have hsource : AugValid b e.1 := ((mem_augEdges b e).mp heg).1
  have haccept : Accept e.1 := by
    have hh := ((mem_augEdges b e).mp heg).2
    simpa only [AugEdgeOK,hreset] using hh
  have ht : augTarget e=start e.1.origin := by simp only [augTarget,hreset]
  have hpath := Euler.chain_append (augmentedGraph b) hpost hpre
  change (augmentedGraph b).Chain (augTarget e) e.1 (post++pre) at hpath
  rw [ht] at hpath
  obtain ⟨_,out,hout,hlen,hg,hh⟩ := represented_path b e.1.origin
    (start e.1.origin) e.1 (post++pre) hpath (represented_start b e.1.origin)
  have hclosed : (graph b).Chain e.1.origin e.1.origin out := by rwa [haccept.1] at hout
  have hpos : 0<out.length := by have hp:=haccept.2.1; omega
  refine ⟨ofList out,ofList_closed b e.1.origin out hclosed (List.length_pos_iff.mp hpos),?_,?_,?_⟩
  · change out.length≤lengthBound b
    have hb:=hsource.2.2.1
    omega
  · rw [(ofList_totals out).1,hg]
    exact haccept.2.2.1
  · rw [(ofList_totals out).2,hh]
    exact haccept.2.2.2

def traceState (W : Walk) (i : Nat) : AugState :=
  ⟨W.states 0,W.states (i%W.P),i,
    sumPrefix (fun j => gainG (W.states j) (W.trims j)) i,
    sumPrefix (fun j => gainH (W.states j) (W.trims j)) i⟩

def originalArc (W : Walk) (i : Nat) : Arc :=
  ⟨W.states i,W.states ((i+1)%W.P),W.trims i⟩

theorem trace_zero (W : Walk) : traceState W 0=start (W.states 0) := by
  simp only [traceState,start,Nat.zero_mod,sumPrefix]

theorem trace_valid (b : Nat) (W : Walk) (hw : ClosedWalk b W)
    (hP : W.P≤lengthBound b) (i : Nat) (hi : i≤W.P) : AugValid b (traceState W i) := by
  have h0 := ((mem_edges b _).mp (hw.2 0 hw.1)).1
  have hn := ((mem_edges b _).mp (hw.2 (i%W.P) (Nat.mod_lt _ hw.1))).1
  have hp := walk_prefix_budget b W hw hP i hi
  refine ⟨(mem_states b _).mpr h0,(mem_states b _).mpr hn,?_,hp.1.1,hp.1.2,hp.2.1,hp.2.2⟩
  change i≤lengthBound b
  omega

theorem trace_advance (W : Walk) (i : Nat) :
    advance (traceState W i) (originalArc W i)=traceState W (i+1) := by
  simp only [advance,traceState,originalArc,sumPrefix]

theorem trace_edge (b : Nat) (W : Walk) (hw : ClosedWalk b W)
    (hP : W.P≤lengthBound b) (i : Nat) (hi : i<W.P) :
    (traceState W i,some (originalArc W i))∈(augmentedGraph b).edges := by
  apply (augmented_step_semantics b _ _).mpr
  refine ⟨trace_valid b W hw hP i (by omega),hw.2 i hi,?_,?_,?_⟩
  · simp only [originalArc,traceState,Nat.mod_eq_of_lt hi]
  · change i<lengthBound b
    omega
  · rw [trace_advance]
    exact trace_valid b W hw hP (i+1) (by omega)

theorem trace_chain (b : Nat) (W : Walk) (hw : ClosedWalk b W) (hP : W.P≤lengthBound b) :
    (augmentedGraph b).Chain (traceState W 0) (traceState W W.P)
      ((List.range W.P).map (fun i => (traceState W i,some (originalArc W i)))) := by
  apply indexed_chain
  intro i hi
  exact ⟨trace_edge b W hw hP i hi,rfl,trace_advance W i⟩

theorem trace_accept (W : Walk) (hP : 0<W.P)
    (hg : 0≤PaperBoundedTemplateGraph.totalG W) (hh : 0≤PaperBoundedTemplateGraph.totalH W) :
    Accept (traceState W W.P) := by
  refine ⟨by simp [traceState],?_,hg,hh⟩
  change 1≤W.P
  omega

theorem short_walk_augmented_cycle (b : Nat) (W : Walk) (hw : ClosedWalk b W)
    (hP : W.P≤lengthBound b) (hg : 0≤PaperBoundedTemplateGraph.totalG W)
    (hh : 0≤PaperBoundedTemplateGraph.totalH W) :
    ∃ a es, (augmentedGraph b).Chain a a es ∧ es≠[] := by
  let e : AugArc := (traceState W W.P,none)
  have he : e∈(augmentedGraph b).edges := (augmented_reset_semantics b _).mpr
    ⟨trace_valid b W hw hP W.P (Nat.le_refl _),trace_accept W hw.1 hg hh⟩
  have hsingle : (augmentedGraph b).Chain (traceState W W.P) (traceState W 0) [e] := by
    refine ⟨he,rfl,?_⟩
    change augTarget e=traceState W 0
    simp only [e,augTarget,traceState,start,Nat.zero_mod,sumPrefix]
  have hc := Euler.chain_append (augmentedGraph b) (trace_chain b W hw hP) hsingle
  refine ⟨traceState W 0,_,hc,?_⟩
  intro hz
  have hl := congrArg List.length hz
  simp only [List.length_append,List.length_singleton,List.length_nil] at hl
  omega

theorem augmented_cycle_iff_short_walk (b : Nat) :
    (∃ a es, (augmentedGraph b).Chain a a es ∧ es≠[]) ↔
    (∃ W : Walk, ClosedWalk b W ∧ W.P≤lengthBound b ∧
      0≤PaperBoundedTemplateGraph.totalG W ∧ 0≤PaperBoundedTemplateGraph.totalH W) := by
  constructor
  · rintro ⟨a,es,h,hne⟩
    exact augmented_cycle_extract b a es h hne
  · rintro ⟨W,hw,hP,hg,hh⟩
    exact short_walk_augmented_cycle b W hw hP hg hh

end PaperTemplateDecision
