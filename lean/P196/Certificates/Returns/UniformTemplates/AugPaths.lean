import P196.Certificates.Returns.UniformTemplates.Augmented

/-! Complete two-way correspondence between cycles of the finite reset
graph and short growing closed walks of the actual template graph. -/

namespace PaperUniformTemplates

open PaperClosedWalkBound Agent110.Accounting

def Represented {r : Nat} (B H D : Nat) (s : Template r) (a : AugState r) : Prop :=
  a.origin=s ∧ ∃ es : List (Edge r),(graph r B H D).Chain s a.current es ∧
    es.length=a.clock ∧ displacement es=a.drift

theorem represented_start {r : Nat} (B H D : Nat) (s : Template r) :
    Represented B H D s (start s) := ⟨rfl,[],rfl,rfl,rfl⟩

theorem represented_step {r : Nat} (B H D : Nat) (all : Bool) (s : Template r) (e : AugArc r)
    (hr : Represented B H D s e.1) (he : e∈(augmentedGraph r B H D all).edges) :
    Represented B H D s (augTarget e) := by
  obtain ⟨ho,es,hc,hlen,hd⟩:=hr
  have hed:=((mem_augEdges B H D all e).mp he).2
  cases ht : e.2 with
  | none => simpa only [augTarget,ht,ho] using represented_start B H D s
  | some a =>
    simp only [AugEdgeOK,ht] at hed
    simp only [augTarget,ht]
    have hsingle : (graph r B H D).Chain e.1.current a.2.1 [a] := ⟨hed.1,hed.2.1,rfl⟩
    refine ⟨ho,es++[a],Euler.chain_append (graph r B H D) hc hsingle,?_,?_⟩
    · simp only [List.length_append,List.length_singleton,hlen,augTarget,ht,advance]
    · funext i
      have hh:=congrFun hd i
      simp only [displacement,sumOn_append,sumOn,Int.add_zero,augTarget,ht,advance]
      exact congrArg (fun z=>z+a.2.2 i) hh

theorem represented_path {r : Nat} (B H D : Nat) (all : Bool) (s : Template r)
    (a c : AugState r) (es : List (AugArc r))
    (h : (augmentedGraph r B H D all).Chain a c es) (hr : Represented B H D s a) :
    Represented B H D s c := by
  induction es generalizing a with
  | nil => have he : a=c:=h; exact he ▸ hr
  | cons e es ih =>
    have hs : e.1=a:=h.2.1
    have hre : Represented B H D s e.1 := by rwa [hs]
    exact ih _ h.2.2 (represented_step B H D all s e hre h.1)

theorem nonreset_clock_growth {r : Nat} (B H D : Nat) (all : Bool)
    (a c : AugState r) (es : List (AugArc r))
    (h : (augmentedGraph r B H D all).Chain a c es) (hn : ∀ e,e∈es → e.2≠none) :
    c.clock=a.clock+es.length := by
  induction es generalizing a with
  | nil => have he : a=c:=h; subst a; simp
  | cons e es ih =>
    have ht:=ih _ h.2.2 (fun f hf=>hn f (by simp [hf]))
    have he : e.2≠none:=hn e (by simp)
    have hs : e.1=a:=h.2.1
    have hclock : (augTarget e).clock=a.clock+1 := by
      cases hl : e.2 with
      | none => exact False.elim (he hl)
      | some f => simp only [augTarget,hl,advance,hs]
    change c.clock=(augTarget e).clock+es.length at ht
    rw [hclock] at ht
    simp only [List.length_cons]
    omega

theorem augmented_cycle_has_reset {r : Nat} (B H D : Nat) (all : Bool)
    (a : AugState r) (es : List (AugArc r))
    (h : (augmentedGraph r B H D all).Chain a a es) (hne : es≠[]) :
    ∃ e,e∈es ∧ e.2=none := by
  classical
  apply Classical.byContradiction
  intro hn
  have he : ∀ e,e∈es → e.2≠none := fun e he hz=>hn ⟨e,he,hz⟩
  have hg:=nonreset_clock_growth B H D all a a es h he
  have hp:=List.length_pos_iff.mpr hne
  omega

theorem augmented_cycle_extract {r : Nat} (B H D : Nat) (all : Bool)
    (a : AugState r) (es : List (AugArc r))
    (h : (augmentedGraph r B H D all).Chain a a es) (hne : es≠[]) :
    ∃ (s : Template r) (out : List (Edge r)),GrowingWalk B H D all s out ∧
      out.length≤lengthBound r B D := by
  obtain ⟨e,he,hreset⟩:=augmented_cycle_has_reset B H D all a es h hne
  obtain ⟨pre,post,_,hpre,heg,hpost⟩:=Euler.split_edge (augmentedGraph r B H D all) h he
  have hsource:=((mem_augEdges B H D all e).mp heg).1
  have haccept : Accept all e.1 := by
    have hh:=((mem_augEdges B H D all e).mp heg).2
    simpa only [AugEdgeOK,hreset] using hh
  have ht : augTarget e=start e.1.origin := by simp only [augTarget,hreset]
  have hpath:=Euler.chain_append (augmentedGraph r B H D all) hpost hpre
  change (augmentedGraph r B H D all).Chain (augTarget e) e.1 (post++pre) at hpath
  rw [ht] at hpath
  obtain ⟨_,out,hout,hlen,hd⟩:=represented_path B H D all e.1.origin
    (start e.1.origin) e.1 (post++pre) hpath (represented_start B H D e.1.origin)
  have hclosed : (graph r B H D).Chain e.1.origin e.1.origin out := by rwa [haccept.1] at hout
  refine ⟨e.1.origin,out,⟨hclosed,?_,?_⟩,?_⟩
  · apply List.length_pos_iff.mp
    rw [hlen]
    exact haccept.2.1
  · rw [hd]
    exact haccept.2.2
  · rw [hlen]
    exact hsource.2.2.1

def walkState {r : Nat} (s : Template r) (es : List (Edge r)) (i : Nat) : AugState r :=
  ⟨s,cycleControl es i,i,prefixDelta es i⟩

theorem walkState_zero {r : Nat} (B H D : Nat) (s : Template r) (es : List (Edge r))
    (hc : (graph r B H D).Chain s s es) (hp : 0<es.length) : walkState s es 0=start s := by
  unfold walkState
  rw [cycleControl_initial B H D s es hc hp]
  rfl

theorem walkState_valid {r : Nat} (B H D : Nat) (hH : 0<H) (s : Template r)
    (es : List (Edge r)) (hc : (graph r B H D).Chain s s es) (hp : 0<es.length)
    (hlen : es.length≤lengthBound r B D) (i : Nat) (hi : i≤es.length) :
    AugValid B D (walkState s es i) := by
  have hs:=(PaperTemplateDecision.closed_start_vertex (graph r B H D) s es hc
    (List.length_pos_iff.mp hp))
  have ho : s∈templates r B := (List.mem_filter.mp hs).1
  have hcur:=((graph r B H D).edge_vertices _
    (cycleEdge_member_next B H D s es hc hp i).1).1
  have hcur' : cycleControl es i∈templates r B := (List.mem_filter.mp hcur).1
  refine ⟨ho,hcur',by change i≤lengthBound r B D; omega,?_⟩
  intro j
  have hb:=prefixDelta_bounds B H D hH s es hc i hi j
  have hm:=Nat.mul_le_mul_left D hlen
  change -(budget r B D:Int)≤prefixDelta es i j ∧ prefixDelta es i j≤(budget r B D:Int)
  unfold budget
  omega

theorem walkState_advance {r : Nat} (B H D : Nat) (s : Template r)
    (es : List (Edge r)) (hc : (graph r B H D).Chain s s es)
    (i : Nat) (hi : i<es.length) :
    advance (walkState s es i) (es.getD i (defaultEdge r))=walkState s es (i+1) := by
  have hh:=PaperTemplateDecision.closed_getD_next (graph r B H D) s es (defaultEdge r) hc i hi
  have hn:=hh.2
  change (es.getD i (defaultEdge r)).2.1=(es.getD ((i+1)%es.length) (defaultEdge r)).1 at hn
  simp only [advance,walkState,cycleControl,cycleEdge,prefixDelta,sumPrefix]
  rw [hn]
  rfl

theorem walkState_edge {r : Nat} (B H D : Nat) (hH : 0<H) (all : Bool) (s : Template r)
    (es : List (Edge r)) (hc : (graph r B H D).Chain s s es) (hp : 0<es.length)
    (hlen : es.length≤lengthBound r B D) (i : Nat) (hi : i<es.length) :
    (walkState s es i,some (es.getD i (defaultEdge r)))∈(augmentedGraph r B H D all).edges := by
  apply (augmented_step_semantics B H D all _ _).mpr
  have hm:=(PaperTemplateDecision.chain_getD (graph r B H D) s s es (defaultEdge r) hc i hi).1
  refine ⟨walkState_valid B H D hH s es hc hp hlen i (by omega),hm,?_,?_,?_⟩
  · simp only [walkState,cycleControl,cycleEdge,Nat.mod_eq_of_lt hi]
  · change i<lengthBound r B D
    omega
  · rw [walkState_advance B H D s es hc i hi]
    exact walkState_valid B H D hH s es hc hp hlen (i+1) (by omega)

theorem walkState_chain {r : Nat} (B H D : Nat) (hH : 0<H) (all : Bool) (s : Template r)
    (es : List (Edge r)) (hc : (graph r B H D).Chain s s es) (hp : 0<es.length)
    (hlen : es.length≤lengthBound r B D) :
    (augmentedGraph r B H D all).Chain (walkState s es 0) (walkState s es es.length)
      ((List.range es.length).map (fun i=>(walkState s es i,some (es.getD i (defaultEdge r))))) := by
  apply PaperTemplateDecision.indexed_chain
  intro i hi
  exact ⟨walkState_edge B H D hH all s es hc hp hlen i hi,rfl,
    walkState_advance B H D s es hc i hi⟩

theorem walkState_accept {r : Nat} (B H D : Nat) (all : Bool) (s : Template r)
    (es : List (Edge r)) (hg : GrowingWalk B H D all s es) : Accept all (walkState s es es.length) := by
  have hp:=List.length_pos_iff.mpr hg.2.1
  refine ⟨?_,hp,?_⟩
  · change cycleControl es es.length=s
    have hh:=cycleControl_initial B H D s es hg.1 hp
    simpa only [cycleControl,cycleEdge,Nat.zero_mod,Nat.mod_self] using hh
  · have he : prefixDelta es es.length=displacement es := funext (prefixDelta_total es)
    change Growing all (prefixDelta es es.length)
    rw [he]
    exact hg.2.2

theorem short_walk_augmented_cycle {r : Nat} (B H D : Nat) (hH : 0<H) (all : Bool)
    (s : Template r) (es : List (Edge r)) (hg : GrowingWalk B H D all s es)
    (hlen : es.length≤lengthBound r B D) :
    ∃ (a : AugState r) (out : List (AugArc r)),(augmentedGraph r B H D all).Chain a a out ∧ out≠[] := by
  have hp:=List.length_pos_iff.mpr hg.2.1
  let e : AugArc r:=(walkState s es es.length,none)
  have he : e∈(augmentedGraph r B H D all).edges := (augmented_reset_semantics B H D all _).mpr
    ⟨walkState_valid B H D hH s es hg.1 hp hlen es.length (Nat.le_refl _),walkState_accept B H D all s es hg⟩
  have hsingle : (augmentedGraph r B H D all).Chain (walkState s es es.length) (walkState s es 0) [e] := by
    refine ⟨he,rfl,?_⟩
    change start s=walkState s es 0
    exact (walkState_zero B H D s es hg.1 hp).symm
  have hc:=Euler.chain_append (augmentedGraph r B H D all)
    (walkState_chain B H D hH all s es hg.1 hp hlen) hsingle
  refine ⟨walkState s es 0,_,hc,?_⟩
  intro he
  have hl:=congrArg List.length he
  simp only [List.length_append,List.length_singleton,List.length_nil] at hl
  omega

theorem augmented_cycle_iff_short_walk {r : Nat} (B H D : Nat) (hH : 0<H) (all : Bool) :
    (∃ (a : AugState r) (out : List (AugArc r)),(augmentedGraph r B H D all).Chain a a out ∧ out≠[]) ↔
    (∃ (s : Template r) (es : List (Edge r)),GrowingWalk B H D all s es ∧ es.length≤lengthBound r B D) := by
  constructor
  · rintro ⟨a,out,hc,hne⟩
    exact augmented_cycle_extract B H D all a out hc hne
  · rintro ⟨s,es,hg,hlen⟩
    exact short_walk_augmented_cycle B H D hH all s es hg hlen

def boundedDecision (r B H D : Nat) (all : Bool) : Bool :=
  PaperTemplateDecision.cycleSearch (augmentedGraph r B H D all)

theorem boundedDecision_iff {r : Nat} (B H D : Nat) (hH : 0<H) (all : Bool) :
    boundedDecision r B H D all=true ↔
      ∃ (s : Template r) (es : List (Edge r)),GrowingWalk B H D all s es := by
  rw [boundedDecision,PaperTemplateDecision.cycleSearch_iff,
    augmented_cycle_iff_short_walk B H D hH all,←decideGrowing_short_iff,decideGrowing_iff B H D hH]

end PaperUniformTemplates
