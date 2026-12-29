import H3RefineCofinal
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2000
set_option maxHeartbeats 5000000

/-- Holding existing target ranks fixed, every original full-HC edge
    from the marked group1 source has downstream old rank at least6.
    This is an exact necessary condition, not a search lower bound. -/
theorem h3r_target_rank_ge6 (y : FinalCell HCStates) (r g' : Fin 2)
    (he : H3RFullEdge h3X y r 1 g') :
    6≤hcMinRankP y (cellParity r h3X.2 y.2) := by
  obtain ⟨u,v,hl,_,_,hq,hc,hv,hvc,_,_,hg,_⟩ := he 0
  have hm := h3_group_one_has3 u.pairs hg
  rw [hc_run_pack,h3_packed] at hq
  obtain ⟨hcomp,hhead,_⟩ := hc_pack_injective hq
  obtain ⟨hvo,hvz⟩ := h3_original_target hl hcomp hhead hm hc
  obtain ⟨hcr,_⟩ := h3_original_C_rank hl hcomp hhead hm hc
  have hslot : y.2=7 := h3_slot_unique y.2 (hvc.symm.trans hvz)
  have hyH : cellProject hcProjH y=h3Y true := by
    apply Prod.ext
    · change hcProjH y.1=188
      rw [←hv,hc_run_projectsH,hvo]
    · exact hslot
  have hyC : cellProject hcProjC y=(center2Profile.run center2Profile.start v.pairs,7) := by
    apply Prod.ext
    · change hcProjC y.1=center2Profile.run center2Profile.start v.pairs
      rw [←hv,hc_run_projectsC]
    · exact hslot
  unfold hcMinRankP
  rw [hyH,hyC,h3_bad_rank]
  exact Nat.le_min.mpr ⟨by decide,hcr⟩

theorem h3r_old_rank_values : ∀ r : Fin 2,
    hcMinRankP h3rCell0 r=1 ∧ hcMinRankP h3rCell1 r=6 ∧
    hcMinRankP h3rCell2 r=3 ∧ hcMinRankP h3rCell3 r=2 ∧
    hcMinRankP h3rCell4 r=1 ∧ hcMinRankP h3rCell5 r=0 := by decide +kernel

/-- Literal rank repair threshold is EXACTLY seven if all possible
    downstream cells retain the old ranks. The old rank one is not
    sufficient, but seven attains a real cofinal descending full-HC
    edge with target group0 rank six, for BOTH source parities. -/
theorem h3r_minimal_local_raise (r : Fin 2) (k : Nat) :
    (∃ y g', H3RFullEdge h3X y r 1 g' ∧
      hcMinRankP y (cellParity r h3X.2 y.2)<k) ↔ 7≤k := by
  constructor
  · intro h
    obtain ⟨y,g',he,hr⟩ := h
    have h6 := h3r_target_rank_ge6 y r g' he
    omega
  · intro hk
    refine ⟨h3rCell1,0,h3r_edgeE1 r,?_⟩
    change hcMinRankP h3rCell1 (cellParity r h3X.2 h3rCell1.2)<k
    rw [(h3r_old_rank_values _).2.1]
    omega

/-- Sparse group-specific candidate: just raise marked source old rank1
    to7, for group state1 only. Global cover not claimed. -/
def h3rRank (x : FinalCell HCStates) (r g : Fin 2) : Nat :=
  if x=h3X ∧ g=1 then 7 else hcMinRankP x r

def h3rStageCell (i : Fin 6) : FinalCell HCStates :=
  match i.val with
  | 0 => h3rCell0
  | 1 => h3rCell1
  | 2 => h3rCell2
  | 3 => h3rCell3
  | 4 => h3rCell4
  | _ => h3rCell5

def h3rStageGroup (i : Fin 6) : Fin 2 := if i=0 then 1 else 0
abbrev H3RVertex := Fin 6 × Fin 2

def h3rLocalRank (v : H3RVertex) : Nat :=
  h3rRank (h3rStageCell v.1) v.2 (h3rStageGroup v.1)

theorem h3r_rank_values : ∀ r : Fin 2,
    h3rLocalRank (0,r)=7 ∧ h3rLocalRank (1,r)=6 ∧
    h3rLocalRank (2,r)=3 ∧ h3rLocalRank (3,r)=2 ∧
    h3rLocalRank (4,r)=1 ∧ h3rLocalRank (5,r)=0 := by decide +kernel

theorem h3r_parity_values : ∀ r : Fin 2,
    cellParity r h3rCell0.2 h3rCell1.2=r ∧ cellParity r h3rCell1.2 h3rCell2.2=r ∧
    cellParity r h3rCell2.2 h3rCell3.2=r ∧ cellParity r h3rCell3.2 h3rCell4.2=parityOf (r.val+1) ∧
    cellParity r h3rCell4.2 h3rCell5.2=r := by decide +kernel

theorem h3r_final_denied : allowed compact (cellProject hcProjO h3rCell5)=false := by decide +kernel

/-- Exactly the CERTIFIED SUBGRAPH, six stages crossed with two
    parities. No assertion that it is the entire reachable group
    graph or that unseen nodes have a rank descent. -/
inductive H3RLocalEdge : H3RVertex → H3RVertex → Prop where
  | e1 (r : Fin 2) : H3RLocalEdge (0,r) (1,r)
  | e2 (r : Fin 2) : H3RLocalEdge (1,r) (2,r)
  | e3 (r : Fin 2) : H3RLocalEdge (2,r) (3,r)
  | e4 (r : Fin 2) : H3RLocalEdge (3,r) (4,parityOf (r.val+1))
  | e5 (r : Fin 2) : H3RLocalEdge (4,r) (5,r)

theorem h3r_local_edge_sound {a b : H3RVertex} (h : H3RLocalEdge a b) :
    b.2=cellParity a.2 (h3rStageCell a.1).2 (h3rStageCell b.1).2 ∧
      H3RFullEdge (h3rStageCell a.1) (h3rStageCell b.1) a.2 (h3rStageGroup a.1) (h3rStageGroup b.1) ∧
      h3rLocalRank b<h3rLocalRank a := by
  cases h with
  | e1 r =>
    refine ⟨(h3r_parity_values r).1.symm,h3r_edgeE1 r,?_⟩
    rw [(h3r_rank_values r).2.1,(h3r_rank_values r).1]; decide
  | e2 r =>
    refine ⟨(h3r_parity_values r).2.1.symm,h3r_edgeE2 r,?_⟩
    rw [(h3r_rank_values r).2.2.1,(h3r_rank_values r).2.1]; decide
  | e3 r =>
    refine ⟨(h3r_parity_values r).2.2.1.symm,h3r_edgeE3 r,?_⟩
    rw [(h3r_rank_values r).2.2.2.1,(h3r_rank_values r).2.2.1]; decide
  | e4 r =>
    refine ⟨(h3r_parity_values r).2.2.2.1.symm,h3r_edgeE4 r,?_⟩
    rw [(h3r_rank_values (parityOf (r.val+1))).2.2.2.2.1,(h3r_rank_values r).2.2.2.1]; decide
  | e5 r =>
    refine ⟨(h3r_parity_values r).2.2.2.2.symm,h3r_edgeE5 r,?_⟩
    rw [(h3r_rank_values r).2.2.2.2.2,(h3r_rank_values r).2.2.2.2.1]; decide

inductive H3RLocalPath : H3RVertex → H3RVertex → Prop where
  | start (v : H3RVertex) : H3RLocalPath v v
  | more {a b c : H3RVertex} : H3RLocalPath a b → H3RLocalEdge b c → H3RLocalPath a c

/-- Five strict original cofinal edges from EACH marked source parity
    to a denied compact cell; there is no local recurrent obstruction
    along the repair path. Not an actual orbit occurrence claim. -/
theorem h3r_path_to_denied (r : Fin 2) :
    H3RLocalPath (0,r) (5,parityOf (r.val+1)) ∧
      allowed compact (cellProject hcProjO (h3rStageCell 5))=false := by
  refine ⟨?_,h3r_final_denied⟩
  exact H3RLocalPath.more
    (H3RLocalPath.more (H3RLocalPath.more (H3RLocalPath.more
      (H3RLocalPath.more (H3RLocalPath.start (0,r)) (H3RLocalEdge.e1 r)) (H3RLocalEdge.e2 r))
      (H3RLocalEdge.e3 r)) (H3RLocalEdge.e4 r)) (H3RLocalEdge.e5 _)

theorem h3r_edge_source_cofinal {x y : FinalCell HCStates} {r g g' : Fin 2}
    (h : H3RFullEdge x y r g g') : CofinalActionPhys h3Group x r g := by
  intro B
  obtain ⟨u,v,hl,hu,_,hq,hc,_,_,hr,_,hg,_⟩ := h B
  exact ⟨u,⟨hu,hq,hc,v,hl⟩,hr,hg⟩

theorem h3r_edge_target_cofinal {x y : FinalCell HCStates} {r g g' : Fin 2}
    (h : H3RFullEdge x y r g g') : CofinalActionPhys h3Group y (cellParity r x.2 y.2) g' := by
  intro B
  obtain ⟨u,v,hl,_,hv,_,_,hq,hc,_,hr,_,hg⟩ := h B
  obtain ⟨w,hw⟩ := next_link_exists hl
  exact ⟨v,⟨hv,hq,hc,w,hw⟩,hr,hg⟩

/-- All twelve vertices are cofinally PHYSICAL, not merely syntactic
    states of an abstract product graph. -/
theorem h3r_local_vertex_cofinal (v : H3RVertex) :
    CofinalActionPhys h3Group (h3rStageCell v.1) v.2 (h3rStageGroup v.1) := by
  obtain ⟨i,r⟩ := v
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by have := i.isLt; omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact h3r_edge_source_cofinal (h3r_edgeE1 r)
  · exact h3r_edge_source_cofinal (h3r_edgeE2 r)
  · exact h3r_edge_source_cofinal (h3r_edgeE3 r)
  · exact h3r_edge_source_cofinal (h3r_edgeE4 r)
  · exact h3r_edge_source_cofinal (h3r_edgeE5 r)
  · have h := h3r_edge_target_cofinal (h3r_edgeE5 r)
    rw [(h3r_parity_values r).2.2.2.2] at h
    exact h

#print axioms h3r_target_rank_ge6
#print axioms h3r_old_rank_values
#print axioms h3r_minimal_local_raise
#print axioms h3r_rank_values
#print axioms h3r_parity_values
#print axioms h3r_final_denied
#print axioms h3r_local_edge_sound
#print axioms h3r_path_to_denied
#print axioms h3r_edge_source_cofinal
#print axioms h3r_edge_target_cofinal
#print axioms h3r_local_vertex_cofinal
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
