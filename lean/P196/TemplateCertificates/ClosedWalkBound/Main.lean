import P196.TemplateCertificates.ClosedWalkBound.Circulation
import P196.TemplateCertificates.ClosedWalkBound.Euler

/-! REPORT_201 Theorem201.4: the exact finite-multigraph closed-walk
bound, including weak, specified-positive, some-positive, and all-positive
weight conditions. The shortened walk retains the original edge support. -/

namespace PaperClosedWalkBound

open P196.PaperAdjacentTransferCounts

theorem shorten_preserving_strict_weights {V E : Type} [DecidableEq V] [DecidableEq E]
    (G : FiniteGraph V E) (W : Nat → E → Int) (r edgeBound D : Nat)
    (strict : Nat → Bool) (hE : G.edges.length≤edgeBound)
    (hW : ∀ i, i<r → ∀ e, e∈G.edges → (W i e).natAbs≤D)
    (s : V) (w : List E) (hwalk : G.Chain s s w) (hne : w≠[])
    (hw : ∀ i, i<r → 0≤sumOn w (W i) ∧ (strict i=true → 0<sumOn w (W i))) :
    ∃ out : List E, G.Chain s s out ∧ 0<out.length ∧ out.length≤walkBound edgeBound D ∧
      (∀ e, e∈out ↔ e∈w) ∧
      ∀ i, i<r → 0≤sumOn out (W i) ∧ (strict i=true → 0<sumOn out (W i)) := by
  obtain ⟨copies,hcopies,hpos,hlen,hsupport,hbalance,hweights⟩ :=
    small_circulation_copies G W r edgeBound D strict hE hW s w hwalk hne hw
  obtain ⟨out,hout,hperm⟩ := euler_reconstruction G s w copies hwalk hcopies hsupport hbalance
  refine ⟨out,hout,(by rw [hperm.length_eq]; exact hpos),
    (by rw [hperm.length_eq]; exact hlen),?_,?_⟩
  · intro e
    exact hperm.mem_iff.trans (hsupport e)
  · intro i hi
    rw [Euler.sumOn_perm (W i) hperm]
    exact hweights i hi

/-- The source theorem's nonnegative-total version. -/
theorem closed_walk_nonnegative_bound {V E : Type} [DecidableEq V] [DecidableEq E]
    (G : FiniteGraph V E) (W : Nat → E → Int) (r edgeBound D : Nat)
    (hE : G.edges.length≤edgeBound)
    (hW : ∀ i, i<r → ∀ e, e∈G.edges → (W i e).natAbs≤D)
    (s : V) (w : List E) (hwalk : G.Chain s s w) (hne : w≠[])
    (hw : ∀ i, i<r → 0≤sumOn w (W i)) :
    ∃ out : List E, G.Chain s s out ∧ 0<out.length ∧ out.length≤walkBound edgeBound D ∧
      ∀ i, i<r → 0≤sumOn out (W i) := by
  obtain ⟨out,hout,hpos,hlen,_,hweights⟩ := shorten_preserving_strict_weights G W r edgeBound D
    (fun _ => false) hE hW s w hwalk hne (by
      intro i hi
      exact ⟨hw i hi,by intro h; contradiction⟩)
  exact ⟨out,hout,hpos,hlen,fun i hi => (hweights i hi).1⟩

/-- A specified strictly positive coordinate is retained at the same bound. -/
theorem closed_walk_coordinate_positive_bound {V E : Type} [DecidableEq V] [DecidableEq E]
    (G : FiniteGraph V E) (W : Nat → E → Int) (r edgeBound D j : Nat)
    (hE : G.edges.length≤edgeBound)
    (hW : ∀ i, i<r → ∀ e, e∈G.edges → (W i e).natAbs≤D)
    (s : V) (w : List E) (hwalk : G.Chain s s w) (hne : w≠[])
    (hw : ∀ i, i<r → 0≤sumOn w (W i)) (hj : j<r) (hp : 0<sumOn w (W j)) :
    ∃ out : List E, G.Chain s s out ∧ 0<out.length ∧ out.length≤walkBound edgeBound D ∧
      (∀ i, i<r → 0≤sumOn out (W i)) ∧ 0<sumOn out (W j) := by
  obtain ⟨out,hout,hpos,hlen,_,hweights⟩ := shorten_preserving_strict_weights G W r edgeBound D
    (fun i => decide (i=j)) hE hW s w hwalk hne (by
      intro i hi
      refine ⟨hw i hi,?_⟩
      intro he
      have he' : i=j := of_decide_eq_true he
      subst i
      exact hp)
  exact ⟨out,hout,hpos,hlen,(fun i hi => (hweights i hi).1),
    (hweights j hj).2 (by simp)⟩

/-- The source theorem's some-positive-total version. -/
theorem closed_walk_some_positive_bound {V E : Type} [DecidableEq V] [DecidableEq E]
    (G : FiniteGraph V E) (W : Nat → E → Int) (r edgeBound D : Nat)
    (hE : G.edges.length≤edgeBound)
    (hW : ∀ i, i<r → ∀ e, e∈G.edges → (W i e).natAbs≤D)
    (s : V) (w : List E) (hwalk : G.Chain s s w) (hne : w≠[])
    (hw : ∀ i, i<r → 0≤sumOn w (W i))
    (hp : ∃ j, j<r ∧ 0<sumOn w (W j)) :
    ∃ out : List E, G.Chain s s out ∧ 0<out.length ∧ out.length≤walkBound edgeBound D ∧
      (∀ i, i<r → 0≤sumOn out (W i)) ∧ ∃ j, j<r ∧ 0<sumOn out (W j) := by
  obtain ⟨j,hj,hp⟩ := hp
  obtain ⟨out,hout,hpos,hlen,hw',hp'⟩ := closed_walk_coordinate_positive_bound
    G W r edgeBound D j hE hW s w hwalk hne hw hj hp
  exact ⟨out,hout,hpos,hlen,hw',j,hj,hp'⟩

/-- The source theorem's all-positive-total version, including the
vacuous zero-coordinate case. -/
theorem closed_walk_all_positive_bound {V E : Type} [DecidableEq V] [DecidableEq E]
    (G : FiniteGraph V E) (W : Nat → E → Int) (r edgeBound D : Nat)
    (hE : G.edges.length≤edgeBound)
    (hW : ∀ i, i<r → ∀ e, e∈G.edges → (W i e).natAbs≤D)
    (s : V) (w : List E) (hwalk : G.Chain s s w) (hne : w≠[])
    (hw : ∀ i, i<r → 0<sumOn w (W i)) :
    ∃ out : List E, G.Chain s s out ∧ 0<out.length ∧ out.length≤walkBound edgeBound D ∧
      ∀ i, i<r → 0<sumOn out (W i) := by
  obtain ⟨out,hout,hpos,hlen,_,hweights⟩ := shorten_preserving_strict_weights G W r edgeBound D
    (fun _ => true) hE hW s w hwalk hne (by
      intro i hi
      have hh := hw i hi
      exact ⟨by omega,fun _ => hh⟩)
  exact ⟨out,hout,hpos,hlen,fun i hi => (hweights i hi).2 rfl⟩

/-- Existence is equivalent to existence below the exact source bound;
no cutoff or bounded witness appears among the hypotheses. -/
theorem selected_weight_bound_iff {V E : Type} [DecidableEq V] [DecidableEq E]
    (G : FiniteGraph V E) (W : Nat → E → Int) (r edgeBound D : Nat)
    (strict : Nat → Bool) (hE : G.edges.length≤edgeBound)
    (hW : ∀ i, i<r → ∀ e, e∈G.edges → (W i e).natAbs≤D) :
    (∃ s w, G.Chain s s w ∧ w≠[] ∧
      ∀ i, i<r → 0≤sumOn w (W i) ∧ (strict i=true → 0<sumOn w (W i))) ↔
    (∃ s w, G.Chain s s w ∧ 0<w.length ∧ w.length≤walkBound edgeBound D ∧
      ∀ i, i<r → 0≤sumOn w (W i) ∧ (strict i=true → 0<sumOn w (W i))) := by
  constructor
  · rintro ⟨s,w,hw,hne,hweights⟩
    obtain ⟨out,hout,hpos,hlen,_,hgood⟩ := shorten_preserving_strict_weights
      G W r edgeBound D strict hE hW s w hw hne hweights
    exact ⟨s,out,hout,hpos,hlen,hgood⟩
  · rintro ⟨s,w,hw,hpos,_,hgood⟩
    exact ⟨s,w,hw,(by intro he; simp only [he,List.length_nil] at hpos; omega),hgood⟩

end PaperClosedWalkBound

#print axioms PaperClosedWalkBound.det_transpose
#print axioms PaperClosedWalkBound.det_repeat
#print axioms PaperClosedWalkBound.cramer_divisibility
#print axioms PaperClosedWalkBound.determinant_expansion_bound
#print axioms PaperClosedWalkBound.determinant_source_bound
#print axioms PaperClosedWalkBound.full_minor_or_kernel
#print axioms PaperClosedWalkBound.boundary_step
#print axioms PaperClosedWalkBound.positive_full_rank_point
#print axioms PaperClosedWalkBound.small_integer_point
#print axioms PaperClosedWalkBound.lp_conditions_iff
#print axioms PaperClosedWalkBound.small_cone_vector_source
#print axioms PaperClosedWalkBound.sumOn_counts
#print axioms PaperClosedWalkBound.edgeCopies_support
#print axioms PaperClosedWalkBound.chain_flow
#print axioms PaperClosedWalkBound.graph_cone_iff
#print axioms PaperClosedWalkBound.small_circulation_copies
#print axioms PaperClosedWalkBound.euler_reconstruction
#print axioms PaperClosedWalkBound.shorten_preserving_strict_weights
#print axioms PaperClosedWalkBound.closed_walk_nonnegative_bound
#print axioms PaperClosedWalkBound.closed_walk_coordinate_positive_bound
#print axioms PaperClosedWalkBound.closed_walk_some_positive_bound
#print axioms PaperClosedWalkBound.closed_walk_all_positive_bound
#print axioms PaperClosedWalkBound.selected_weight_bound_iff
