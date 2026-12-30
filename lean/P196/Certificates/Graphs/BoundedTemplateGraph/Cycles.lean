import P196.Certificates.Graphs.BoundedTemplateGraph.Semantics
import P196.Certificates.Returns.CyclicMinima.Certificate

/-! Complete same-period correspondence between nonnegative finite graph
closed walks and certificates accepted by the unchanged original checker.
All threshold synthesis is inherited from the verified cyclic theory. -/

namespace PaperBoundedTemplateGraph

open Agent109 Agent109.Cert Agent110.Accounting Agent208.CertificateBounds

structure Walk where
  P : Nat
  states : Nat → State
  trims : Nat → Trims

def ClosedWalk (b : Nat) (W : Walk) : Prop :=
  0 < W.P ∧ ∀ i, i < W.P →
    Arc.mk (W.states i) (W.states ((i+1)%W.P)) (W.trims i) ∈ edges b

def totalG (W : Walk) : Int := sumPrefix (fun i => gainG (W.states i) (W.trims i)) W.P
def totalH (W : Walk) : Int := sumPrefix (fun i => gainH (W.states i) (W.trims i)) W.P

def CappedCertificate (b : Nat) (cert : Certificate) : Prop :=
  ∀ i, i < cert.P → Capped b (cert.st i)

def ofCertificate (cert : Certificate) : Walk := ⟨cert.P,cert.st,fun i => linkTrims (cert.lk i)⟩

theorem checked_vertex (b : Nat) (cert : Certificate) (hc : check cert = true)
    (hb : CappedCertificate b cert) (i : Nat) (hi : i < cert.P) : Vertex b (cert.st i) := by
  have hh := (check_sound cert hc).2 i hi
  exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,hb i hi⟩

theorem checked_closed_walk (b : Nat) (cert : Certificate) (hc : check cert = true)
    (hb : CappedCertificate b cert) : ClosedWalk b (ofCertificate cert) := by
  have hv := check_sound cert hc
  refine ⟨hv.1,?_⟩
  intro i hi
  apply (mem_edges b _).mpr
  exact localOK_edge b _ _ _ _ (checked_vertex b cert hc hb i hi)
    (checked_vertex b cert hc hb _ (Nat.mod_lt _ hv.1)) (hv.2 i hi)

theorem certificate_totals (cert : Certificate) :
    totalG (ofCertificate cert) = Agent110.Accounting.totalG cert ∧
    totalH (ofCertificate cert) = Agent110.Accounting.totalH cert := ⟨rfl,rfl⟩

theorem checked_nonnegative_walk (b : Nat) (cert : Certificate) (hc : check cert = true)
    (hb : CappedCertificate b cert) :
    ClosedWalk b (ofCertificate cert) ∧ (ofCertificate cert).P = cert.P ∧
    0 ≤ totalG (ofCertificate cert) ∧ 0 ≤ totalH (ofCertificate cert) := by
  have hv := check_sound cert hc
  exact ⟨checked_closed_walk b cert hc hb,rfl,
    totalG_nonneg cert hv,totalH_nonneg cert hv⟩

def walkCertificate (W : Walk) : Certificate :=
  ⟨(List.range W.P).map W.states,
    (List.range W.P).map (fun i => toLink (W.trims i) 0 0)⟩

theorem walkCertificate_P (W : Walk) : (walkCertificate W).P = W.P := by
  simp only [walkCertificate, Certificate.P, List.length_map, List.length_range]

theorem walkCertificate_st (W : Walk) (i : Nat) (hi : i < W.P) :
    (walkCertificate W).st i = W.states i := by
  simp [walkCertificate, Certificate.st, List.getD_eq_getElem?_getD, List.getElem?_map, hi]

theorem walkCertificate_lk (W : Walk) (i : Nat) (hi : i < W.P) :
    (walkCertificate W).lk i = toLink (W.trims i) 0 0 := by
  simp [walkCertificate, Certificate.lk, List.getD_eq_getElem?_getD, List.getElem?_map, hi]

theorem walk_structural (b : Nat) (W : Walk) (hw : ClosedWalk b W) :
    StructuralValid (walkCertificate W) := by
  refine ⟨by rw [walkCertificate_P]; exact hw.1,?_⟩
  intro i hi
  rw [walkCertificate_P] at hi ⊢
  rw [walkCertificate_st W i hi,walkCertificate_st W _ (Nat.mod_lt _ hw.1),
    walkCertificate_lk W i hi]
  exact edge_structural b _ _ _ ((mem_edges b _).mp (hw.2 i hi)) 0 0

theorem walk_certificate_totals (W : Walk) :
    Agent110.Accounting.totalG (walkCertificate W) = totalG W ∧
    Agent110.Accounting.totalH (walkCertificate W) = totalH W := by
  constructor
  · unfold Agent110.Accounting.totalG totalG
    rw [walkCertificate_P]
    apply sumPrefix_congr
    intro i hi
    rw [walkCertificate_st W i hi,walkCertificate_lk W i hi]
    rfl
  · unfold Agent110.Accounting.totalH totalH
    rw [walkCertificate_P]
    apply sumPrefix_congr
    intro i hi
    rw [walkCertificate_st W i hi,walkCertificate_lk W i hi]
    rfl

/-- Exact elimination of the unbounded threshold fields for this actual
graph walk. No period bound is assumed or inferred. -/
theorem walk_thresholds_iff (b : Nat) (W : Walk) (hw : ClosedWalk b W) :
    (∃ lo hi : Nat → Nat, check (withBounds (walkCertificate W) lo hi) = true) ↔
      0 ≤ totalG W ∧ 0 ≤ totalH W := by
  rw [bounds_exist_iff, (walk_certificate_totals W).1, (walk_certificate_totals W).2]
  exact ⟨And.right,fun h => ⟨walk_structural b W hw,h⟩⟩

def synthesizedCertificate (W : Walk) : Certificate :=
  withBounds (walkCertificate W) (PaperCyclicMinima.outerBounds (walkCertificate W))
    (PaperCyclicMinima.innerBounds (walkCertificate W))

theorem synthesized_P (W : Walk) : (synthesizedCertificate W).P = W.P :=
  walkCertificate_P W

theorem synthesized_st (W : Walk) (i : Nat) (hi : i < W.P) :
    (synthesizedCertificate W).st i = W.states i := walkCertificate_st W i hi

theorem synthesized_trims (W : Walk) (i : Nat) (hi : i < W.P) :
    linkTrims ((synthesizedCertificate W).lk i) = W.trims i := by
  unfold synthesizedCertificate
  rw [withBounds_lk _ _ _ i (by rw [walkCertificate_P]; exact hi),walkCertificate_lk W i hi]
  rfl

theorem synthesized_totals (W : Walk) :
    Agent110.Accounting.totalG (synthesizedCertificate W) = totalG W ∧
    Agent110.Accounting.totalH (synthesizedCertificate W) = totalH W :=
  ⟨(gainG_withBounds _ _ _).trans (walk_certificate_totals W).1,
    (gainH_withBounds _ _ _).trans (walk_certificate_totals W).2⟩

theorem synthesized_capped (b : Nat) (W : Walk) (hw : ClosedWalk b W) :
    CappedCertificate b (synthesizedCertificate W) := by
  intro i hi
  rw [synthesized_P] at hi
  rw [synthesized_st W i hi]
  exact ((mem_edges b _).mp (hw.2 i hi)).1.2.2.2.2

theorem synthesized_accepted_iff (b : Nat) (W : Walk) (hw : ClosedWalk b W) :
    check (synthesizedCertificate W) = true ↔ 0 ≤ totalG W ∧ 0 ≤ totalH W := by
  rw [synthesizedCertificate,PaperCyclicMinima.minimal_checker_iff,
    (walk_certificate_totals W).1,(walk_certificate_totals W).2]
  exact ⟨And.right,fun h => ⟨walk_structural b W hw,h⟩⟩

theorem graph_walk_reconstruct (b : Nat) (W : Walk) (hw : ClosedWalk b W)
    (hg : 0 ≤ totalG W) (hh : 0 ≤ totalH W) :
    ∃ cert : Certificate, check cert = true ∧ cert.P = W.P ∧
      CappedCertificate b cert ∧
      (∀ i, i < W.P → cert.st i = W.states i ∧ linkTrims (cert.lk i) = W.trims i) ∧
      Agent110.Accounting.totalG cert = totalG W ∧ Agent110.Accounting.totalH cert = totalH W :=
  ⟨synthesizedCertificate W,(synthesized_accepted_iff b W hw).mpr ⟨hg,hh⟩,
    synthesized_P W,synthesized_capped b W hw,
    fun i hi => ⟨synthesized_st W i hi,synthesized_trims W i hi⟩,synthesized_totals W⟩

/-- Full same-period equivalence. Closed walks may revisit vertices and
combine cycles; a simple-cycle or topological-SCC condition is not used. -/
theorem checked_bounded_iff_closed_walk (b P : Nat) :
    (∃ cert : Certificate, check cert = true ∧ cert.P = P ∧ CappedCertificate b cert) ↔
    (∃ W : Walk, ClosedWalk b W ∧ W.P = P ∧ 0 ≤ totalG W ∧ 0 ≤ totalH W) := by
  constructor
  · rintro ⟨cert,hc,hP,hb⟩
    have hh := checked_nonnegative_walk b cert hc hb
    exact ⟨ofCertificate cert,hh.1,hh.2.1.trans hP,hh.2.2⟩
  · rintro ⟨W,hw,hP,hg,hh⟩
    obtain ⟨cert,hc,hp,hb,_⟩ := graph_walk_reconstruct b W hw hg hh
    exact ⟨cert,hc,hp.trans hP,hb⟩

theorem bounded_acceptance_iff_nonnegative_walk (b : Nat) :
    (∃ cert : Certificate, check cert = true ∧ CappedCertificate b cert) ↔
    (∃ W : Walk, ClosedWalk b W ∧ 0 ≤ totalG W ∧ 0 ≤ totalH W) := by
  constructor
  · rintro ⟨cert,hc,hb⟩
    have hh := checked_nonnegative_walk b cert hc hb
    exact ⟨ofCertificate cert,hh.1,hh.2.2⟩
  · rintro ⟨W,hw,hg,hh⟩
    obtain ⟨cert,hc,_,hb,_⟩ := graph_walk_reconstruct b W hw hg hh
    exact ⟨cert,hc,hb⟩

end PaperBoundedTemplateGraph
