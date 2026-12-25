import P196.Certificates.Returns.TemplateDecision.Paths
import P196.Certificates.Returns.CertificateToLychrel.AdmissibleHeads
import P196.Dynamics.ProtectedFamilies.DigitSplit.Compatibility

/-! REPORT 201.5: a total finite cycle decision for the original bounded
certificate class, the stated uniform thresholds, and the conditional
ordinary-integer consequence through the unchanged certificate checker. -/

namespace PaperTemplateDecision

open Agent109 Agent109.Cert PaperBoundedTemplateGraph

/-- Literal finite cycle search on the source's accumulated-drift graph. -/
def boundedDecision (b : Nat) : Bool := cycleSearch (augmentedGraph b)

theorem decision_iff_augmented_cycle (b : Nat) :
    boundedDecision b=true ↔ ∃ a es, (augmentedGraph b).Chain a a es ∧ es≠[] :=
  cycleSearch_iff (augmentedGraph b)

theorem decision_iff_short_walk (b : Nat) :
    boundedDecision b=true ↔ ∃ W : Walk, ClosedWalk b W ∧ W.P≤lengthBound b ∧
      0≤PaperBoundedTemplateGraph.totalG W ∧ 0≤PaperBoundedTemplateGraph.totalH W :=
  (decision_iff_augmented_cycle b).trans (augmented_cycle_iff_short_walk b)

theorem decision_iff_checked (b : Nat) :
    boundedDecision b=true ↔ ∃ cert : Certificate, check cert=true ∧ CappedCertificate b cert :=
  (decision_iff_short_walk b).trans (bounded_acceptance_iff_short_walk b).symm

theorem decision_false_iff (b : Nat) :
    boundedDecision b=false ↔ ¬∃ cert : Certificate, check cert=true ∧ CappedCertificate b cert := by
  constructor
  · intro hf hc
    have ht := (decision_iff_checked b).mpr hc
    rw [hf] at ht
    cases ht
  · intro hn
    cases he : boundedDecision b with
    | false => rfl
    | true => exact False.elim (hn ((decision_iff_checked b).mp he))

/-- This decidability instance computes the explicit finite graph search. -/
def boundedCertificateDecidable (b : Nat) :
    Decidable (∃ cert : Certificate, check cert=true ∧ CappedCertificate b cert) :=
  if h : boundedDecision b=true then isTrue ((decision_iff_checked b).mp h)
  else isFalse (fun hc => h ((decision_iff_checked b).mpr hc))

theorem checked_iff_uniform_thresholds (b : Nat) :
    (∃ cert : Certificate, check cert=true ∧ CappedCertificate b cert) ↔
    (∃ cert : Certificate, check cert=true ∧ CappedCertificate b cert ∧ cert.P≤lengthBound b ∧
      (cert.lk 0).lo=2+budget b ∧ (cert.lk 0).lo'=2+budget b ∧
      ∀ i, i<cert.P → 2≤(cert.lk i).lo ∧ (cert.lk i).lo≤2+2*budget b ∧
        2≤(cert.lk i).lo' ∧ (cert.lk i).lo'≤2+2*budget b) := by
  constructor
  · intro hc
    obtain ⟨W,hw,hP,hg,hh⟩ := (bounded_acceptance_iff_short_walk b).mp hc
    obtain ⟨cert,hcheck,hcap,hperiod,hg0,hh0,hbounds⟩ := source_threshold_certificate b W hw hP hg hh
    exact ⟨cert,hcheck,hcap,by omega,hg0,hh0,hbounds⟩
  · rintro ⟨cert,hcheck,hcap,_⟩
    exact ⟨cert,hcheck,hcap⟩

theorem decision_uniform_certificate (b : Nat) (h : boundedDecision b=true) :
    ∃ cert : Certificate, check cert=true ∧ CappedCertificate b cert ∧ cert.P≤lengthBound b ∧
      (cert.lk 0).lo=2+budget b ∧ (cert.lk 0).lo'=2+budget b ∧
      ∀ i, i<cert.P → 2≤(cert.lk i).lo ∧ (cert.lk i).lo≤2+2*budget b ∧
        2≤(cert.lk i).lo' ∧ (cert.lk i).lo'≤2+2*budget b :=
  (checked_iff_uniform_thresholds b).mp ((decision_iff_checked b).mp h)

theorem decision_ordinary_consequence (b : Nat) (h : boundedDecision b=true) :
    ∃ n : Nat, 0<n ∧ ∀ k, ¬Lychrel196.Palindrome (Lychrel196.orbit n k) := by
  obtain ⟨cert,hcheck,_⟩ := (decision_iff_checked b).mp h
  obtain ⟨n,hn⟩ := P196.Certificates.Returns.CertificateToLychrel.Admissibility.certificate_existence_of_check cert hcheck
  have hp : 0<n := by
    cases n with
    | zero => exact False.elim (hn 0 rfl)
    | succ n => omega
  refine ⟨n,hp,?_⟩
  intro k hk
  apply hn k
  simpa only [Agent109.Compat.palindrome_eq,Agent109.Compat.orbit_eq] using hk

theorem augmented_cycle_ordinary_consequence (b : Nat) (a : AugState) (es : List AugArc)
    (h : (augmentedGraph b).Chain a a es) (hne : es≠[]) :
    ∃ n : Nat, 0<n ∧ ∀ k, ¬Lychrel196.Palindrome (Lychrel196.orbit n k) :=
  decision_ordinary_consequence b ((decision_iff_augmented_cycle b).mpr ⟨a,es,h,hne⟩)

end PaperTemplateDecision

#print axioms PaperTemplateDecision.lengthBound_source
#print axioms PaperTemplateDecision.toList_chain
#print axioms PaperTemplateDecision.toList_totals
#print axioms PaperTemplateDecision.ofList_closed
#print axioms PaperTemplateDecision.ofList_totals
#print axioms PaperTemplateDecision.shorten_template_walk
#print axioms PaperTemplateDecision.bounded_acceptance_iff_short_walk
#print axioms PaperTemplateDecision.walk_prefix_budget
#print axioms PaperTemplateDecision.uniform_threshold_initial
#print axioms PaperTemplateDecision.uniform_threshold_bounds
#print axioms PaperTemplateDecision.uniformCertificate_accepted
#print axioms PaperTemplateDecision.source_threshold_certificate
#print axioms PaperTemplateDecision.vertex_bounded_cycle
#print axioms PaperTemplateDecision.cycleSearch_iff
#print axioms PaperTemplateDecision.mem_augStates
#print axioms PaperTemplateDecision.augStates_nodup
#print axioms PaperTemplateDecision.augEdges_nodup
#print axioms PaperTemplateDecision.augmented_graph_count
#print axioms PaperTemplateDecision.augmented_step_semantics
#print axioms PaperTemplateDecision.augmented_reset_semantics
#print axioms PaperTemplateDecision.augmented_cycle_has_reset
#print axioms PaperTemplateDecision.augmented_cycle_extract
#print axioms PaperTemplateDecision.short_walk_augmented_cycle
#print axioms PaperTemplateDecision.augmented_cycle_iff_short_walk
#print axioms PaperTemplateDecision.decision_iff_augmented_cycle
#print axioms PaperTemplateDecision.decision_iff_short_walk
#print axioms PaperTemplateDecision.decision_iff_checked
#print axioms PaperTemplateDecision.decision_false_iff
#print axioms PaperTemplateDecision.checked_iff_uniform_thresholds
#print axioms PaperTemplateDecision.decision_uniform_certificate
#print axioms PaperTemplateDecision.decision_ordinary_consequence
#print axioms PaperTemplateDecision.augmented_cycle_ordinary_consequence
