import P196.Certificates.Returns.UniformTemplates.Growth
import P196.Certificates.Returns.UniformTemplates.AugPaths
import P196.Certificates.Returns.UniformTemplates.SourceLengths

/-! REPORT201 Theorem201.6: complete decision of the stated bounded
uniform-translation class, using the source's explicit finite reset graph.
No successful graph, particular decimal seed, or statement about196 is asserted. -/

namespace PaperUniformTemplates

theorem finite_template_decision {r : Nat} (B H D : Nat) (hr : 0<r) (hH : 0<H) :
    boundedDecision r B H D false=true ↔ OrdinaryWithin r B H D :=
  (boundedDecision_iff B H D hH false).trans (ordinary_within_iff_return B H D hr hH).symm

theorem finite_all_band_decision {r : Nat} (B H D : Nat) (hr : 0<r) (hH : 0<H) :
    boundedDecision r B H D true=true ↔ AllOrdinaryWithin r B H D :=
  (boundedDecision_iff B H D hH true).trans (all_ordinary_iff_return B H D hr hH).symm

theorem finite_template_rejection {r : Nat} (B H D : Nat) (hr : 0<r) (hH : 0<H) :
    boundedDecision r B H D false=false ↔ ¬OrdinaryWithin r B H D := by
  constructor
  · intro hf he
    have ht:=(finite_template_decision B H D hr hH).mpr he
    rw [hf] at ht
    cases ht
  · intro hn
    cases he : boundedDecision r B H D false with
    | false => rfl
    | true => exact False.elim (hn ((finite_template_decision B H D hr hH).mp he))

theorem finite_all_band_rejection {r : Nat} (B H D : Nat) (hr : 0<r) (hH : 0<H) :
    boundedDecision r B H D true=false ↔ ¬AllOrdinaryWithin r B H D := by
  constructor
  · intro hf he
    have ht:=(finite_all_band_decision B H D hr hH).mpr he
    rw [hf] at ht
    cases ht
  · intro hn
    cases he : boundedDecision r B H D true with
    | false => rfl
    | true => exact False.elim (hn ((finite_all_band_decision B H D hr hH).mp he))

/-- This instance runs the explicit finite graph, not classical choice. -/
def ordinaryWithinDecidable (r B H D : Nat) (hr : 0<r) (hH : 0<H) :
    Decidable (OrdinaryWithin r B H D) :=
  if h : boundedDecision r B H D false=true then isTrue ((finite_template_decision B H D hr hH).mp h)
  else isFalse (fun he=>h ((finite_template_decision B H D hr hH).mpr he))

/-- The same explicit construction decides growth of every independent band. -/
def allOrdinaryWithinDecidable (r B H D : Nat) (hr : 0<r) (hH : 0<H) :
    Decidable (AllOrdinaryWithin r B H D) :=
  if h : boundedDecision r B H D true=true then isTrue ((finite_all_band_decision B H D hr hH).mp h)
  else isFalse (fun he=>h ((finite_all_band_decision B H D hr hH).mpr he))

theorem source_cycle_realization {r : Nat} (B H D : Nat) (hr : 0<r) (hH : 0<H)
    (all : Bool) (s : Template r) (es : List (Edge r)) (hg : GrowingWalk B H D all s es) :
    ∃ n,0<n ∧ Agent109.pairWord n=s.word (fun _=>H+D*es.length) ∧
      (∀ t,Agent109.pairWord (Lychrel196.orbit n t)=
        (cycleControl es t).word (cycleCounter H D es t)) ∧
      Lychrel196.IsLychrel (Lychrel196.step n) := by
  have hp:=List.length_pos_iff.mpr hg.2.1
  let T:=repeatTrace B H D hH s es hg.1 hp hg.2.2.1
  obtain ⟨n,hn,he,hs⟩:=T.ordinary_realization hr hH
  have h0:=he 0
  change Agent109.pairWord n=(cycleControl es 0).word (cycleCounter H D es 0) at h0
  rw [cycleControl_initial B H D s es hg.1 hp] at h0
  have hx : cycleCounter H D es 0=(fun _=>H+D*es.length) := funext (cycleCounter_initial H D es)
  rw [hx] at h0
  exact ⟨n,hn,h0,he,hs⟩

theorem successful_decision_seed {r : Nat} (B H D : Nat) (hr : 0<r) (hH : 0<H)
    (hd : boundedDecision r B H D false=true) :
    ∃ m,0<m ∧ ∀ t,¬Lychrel196.Palindrome (Lychrel196.orbit m t) := by
  obtain ⟨s,es,hg⟩:=(boundedDecision_iff B H D hH false).mp hd
  obtain ⟨n,hn,_,_,hs⟩:=source_cycle_realization B H D hr hH false s es hg
  refine ⟨Lychrel196.step n,?_,hs⟩
  simp only [Lychrel196.step]
  omega

end PaperUniformTemplates

#print axioms PaperUniformTemplates.increasing_pair
#print axioms PaperUniformTemplates.finite_control_distinct_increasing_pair
#print axioms PaperUniformTemplates.equalityFormula_spec
#print axioms PaperUniformTemplates.tripleFormula_spec
#print axioms PaperUniformTemplates.pair_equals_iff_no_mismatch
#print axioms PaperUniformTemplates.pairWordTest_spec
#print axioms PaperUniformTemplates.safeWordTest_spec
#print axioms PaperUniformTemplates.uniform_normalization
#print axioms PaperUniformTemplates.normalizeSegments_width
#print axioms PaperUniformTemplates.Template.segments_expand
#print axioms PaperUniformTemplates.Template.word_length
#print axioms PaperUniformTemplates.Template.segments_positive
#print axioms PaperUniformTemplates.Template.fixedColumns_bound
#print axioms PaperUniformTemplates.Template.normalized_segment_bound
#print axioms PaperUniformTemplates.Template.input_length_form
#print axioms PaperUniformTemplates.Template.output_length_form
#print axioms PaperUniformTemplates.Template.overflow_actual
#print axioms PaperUniformTemplates.Template.scalar_length_iff
#print axioms PaperUniformTemplates.Template.uniform_length_balance
#print axioms PaperUniformTemplates.Template.safeTest_spec
#print axioms PaperUniformTemplates.Template.uniformTest_spec
#print axioms PaperUniformTemplates.mem_templates
#print axioms PaperUniformTemplates.templates_length
#print axioms PaperUniformTemplates.templates_nodup
#print axioms PaperUniformTemplates.mem_vertices
#print axioms PaperUniformTemplates.edges_bound
#print axioms PaperUniformTemplates.graph_exact
#print axioms PaperUniformTemplates.Template.digit_realization
#print axioms PaperUniformTemplates.Template.ordinary_realization
#print axioms PaperUniformTemplates.Template.safe_ordinary
#print axioms PaperUniformTemplates.Template.uniform_ordinary
#print axioms PaperUniformTemplates.lengthBound_source
#print axioms PaperUniformTemplates.shorten_growing_walk
#print axioms PaperUniformTemplates.decideGrowing_iff
#print axioms PaperUniformTemplates.Trace.word_step
#print axioms PaperUniformTemplates.Trace.growing_return
#print axioms PaperUniformTemplates.Trace.ordinary_realization
#print axioms PaperUniformTemplates.cycleCounter_step
#print axioms PaperUniformTemplates.cycleCounter_initial
#print axioms PaperUniformTemplates.cycleCounter_laps
#print axioms PaperUniformTemplates.ordinary_within_iff_return
#print axioms PaperUniformTemplates.Trace.all_growing_return
#print axioms PaperUniformTemplates.positive_repeat_diverges
#print axioms PaperUniformTemplates.all_ordinary_iff_return
#print axioms PaperUniformTemplates.augStates_nodup
#print axioms PaperUniformTemplates.augmented_graph_count
#print axioms PaperUniformTemplates.augmented_step_semantics
#print axioms PaperUniformTemplates.augmented_reset_semantics
#print axioms PaperUniformTemplates.augmented_cycle_has_reset
#print axioms PaperUniformTemplates.augmented_cycle_extract
#print axioms PaperUniformTemplates.short_walk_augmented_cycle
#print axioms PaperUniformTemplates.augmented_cycle_iff_short_walk
#print axioms PaperUniformTemplates.boundedDecision_iff
#print axioms PaperUniformTemplates.finite_template_decision
#print axioms PaperUniformTemplates.finite_all_band_decision
#print axioms PaperUniformTemplates.finite_template_rejection
#print axioms PaperUniformTemplates.finite_all_band_rejection
#print axioms PaperUniformTemplates.source_cycle_realization
#print axioms PaperUniformTemplates.successful_decision_seed
