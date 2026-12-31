import P196.OriginalArithmeticGuard.LiteralAgent8Bridge
import P196.OriginalArithmeticGuard.GrowingCollarUniformView
import P196.OriginalArithmeticGuard.CanonicalGrowingEntry

/-!
Exact accepted-language transport to the SAME one-counter collar template.
The accepted predecessor is the original H2 witness. A canonical source is
used only through equality of its first image; its acceptance is not assumed.
The counter statement evaluates the original finite DFA M. No closure of the
collar-template family, renewal edge, or universal arrival is asserted.
Positive-stock normalization and the zero-stock literal boundary are separate.
SOURCE_ONLY_NOT_COMPILED.
-/
namespace P196.OriginalArithmeticGuard.AcceptedGrowingTemplate

open DecimalDigits FoldedDecimal
open Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
open PaperUniformTemplates
open P196.OriginalArithmeticGuard
open P196.OriginalArithmeticGuard.LiteralAgent8Bridge
open P196.OriginalArithmeticGuard.GrowingCollarThirdStep
open P196.OriginalArithmeticGuard.GrowingCollarUniformView
open P196.OriginalArithmeticGuard.OddNearFullFirstEdge
open P196.OriginalArithmeticGuard.OddTwoStepNormalForm
open P196.OriginalArithmeticGuard.TwoStepRefinement
open P196.OriginalArithmeticGuard.CanonicalGrowingEntry

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem ready_original_step (w : Agent107.FoldedTransducer.Word)
    (hr : Ready w) : Ready (stepWord w) :=
  ready_foldPrefix (NormalizationBridge.admissible_next
    (columns w) (width w) (ready_admissible hr))

/-- Literal coefficient equality determines the SAME Ready folded word. -/
theorem ready_word_eq_of_coefficients
    (u v : Agent107.FoldedTransducer.Word)
    (hu : Ready u) (hv : Ready v)
    (he : fullCoefficients u = fullCoefficients v) : u = v := by
  calc
    u = foldPrefix (width u) (columns u) := (ready_fold hu).symm
    _ = foldPrefix (width v) (columns v) := by
      simp only [width, columns, he]
    _ = v := ready_fold hv

/-- A concrete state predicate of the original finite DFA, with one counter. -/
def CounterAccepted {N : Nat} (M : DFA N) (a b h n : Nat) : Prop :=
  M.final
    (M.run
      (M.run (M.run M.start [2 * a - 9, 2 * a])
        (List.replicate n 18))
      [2 * b + 1, lateCap b h]) none = true

theorem counterAccepted_iff {N : Nat} (M : DFA N) (a b h n : Nat) :
    M.accepts (afterNearFullWord a b h n) ↔ CounterAccepted M a b h n := by
  change
    M.final (M.run M.start
      (([2 * a - 9, 2 * a] ++ List.replicate n 18) ++
        [2 * b + 1, lateCap b h])) none = true ↔ _
  unfold CounterAccepted
  rw [M.run_append, M.run_append]

/-- All clauses concern the SAME accepted original word v. -/
def AcceptedTemplateImage {N : Nat} (M : DFA N)
    (v : Agent107.FoldedTransducer.Word) (a b h n : Nat) : Prop :=
  v = afterNearFullWord a b h n ∧
  Ready v ∧ M.accepts v ∧ G v ∧ ¬ FiniteBad v ∧
  (collarTemplate a b h).word (counter n) = fullCoefficients v ∧
  CounterAccepted M a b h n ∧
  fullCoefficients (stepWord v) =
    Agent8.stepWord ((collarTemplate a b h).word (counter n))

theorem accepted_template_of_eq {N : Nat} (M : DFA N) (hs : Safe M)
    (v : Agent107.FoldedTransducer.Word) (a b h n : Nat)
    (hr : Ready v) (hv : M.accepts v) (hg : G v)
    (he : v = afterNearFullWord a b h n) :
    AcceptedTemplateImage M v a b h n := by
  have ht : (collarTemplate a b h).word (counter n) = fullCoefficients v :=
    (template_fullCoefficients a b h n).trans
      (congrArg fullCoefficients he).symm
  have hcounter : CounterAccepted M a b h n := by
    apply (counterAccepted_iff M a b h n).mp
    rw [← he]
    exact hv
  have hbad : ¬ FiniteBad v := by
    intro hb
    exact (ready_bad_rejected M hs hr hb) hv
  refine ⟨he, hr, hv, hg, hbad, ht, hcounter, ?_⟩
  rw [fullCoefficients_stepWord v hr, ← ht]

/-- No membership of the next word in this collar family is inferred. -/
theorem accepted_template_successor {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M)
    (v : Agent107.FoldedTransducer.Word) (a b h n : Nat)
    (p : AcceptedTemplateImage M v a b h n) :
    Ready (stepWord v) ∧ M.accepts (stepWord v) ∧
      ¬ FiniteBad (stepWord v) := by
  have hr := ready_original_step v p.2.1
  have ha := ready_step_accepted M hc p.2.1 p.2.2.1
  refine ⟨hr, ha, ?_⟩
  intro hb
  exact (ready_bad_rejected M hs hr hb) ha

/-- The existing positive-stock normalizer computes the SAME next image. -/
theorem accepted_template_normalized {N : Nat} (M : DFA N)
    (v : Agent107.FoldedTransducer.Word) (a b h n : Nat)
    (p : AcceptedTemplateImage M v a b h n)
    (ha5 : 5 ≤ a) (ha9 : a ≤ 9) (hb5 : 5 ≤ b) (hb8 : b ≤ 8)
    (hh : h = 5 ∨ h = 7 ∨ h = 8) (hn : 0 < n) :
    fullCoefficients (stepWord v) =
      Agent8.pair
        (expand (normalizeSegments (collarTemplate a b h).segments 0)
          (counter n)) := by
  calc
    fullCoefficients (stepWord v) =
        Agent8.stepWord (fullCoefficients v) :=
      fullCoefficients_stepWord v p.2.1
    _ = Agent8.stepWord (fullCoefficients (afterNearFullWord a b h n)) :=
      congrArg Agent8.stepWord (congrArg fullCoefficients p.1)
    _ = _ := literal_Agent8_step a b h n ha5 ha9 hb5 hb8 hh hn

/-- Empty stock uses the actual eight-column word, not positive-segment
normalization. Terminal overflow stays inside Agent8.normalize. -/
theorem zero_stock_original_step (a b h : Nat)
    (hr : Ready (afterNearFullWord a b h 0)) :
    fullCoefficients (stepWord (afterNearFullWord a b h 0)) =
      Agent8.pair (Agent8.normalize
        [2 * a - 9, 2 * a, 2 * b + 1, lateCap b h,
          lateCap b h, 2 * b + 1, 2 * a, 2 * a - 9] 0) := by
  rw [fullCoefficients_stepWord (afterNearFullWord a b h 0) hr]
  rfl

/-- Propagation starts from w, not from acceptance of the canonical source. -/
theorem accepted_same_image_upper_template {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M)
    (w : Agent107.FoldedTransducer.Word) (hr : Ready w) (hw : M.accepts w)
    (a h k : Nat) (hh : h = 5 ∨ h = 7 ∨ h = 8)
    (ha : h + 1 ≤ a) (ha9 : a ≤ 9)
    (himage : stepWord (GrowingCollarFamily.sourceWord a h k) = stepWord w) :
    AcceptedTemplateImage M (stepWord (stepWord (stepWord w)))
      a (9 - a + h) h (2 * k) := by
  rcases upper_three_steps a h k hh ha ha9 with
    ⟨_, _, hthree, _, hrAfter, hgAfter, _, _⟩
  have he : stepWord (stepWord (stepWord w)) =
      afterNearFullWord a (9 - a + h) h (2 * k) :=
    (congrArg (fun z : Agent107.FoldedTransducer.Word =>
      stepWord (stepWord z)) himage).symm.trans hthree
  have hr1 := ready_original_step w hr
  have hr2 := ready_original_step (stepWord w) hr1
  have hw1 := ready_step_accepted M hc hr hw
  have hw2 := ready_step_accepted M hc hr1 hw1
  have hw3 := ready_step_accepted M hc hr2 hw2
  apply accepted_template_of_eq M hs _ a (9 - a + h) h (2 * k)
  · rw [he]
    exact hrAfter
  · exact hw3
  · rw [he]
    exact hgAfter
  · exact he

/-- Every parameter comes from the SAME actual H2 predecessor. -/
theorem odd_entry_accepted_template {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M)
    (v : Agent107.FoldedTransducer.Word) (m : Nat)
    (w : Agent107.FoldedTransducer.Word) (old : OddEntryProvenance M v m w)
    (hG : carry (columns w) (width w) = 1)
    (hn : (m - 2) % 2 = 1) :
    OddEntryProvenance M v m w ∧
      AcceptedTemplateImage M (stepWord v)
        (nextColumns (columns w) (width w) 0)
        (nextColumns (columns w) (width w) (m - 1))
        (nextColumns (columns w) (width w) m / 2)
        (2 * ((m - 2) / 2)) := by
  let a := nextColumns (columns w) (width w) 0
  let b := nextColumns (columns w) (width w) (m - 1)
  let c := nextColumns (columns w) (width w) m
  let n := m - 2
  have ha9 : a ≤ 9 := old.first_edge.prior.head_bound
  have hb8 : b ≤ 8 := old.first_edge.prior.inner_bound
  have hcaps : UpperCaps a b c := old.first_edge.growing_caps hn hG
  have hp : (c / 2 = 5 ∨ c / 2 = 7 ∨ c / 2 = 8) ∧
      c / 2 + 1 ≤ a ∧ 9 - a + c / 2 = b := by
    rcases hcaps with ⟨hsum, hcenter⟩ | ⟨hsum, hcenter⟩ | ⟨hsum, hcenter⟩ <;>
      omega
  rcases hp with ⟨hh, ha, hab⟩
  rcases provenance_canonical_middle M v m w old hG with
    ⟨_, _, _, _, himage, _⟩
  change stepWord (canonicalSource a c n) = stepWord w at himage
  have hne : n % 2 ≠ 0 := by
    dsimp only [n]
    omega
  have himage' : stepWord (GrowingCollarFamily.sourceWord a (c / 2) (n / 2)) =
      stepWord w := by
    simpa only [canonicalSource, if_neg hne] using himage
  have ht := accepted_same_image_upper_template M hc hs w
    old.source_ready old.source_accepted a (c / 2) (n / 2) hh ha ha9 himage'
  refine ⟨old, ?_⟩
  change AcceptedTemplateImage M (stepWord v) a b (c / 2) (2 * (n / 2))
  simpa only [old.image, hab] using ht

/-- Original H2 membership supplies the accepted witness, with no new
entry, width, or canonical-source-acceptance premise. -/
theorem H2_odd_template_entry {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M)
    (v : Agent107.FoldedTransducer.Word) (m : Nat)
    (hv : H2 M v) (hshape : OddNearFull18At v m) :
    ∃ w : Agent107.FoldedTransducer.Word,
      OddEntryProvenance M v m w ∧
      (carry (columns w) (width w) = 1 → (m - 2) % 2 = 1 →
        AcceptedTemplateImage M (stepWord v)
          (nextColumns (columns w) (width w) 0)
          (nextColumns (columns w) (width w) (m - 1))
          (nextColumns (columns w) (width w) m / 2)
          (2 * ((m - 2) / 2))) := by
  obtain ⟨w, old⟩ := H2_odd_entry_provenance M hc hs v m hv hshape
  exact ⟨w, old, fun hG hn =>
    (odd_entry_accepted_template M hc hs v m w old hG hn).2⟩

/-- A necessary concrete template-state condition in the original normal
form. This neither forces odd entry nor proves template-family closure. -/
theorem original_accepted_template_normal_form {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts (⟨[7], some 18⟩ : Agent107.FoldedTransducer.Word)) :
    ∃ K : Nat, ∃ P : DFA K,
      Closed P ∧ Safe P ∧
      P.accepts (⟨[7], some 18⟩ : Agent107.FoldedTransducer.Word) ∧
      (∀ v : Agent107.FoldedTransducer.Word, P.accepts v ↔ H2 M v) ∧
      (∀ v : Agent107.FoldedTransducer.Word, P.accepts v →
        Ready v ∧ G v ∧ ¬ NearFull18 v) ∧
      ∀ (v : Agent107.FoldedTransducer.Word) (m : Nat),
        P.accepts v → OddNearFull18At v m →
        ∃ w : Agent107.FoldedTransducer.Word,
          OddEntryProvenance M v m w ∧
          (carry (columns w) (width w) = 1 → (m - 2) % 2 = 1 →
            AcceptedTemplateImage M (stepWord v)
              (nextColumns (columns w) (width w) 0)
              (nextColumns (columns w) (width w) (m - 1))
              (nextColumns (columns w) (width w) m / 2)
              (2 * ((m - 2) / 2))) := by
  obtain ⟨K, P, hcP, hsP, hseedP, hP, hgood, _⟩ :=
    original_odd_two_step_normal_form M hc hs hseed
  refine ⟨K, P, hcP, hsP, hseedP, hP, hgood, ?_⟩
  intro v m hv hshape
  exact H2_odd_template_entry M hc hs v m ((hP v).mp hv) hshape

#print axioms ready_original_step
#print axioms ready_word_eq_of_coefficients
#print axioms counterAccepted_iff
#print axioms accepted_template_of_eq
#print axioms accepted_template_successor
#print axioms accepted_template_normalized
#print axioms zero_stock_original_step
#print axioms accepted_same_image_upper_template
#print axioms odd_entry_accepted_template
#print axioms H2_odd_template_entry
#print axioms original_accepted_template_normal_form

end P196.OriginalArithmeticGuard.AcceptedGrowingTemplate
