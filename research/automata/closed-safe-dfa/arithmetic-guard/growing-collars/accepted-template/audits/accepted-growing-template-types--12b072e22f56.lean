import P196.OriginalArithmeticGuard.AcceptedGrowingTemplate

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
open P196.OriginalArithmeticGuard.AcceptedGrowingTemplate

noncomputable section

example : ∀ (w : Agent107.FoldedTransducer.Word)
    (hr : Ready w),
  Ready (stepWord w) :=
  @P196.OriginalArithmeticGuard.AcceptedGrowingTemplate.ready_original_step

example : ∀ (u v : Agent107.FoldedTransducer.Word)
    (hu : Ready u) (hv : Ready v)
    (he : fullCoefficients u = fullCoefficients v),
  u = v :=
  @P196.OriginalArithmeticGuard.AcceptedGrowingTemplate.ready_word_eq_of_coefficients

example : ∀ {N : Nat} (M : DFA N) (a b h n : Nat),
  Prop :=
  @P196.OriginalArithmeticGuard.AcceptedGrowingTemplate.CounterAccepted

example : ∀ {N : Nat} (M : DFA N) (a b h n : Nat),
  M.accepts (afterNearFullWord a b h n) ↔ CounterAccepted M a b h n :=
  @P196.OriginalArithmeticGuard.AcceptedGrowingTemplate.counterAccepted_iff

example : ∀ {N : Nat} (M : DFA N)
    (v : Agent107.FoldedTransducer.Word) (a b h n : Nat),
  Prop :=
  @P196.OriginalArithmeticGuard.AcceptedGrowingTemplate.AcceptedTemplateImage

example : ∀ {N : Nat} (M : DFA N) (hs : Safe M)
    (v : Agent107.FoldedTransducer.Word) (a b h n : Nat)
    (hr : Ready v) (hv : M.accepts v) (hg : G v)
    (he : v = afterNearFullWord a b h n),
  AcceptedTemplateImage M v a b h n :=
  @P196.OriginalArithmeticGuard.AcceptedGrowingTemplate.accepted_template_of_eq

example : ∀ {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M)
    (v : Agent107.FoldedTransducer.Word) (a b h n : Nat)
    (p : AcceptedTemplateImage M v a b h n),
  Ready (stepWord v) ∧ M.accepts (stepWord v) ∧
      ¬ FiniteBad (stepWord v) :=
  @P196.OriginalArithmeticGuard.AcceptedGrowingTemplate.accepted_template_successor

example : ∀ {N : Nat} (M : DFA N)
    (v : Agent107.FoldedTransducer.Word) (a b h n : Nat)
    (p : AcceptedTemplateImage M v a b h n)
    (ha5 : 5 ≤ a) (ha9 : a ≤ 9) (hb5 : 5 ≤ b) (hb8 : b ≤ 8)
    (hh : h = 5 ∨ h = 7 ∨ h = 8) (hn : 0 < n),
  fullCoefficients (stepWord v) =
      Agent8.pair
        (expand (normalizeSegments (collarTemplate a b h).segments 0)
          (counter n)) :=
  @P196.OriginalArithmeticGuard.AcceptedGrowingTemplate.accepted_template_normalized

example : ∀ (a b h : Nat)
    (hr : Ready (afterNearFullWord a b h 0)),
  fullCoefficients (stepWord (afterNearFullWord a b h 0)) =
      Agent8.pair (Agent8.normalize
        [2 * a - 9, 2 * a, 2 * b + 1, lateCap b h,
          lateCap b h, 2 * b + 1, 2 * a, 2 * a - 9] 0) :=
  @P196.OriginalArithmeticGuard.AcceptedGrowingTemplate.zero_stock_original_step

example : ∀ {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M)
    (w : Agent107.FoldedTransducer.Word) (hr : Ready w) (hw : M.accepts w)
    (a h k : Nat) (hh : h = 5 ∨ h = 7 ∨ h = 8)
    (ha : h + 1 ≤ a) (ha9 : a ≤ 9)
    (himage : stepWord (GrowingCollarFamily.sourceWord a h k) = stepWord w),
  AcceptedTemplateImage M (stepWord (stepWord (stepWord w)))
      a (9 - a + h) h (2 * k) :=
  @P196.OriginalArithmeticGuard.AcceptedGrowingTemplate.accepted_same_image_upper_template

example : ∀ {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M)
    (v : Agent107.FoldedTransducer.Word) (m : Nat)
    (w : Agent107.FoldedTransducer.Word) (old : OddEntryProvenance M v m w)
    (hG : carry (columns w) (width w) = 1)
    (hn : (m - 2) % 2 = 1),
  OddEntryProvenance M v m w ∧
      AcceptedTemplateImage M (stepWord v)
        (nextColumns (columns w) (width w) 0)
        (nextColumns (columns w) (width w) (m - 1))
        (nextColumns (columns w) (width w) m / 2)
        (2 * ((m - 2) / 2)) :=
  @P196.OriginalArithmeticGuard.AcceptedGrowingTemplate.odd_entry_accepted_template

example : ∀ {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M)
    (v : Agent107.FoldedTransducer.Word) (m : Nat)
    (hv : H2 M v) (hshape : OddNearFull18At v m),
  ∃ w : Agent107.FoldedTransducer.Word,
      OddEntryProvenance M v m w ∧
      (carry (columns w) (width w) = 1 → (m - 2) % 2 = 1 →
        AcceptedTemplateImage M (stepWord v)
          (nextColumns (columns w) (width w) 0)
          (nextColumns (columns w) (width w) (m - 1))
          (nextColumns (columns w) (width w) m / 2)
          (2 * ((m - 2) / 2))) :=
  @P196.OriginalArithmeticGuard.AcceptedGrowingTemplate.H2_odd_template_entry

example : ∀ {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts (⟨[7], some 18⟩ : Agent107.FoldedTransducer.Word)),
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
              (2 * ((m - 2) / 2))) :=
  @P196.OriginalArithmeticGuard.AcceptedGrowingTemplate.original_accepted_template_normal_form

#print axioms P196.OriginalArithmeticGuard.AcceptedGrowingTemplate.ready_original_step
#print axioms P196.OriginalArithmeticGuard.AcceptedGrowingTemplate.ready_word_eq_of_coefficients
#print axioms P196.OriginalArithmeticGuard.AcceptedGrowingTemplate.counterAccepted_iff
#print axioms P196.OriginalArithmeticGuard.AcceptedGrowingTemplate.accepted_template_of_eq
#print axioms P196.OriginalArithmeticGuard.AcceptedGrowingTemplate.accepted_template_successor
#print axioms P196.OriginalArithmeticGuard.AcceptedGrowingTemplate.accepted_template_normalized
#print axioms P196.OriginalArithmeticGuard.AcceptedGrowingTemplate.zero_stock_original_step
#print axioms P196.OriginalArithmeticGuard.AcceptedGrowingTemplate.accepted_same_image_upper_template
#print axioms P196.OriginalArithmeticGuard.AcceptedGrowingTemplate.odd_entry_accepted_template
#print axioms P196.OriginalArithmeticGuard.AcceptedGrowingTemplate.H2_odd_template_entry
#print axioms P196.OriginalArithmeticGuard.AcceptedGrowingTemplate.original_accepted_template_normal_form

end
