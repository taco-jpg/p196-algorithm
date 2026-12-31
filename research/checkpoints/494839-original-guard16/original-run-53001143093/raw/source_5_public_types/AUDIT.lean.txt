import P196.OriginalArithmeticGuard.EvenBinaryEntryProvenance

namespace P196.OriginalArithmeticGuard.EvenBinaryEntryProvenance.ImportedPublicTypes
open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage
open P196.OriginalArithmeticGuard
open P196.OriginalArithmeticGuard.OddTwoStepNormalForm
open P196.OriginalArithmeticGuard.SelfSaturatedCanonicalInvariant
open P196.OriginalArithmeticGuard.CanonicalEntryProvenance
open P196.OriginalArithmeticGuard.OddNearFullAllParity (EvenGrowingCaps)
set_option autoImplicit false
set_option Elab.async false

example : ∀ (w : Word) (hg : G w),
  V w % 3 ≠ 0 :=
  P196.OriginalArithmeticGuard.EvenBinaryEntryProvenance.guarded_mod3_ne

example : ∀ (w : Word) (hc : w.center = none),
  11 ∣ V w :=
  P196.OriginalArithmeticGuard.EvenBinaryEntryProvenance.center_none_dvd11

example : ∀ (w : Word) (hr : Ready w)
    (hc : w.center = none) (hg : G (stepWord w)),
  G w :=
  P196.OriginalArithmeticGuard.EvenBinaryEntryProvenance.center_none_guard_of_image

example : ∀ (w z : Word)
    (hw : Ready w) (hz : Ready z) (hc : w.center = none)
    (he : stepWord w = stepWord z) (hg : G z),
  G w :=
  P196.OriginalArithmeticGuard.EvenBinaryEntryProvenance.same_image_center_none_guard

example : ∀ (w : Word) (hr : Ready w)
    (hhead : 10 ≤ columns w 0),
  carry (columns w) (width w) = 1 :=
  P196.OriginalArithmeticGuard.EvenBinaryEntryProvenance.ready_high_head_growing

example : ∀ (a h : Nat) (blocks : List (Bool × Bool))
    (ha0 : 1 ≤ a) (ha8 : a ≤ 8) (hh0 : 1 ≤ h) (hh8 : h ≤ 8)
    (hb3 : (a + h) % 3 ≠ 0),
  G (EvenCollarBinaryLifts.sourceWord a h blocks) :=
  P196.OriginalArithmeticGuard.EvenBinaryEntryProvenance.binary_source_guarded

example : ∀ {N : Nat} (C : DFA N)
    (hsat : SafeImageSaturated C) (v : Word) (m a h : Nat)
    (blocks : List (Bool × Bool))
    (ha0 : 1 ≤ a) (ha8 : a ≤ 8) (hh0 : 1 ≤ h) (hh8 : h ≤ 8)
    (old : OddEntryProvenance C v m
      (EvenCollarFamily.sourceWord a h blocks.length)),
  OddEntryProvenance C v m
      (EvenCollarBinaryLifts.sourceWord a h blocks) :=
  P196.OriginalArithmeticGuard.EvenBinaryEntryProvenance.binary_entry_provenance

example : ∀ {N : Nat} (C : DFA N)
    (hsat : SafeImageSaturated C) (v : Word) (m a b c : Nat)
    (hc : EvenGrowingCaps a b c) (blocks : List (Bool × Bool))
    (old : OddEntryProvenance C v m
      (EvenCollarFamily.sourceWord a (c / 2) blocks.length)),
  OddEntryProvenance C v m
      (EvenCollarBinaryLifts.sourceWord a (c / 2) blocks) :=
  P196.OriginalArithmeticGuard.EvenBinaryEntryProvenance.binary_even_caps_provenance

#print axioms P196.OriginalArithmeticGuard.EvenBinaryEntryProvenance.guarded_mod3_ne
#print axioms P196.OriginalArithmeticGuard.EvenBinaryEntryProvenance.center_none_dvd11
#print axioms P196.OriginalArithmeticGuard.EvenBinaryEntryProvenance.center_none_guard_of_image
#print axioms P196.OriginalArithmeticGuard.EvenBinaryEntryProvenance.same_image_center_none_guard
#print axioms P196.OriginalArithmeticGuard.EvenBinaryEntryProvenance.ready_high_head_growing
#print axioms P196.OriginalArithmeticGuard.EvenBinaryEntryProvenance.binary_source_guarded
#print axioms P196.OriginalArithmeticGuard.EvenBinaryEntryProvenance.binary_entry_provenance
#print axioms P196.OriginalArithmeticGuard.EvenBinaryEntryProvenance.binary_even_caps_provenance

end P196.OriginalArithmeticGuard.EvenBinaryEntryProvenance.ImportedPublicTypes
