import P196.OriginalArithmeticGuard.EvenCollarBinaryLifts
import P196.OriginalArithmeticGuard.CanonicalEntryProvenance

/-! Arbitrary binary even lifts retain the original guarded entry provenance.
The same C, v, m and literal first image are preserved. No entry existence
or actual cofinal occurrence is asserted. -/
namespace P196.OriginalArithmeticGuard.EvenBinaryEntryProvenance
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
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem guarded_mod3_ne (w : Word) (hg : G w) : V w % 3 ≠ 0 := by
  rcases hg with hseed | hsecond | hres
  · subst w
    decide
  · subst w
    decide
  · exact ((residue33_iff_dvd11_not_mod3 (V w)).mp hres).2

theorem center_none_dvd11 (w : Word) (hc : w.center = none) :
    11 ∣ V w := by
  have hNone := value_mod33_equals_foldedResidue33 w
  simp only [foldedResidue33, hc] at hNone
  have hv11 := Nat.mod_mod_of_dvd (V w) (by decide : 11 ∣ 33)
  have hr11 := Nat.mod_mod_of_dvd
    (11 * pairMod33 w.pairs) (by decide : 11 ∣ 33)
  rw [hNone, hr11] at hv11
  have hz : (11 * pairMod33 w.pairs) % 11 = 0 := by omega
  rw [hz] at hv11
  rw [Nat.dvd_iff_mod_eq_zero]
  omega

/-- Inverse numeric guard for an even-width Ready predecessor. -/
theorem center_none_guard_of_image (w : Word) (hr : Ready w)
    (hc : w.center = none) (hg : G (stepWord w)) : G w := by
  have hTarget := guarded_mod3_ne (stepWord w) hg
  apply Or.inr
  apply Or.inr
  apply (residue33_iff_dvd11_not_mod3 (V w)).mpr
  refine ⟨center_none_dvd11 w hc, ?_⟩
  intro hZero
  have hSem := value_stepWord w hr
  have hStep3 := congrArg (fun n : Nat => n % 3)
    (Lychrel196.step_mod9 (V w))
  simp only [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)] at hStep3
  omega

theorem same_image_center_none_guard (w z : Word)
    (hw : Ready w) (hz : Ready z) (hc : w.center = none)
    (he : stepWord w = stepWord z) (hg : G z) : G w := by
  apply center_none_guard_of_image w hw hc
  rw [he]
  exact G_stepWord z hz hg

/-- The literal high outer coefficient forces actual final carry1. -/
theorem ready_high_head_growing (w : Word) (hr : Ready w)
    (hhead : 10 ≤ columns w 0) :
    carry (columns w) (width w) = 1 := by
  have ha := ready_admissible hr
  have hpos := ha.1
  have he := column_equation (columns w) (width w - 1)
  have hIndex : width w - 1 + 1 = width w := by omega
  rw [hIndex] at he
  have ho := output_bounded (columns w) (width w - 1)
  have hb := carry_bounded (columns w) (width w) ha.2.2.1
    (width w) (by omega)
  have hsym := ha.2.2.2.1 0 ha.1
  simp only [Nat.sub_zero] at hsym
  omega

theorem binary_source_guarded (a h : Nat) (blocks : List (Bool × Bool))
    (ha0 : 1 ≤ a) (ha8 : a ≤ 8) (hh0 : 1 ≤ h) (hh8 : h ≤ 8)
    (hb3 : (a + h) % 3 ≠ 0) :
    G (EvenCollarBinaryLifts.sourceWord a h blocks) := by
  exact same_image_center_none_guard
    (EvenCollarBinaryLifts.sourceWord a h blocks)
    (EvenCollarFamily.sourceWord a h blocks.length)
    (EvenCollarBinaryLifts.source_ready_step a h blocks ha0 ha8 hh0 hh8).1
    (EvenCollarFamily.source_ready_step a h blocks.length ha0 (by omega) hh8).1
    rfl (EvenCollarBinaryLifts.source_same_image a h blocks ha0 ha8 hh0 hh8)
    (EvenCollarFamily.source_guarded a h blocks.length ha0 (by omega) hh8 hb3)

/-- Every independently chosen binary block has full original provenance. -/
theorem binary_entry_provenance {N : Nat} (C : DFA N)
    (hsat : SafeImageSaturated C) (v : Word) (m a h : Nat)
    (blocks : List (Bool × Bool))
    (ha0 : 1 ≤ a) (ha8 : a ≤ 8) (hh0 : 1 ≤ h) (hh8 : h ≤ 8)
    (old : OddEntryProvenance C v m
      (EvenCollarFamily.sourceWord a h blocks.length)) :
    OddEntryProvenance C v m
      (EvenCollarBinaryLifts.sourceWord a h blocks) := by
  have hz := (EvenCollarBinaryLifts.source_ready_step
    a h blocks ha0 ha8 hh0 hh8).1
  have he := EvenCollarBinaryLifts.source_same_image
    a h blocks ha0 ha8 hh0 hh8
  have haz := EvenCollarBinaryLifts.saturated_accepts_lift
    C hsat a h blocks ha0 ha8 hh0 hh8 old.source_accepted
  have hg := same_image_center_none_guard
    (EvenCollarBinaryLifts.sourceWord a h blocks)
    (EvenCollarFamily.sourceWord a h blocks.length)
    hz old.source_ready rfl he old.source_guarded
  have hGz := ready_high_head_growing
    (EvenCollarBinaryLifts.sourceWord a h blocks) hz
    (by rw [EvenCollarBinaryLifts.source_head]; omega)
  have hGw := EvenCollarFamily.source_last_carry
    a h blocks.length ha0 (by omega) hh8
  exact same_growing_image_provenance C v m
    (EvenCollarFamily.sourceWord a h blocks.length)
    (EvenCollarBinaryLifts.sourceWord a h blocks)
    old hz haz hg hGw hGz he

theorem binary_even_caps_provenance {N : Nat} (C : DFA N)
    (hsat : SafeImageSaturated C) (v : Word) (m a b c : Nat)
    (hc : EvenGrowingCaps a b c) (blocks : List (Bool × Bool))
    (old : OddEntryProvenance C v m
      (EvenCollarFamily.sourceWord a (c / 2) blocks.length)) :
    OddEntryProvenance C v m
      (EvenCollarBinaryLifts.sourceWord a (c / 2) blocks) := by
  have hp : 1 ≤ a ∧ a ≤ 8 ∧ 1 ≤ c / 2 ∧ c / 2 ≤ 8 := by
    rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
  exact binary_entry_provenance C hsat v m a (c / 2) blocks
    hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 old

#print axioms guarded_mod3_ne
#print axioms center_none_dvd11
#print axioms center_none_guard_of_image
#print axioms same_image_center_none_guard
#print axioms ready_high_head_growing
#print axioms binary_source_guarded
#print axioms binary_entry_provenance
#print axioms binary_even_caps_provenance

end P196.OriginalArithmeticGuard.EvenBinaryEntryProvenance
