import P196.Direct196Nongrowth.CorrectedGrowthImage

/-! SOURCE_ONLY_UNCOMPILED.
A nonempty zero-inlet nine-prefix in the original nongrowing image can
occur at this return only when u r = 4 and its following reflected carry
is zero. The exceptional carry branch retains the entire prefix condition.
No following guard or inherited three-nongrowth reset is assumed. -/
namespace P196.Direct196Nongrowth.NongrowingFourRippleIsolation

open DecimalDigits FoldedDecimal
open P196.Direct196Nongrowth.CorrectedGrowthImage
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def FourRippleIsolation (u w : Nat → Nat) (L r K : Nat) : Prop :=
  (∀ i, 1 ≤ i → i < K →
    ((carry w i = carry (nextColumns u L) (r + i) ∧
        ¬ ZeroNinePrefix (nextColumns u L) r i) ∨
     (u r = 4 ∧ carry u (L - (r + 1)) = 0 ∧
        carry w i = 1 ∧ carry (nextColumns u L) (r + i) = 0 ∧
        ZeroNinePrefix (nextColumns u L) r i))) ∧
  ((u r ≠ 4 ∨ carry u (L - (r + 1)) ≠ 0) →
    ∀ i, 1 ≤ i → i < K →
      carry w i = carry (nextColumns u L) (r + i))

private theorem small_nongrowing_image
    (u : Nat → Nat) (L r : Nat)
    (hu : Admissible L u) (hRoom : r < L)
    (hUZero : carry u L = 0) (hLow : carry u r = 1)
    (hSmall : u r ≤ 8) :
    nextColumns u L r = 2 * u r + 1 + carry u (L - (r + 1)) := by
  have hBit := carry_bounded u L hu.2.2.1
    (L - (r + 1)) (Nat.sub_le _ _)
  have hIndex : L - 1 - r = L - (r + 1) := by omega
  have hEmit := folded_emission_no_overflow u L r hRoom hu.2.2.2.1 hUZero
  rw [hIndex, hLow] at hEmit
  have hLowMod : (u r + 1) % 10 = u r + 1 :=
    Nat.mod_eq_of_lt (by omega)
  have hBackMod :
      (u r + carry u (L - (r + 1))) % 10 =
        u r + carry u (L - (r + 1)) :=
    Nat.mod_eq_of_lt (by omega)
  rw [hLowMod, hBackMod] at hEmit
  omega

private theorem nine_image_forces_four
    (value bit : Nat) (hBit : bit ≤ 1)
    (hNine : 9 = 2 * value + 1 + bit) :
    value = 4 ∧ bit = 0 := by
  omega

private theorem nonempty_zero_nine_prefix_phase
    (u : Nat → Nat) (L r i : Nat)
    (hu : Admissible L u) (hRoom : r < L)
    (hUZero : carry u L = 0) (hLow : carry u r = 1)
    (hSmall : u r ≤ 8) (hPositive : 1 ≤ i)
    (hPrefix : ZeroNinePrefix (nextColumns u L) r i) :
    u r = 4 ∧ carry u (L - (r + 1)) = 0 := by
  have hImage := small_nongrowing_image u L r hu hRoom hUZero hLow hSmall
  have hNine : nextColumns u L r = 9 := by
    have hFirst := hPrefix.2 0 (by omega)
    simpa only [Nat.add_zero] using hFirst
  have hBit := carry_bounded u L hu.2.2.1
    (L - (r + 1)) (Nat.sub_le _ _)
  have hEquation : 9 = 2 * u r + 1 + carry u (L - (r + 1)) :=
    hNine.symm.trans hImage
  exact nine_image_forces_four (u r) (carry u (L - (r + 1)))
    hBit hEquation

theorem nongrowing_four_ripple_isolation
    (u w : Nat → Nat) (L r K : Nat)
    (hu : Admissible L u) (hRoom : r < L)
    (hUZero : carry u L = 0) (hLow : carry u r = 1)
    (hSmall : u r ≤ 8)
    (hImage : GrowthImageTransport (nextColumns u L) w L r K) :
    FourRippleIsolation u w L r K := by
  have hSplits := hImage.2.2.2.1
  have hRefined :
      ∀ i, 1 ≤ i → i < K →
        ((carry w i = carry (nextColumns u L) (r + i) ∧
            ¬ ZeroNinePrefix (nextColumns u L) r i) ∨
         (u r = 4 ∧ carry u (L - (r + 1)) = 0 ∧
            carry w i = 1 ∧ carry (nextColumns u L) (r + i) = 0 ∧
            ZeroNinePrefix (nextColumns u L) r i)) := by
    intro i hi0 hi
    rcases hSplits i hi0 hi with hEqual | hExceptional
    · exact Or.inl hEqual
    · have hPhase := nonempty_zero_nine_prefix_phase u L r i
        hu hRoom hUZero hLow hSmall hi0 hExceptional.2.2
      exact Or.inr
        ⟨hPhase.1, hPhase.2, hExceptional.1,
          hExceptional.2.1, hExceptional.2.2⟩
  refine ⟨hRefined, ?_⟩
  intro hOutside i hi0 hi
  rcases hRefined i hi0 hi with hEqual | hExceptional
  · exact hEqual.1
  · rcases hOutside with hNotFour | hNotZero
    · exact False.elim (hNotFour hExceptional.1)
    · exact False.elim (hNotZero hExceptional.2.1)

#print axioms nongrowing_four_ripple_isolation
end P196.Direct196Nongrowth.NongrowingFourRippleIsolation
