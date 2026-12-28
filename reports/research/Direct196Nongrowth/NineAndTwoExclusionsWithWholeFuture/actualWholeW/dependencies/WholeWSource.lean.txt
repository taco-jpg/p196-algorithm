import P196.Foundations.LychrelDigitSums
import P196.Direct196Nongrowth.Double

/-! SOURCE_ONLY_UNCOMPILED. A whole-word consequence of the exact universal
two-layer guard on the SAME two nongrowing transitions. Values outside the
finite width are unrestricted. No actual196 or first-hit premise is added. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap
namespace P196.Direct196Nongrowth.DoubleGuardWholeFuture

private theorem nongrowing_image
    (q r : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L)
    (hNG : carry q L = 0)
    (hMap : nextColumns q L i = r i) :
    r i = _root_.Direct196Nongrowth.image (q i) (carry q i)
      (backCarry q L (i + 1)) := by
  have hSym : q i = q (L - 1 - i) := hq.2.2.2.1 i hi
  have hIndex : L - 1 - i = L - (i + 1) := by omega
  calc
    r i = nextColumns q L i := hMap.symm
    _ = (q i + carry q i) % 10 +
        (q (L - 1 - i) + carry q (L - 1 - i)) % 10 := by
      simp only [nextColumns, hNG, ite_true, columnSum, reflected, output]
    _ = (q i + carry q i) % 10 +
        (q i + carry q (L - 1 - i)) % 10 := by
      rw [← hSym]
    _ = _root_.Direct196Nongrowth.image (q i) (carry q i)
        (backCarry q L (i + 1)) := by
      simp only [_root_.Direct196Nongrowth.image, backCarry, hIndex]

theorem double_guard_whole_future_small
    (s v w : Nat → Nat) (L : Nat)
    (hs : Admissible L s) (hv : Admissible L v)
    (hSNG : carry s L = 0) (hVNG : carry v L = 0)
    (hSV : ∀ i, i < L → nextColumns s L i = v i)
    (hVW : ∀ i, i < L → nextColumns v L i = w i)
    (hGuard : ∀ i, i < L →
      _root_.Direct196Nongrowth.DoubleLowGuard (s i)
        (carry s i + backCarry s L (i + 1))
        (carry v i + backCarry v L (i + 1))) :
    Admissible L w ∧
    (∀ i, i < L → w i ≤ 9) ∧
    (∀ i, i ≤ L → carry w i = 0) ∧
    (∀ i, i ≤ L → backCarry w L i = 0) ∧
    carry w L = 0 ∧
    (∀ i, i < L → output w i = output w (L - 1 - i)) := by
  have hNextV : Admissible L (nextColumns v L) := by
    simpa only [nextWidth, hVNG, ite_true] using
      NormalizationBridge.admissible_next v L hv
  have hw : Admissible L w :=
    NormalizationBridge.admissible_congr L (nextColumns v L) w hNextV hVW
  have hSmall : ∀ i, i < L → w i ≤ 9 := by
    intro i hi
    have hSVImage := nongrowing_image s v L i hs hi hSNG (hSV i hi)
    have hVWImage := nongrowing_image v w L i hv hi hVNG (hVW i hi)
    have hsLow : carry s i ≤ 1 :=
      carry_bounded s L hs.2.2.1 i (Nat.le_of_lt hi)
    have hsBack : backCarry s L (i + 1) ≤ 1 :=
      backCarry_bounded s L (i + 1) hs.2.2.1
    have hvLow : carry v i ≤ 1 :=
      carry_bounded v L hv.2.2.1 i (Nat.le_of_lt hi)
    have hvBack : backCarry v L (i + 1) ≤ 1 :=
      backCarry_bounded v L (i + 1) hv.2.2.1
    have hImage :=
      (_root_.Direct196Nongrowth.double_image_small_iff
        (s i) (carry s i) (backCarry s L (i + 1))
        (carry v i) (backCarry v L (i + 1))
        (hs.2.2.1 i hi) hsLow hsBack hvLow hvBack).2 (hGuard i hi)
    rw [hVWImage, hSVImage]
    exact hImage
  have hCarryAndOutput :=
    DecimalCarry.small_digit_sums_give_palindrome
      L w (carry w) (output w) hw.2.2.2.1 hSmall
      (fun i _ => column_equation w i) rfl
  have hZero : ∀ i, i ≤ L → carry w i = 0 := hCarryAndOutput.1
  have hBack : ∀ i, i ≤ L → backCarry w L i = 0 := by
    intro i _hi
    exact hZero (L - i) (Nat.sub_le L i)
  exact ⟨hw, hSmall, hZero, hBack, hZero L (Nat.le_refl L), hCarryAndOutput.2⟩

#print axioms double_guard_whole_future_small

end P196.Direct196Nongrowth.DoubleGuardWholeFuture
