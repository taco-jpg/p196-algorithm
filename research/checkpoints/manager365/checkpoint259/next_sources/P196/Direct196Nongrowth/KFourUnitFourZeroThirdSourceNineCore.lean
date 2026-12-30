import P196.Direct196Nongrowth.KFourUnitFourThreeFourTenAncestryCore
import P196.Direct196Nongrowth.KFourUnitFourZeroThirdAncestryCore

/-!
A source/image-nine consequence at the SAME actual 1/0 cut.
The only ancestry input is the existing two-step lower bound.
No first-high order, renewed zero band, or preceding-nine pair is assumed.
SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourUnitFourZeroThirdSourceNineCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourThreeFourTenAncestryCore
open Direct196Nongrowth.KFourUnitFourZeroThirdAncestryCore

set_option autoImplicit false
set_option Elab.async false

/-- A zero reflected image carry bounds its coefficient by9. The
already-proved one-zero source dichotomy then selects the source-nine
pause whenever the SAME source coefficient is at least8. -/
theorem one_zero_large_source_fixed_nine
    (S P : Nat → Nat) (K i : Nat)
    (hS : Admissible K S) (hSng : carry S K = 0)
    (hSP : ∀ a, a < K → nextColumns S K a = P a)
    (hi : i < K) (hSlow : carry S i = 1)
    (hSback : backCarry S K i = 0)
    (hPback : backCarry P K i = 0)
    (hLower : 8 ≤ S i) :
    S i = 9 ∧ P i = 9 ∧ carry S (i + 1) = 1 ∧
      backCarry S K (i + 1) = 0 ∧
      backCarry P K (i + 1) = 0 := by
  have hComputed : Admissible K (nextColumns S K) := by
    simpa only [nextWidth, hSng, if_true] using
      NormalizationBridge.admissible_next S K hS
  have hP : Admissible K P :=
    NormalizationBridge.admissible_congr K (nextColumns S K) P
      hComputed hSP
  have hSym := hP.2.2.2.1 i hi
  have hIndex : K - 1 - i + 1 = K - i := by omega
  have hInner : K - 1 - i = K - (i + 1) := by omega
  have hHigh := column_equation P (K - 1 - i)
  have hDigit := output_bounded P (K - 1 - i)
  rw [hIndex, ← hSym] at hHigh
  have hBackP : carry P (K - i) = 0 := hPback
  rw [hBackP] at hHigh
  have hSmall : P i ≤ 9 := by omega
  have hBackS : carry S (K - i) = 0 := hSback
  have hStep := one_zero_preimage_low_step S P K i hS hSng hi
    (hSP i hi) hSlow hBackS hSmall
  rcases hStep with hNine | hReset
  · rcases hNine with ⟨hS9, hP9, hLowNext, hSourceInner⟩
    have hImageInner : carry P (K - 1 - i) = 0 := by omega
    refine ⟨hS9, hP9, hLowNext, ?_, ?_⟩
    · simpa only [backCarry, hInner] using hSourceInner
    · simpa only [backCarry, hInner] using hImageInner
  · have hUpper := hReset.1
    omega

/-- The true source reflection excludes widths5/6, the true centre
excludes width7, and the opposed carry4 ports exclude width8. -/
theorem three_four_ten_nine_room
    (S : Nat → Nat) (K : Nat) (hS : Admissible K S)
    (hK5 : 5 ≤ K) (h1 : S 1 = 4) (h2 : S 2 = 10)
    (h3 : S 3 = 9) (hLow4 : carry S 4 = 1)
    (hBack4 : backCarry S K 4 = 0) : 9 ≤ K := by
  by_cases hRoom : 9 ≤ K
  · exact hRoom
  · have hCases : K = 5 ∨ K = 6 ∨ K = 7 ∨ K = 8 := by omega
    rcases hCases with h5 | h6 | h7 | h8
    · have hSym := hS.2.2.2.1 3 (by omega)
      have h31 : S 3 = S 1 := by
        simpa only [h5, Nat.reduceSub] using hSym
      omega
    · have hSym := hS.2.2.2.1 3 (by omega)
      have h32 : S 3 = S 2 := by
        simpa only [h6, Nat.reduceSub] using hSym
      omega
    · have hCenter := hS.2.2.2.2 3 (by omega) (by omega)
      omega
    · have hSameCarry : carry S 4 = 0 := by
        simpa only [backCarry, h8, Nat.reduceSub] using hBack4
      omega

/-- Exact three-edge strengthening of the existing two-step lower
bound. Its original prefix/width hypotheses are reused; the additional
ports are the already-retained SAME S-to-P cut, not an order premise. -/
theorem two_step_three_four_ten_fixed_nine
    (q r S P : Nat → Nat) (N H K : Nat)
    (hq : Admissible N q)
    (hH : nextWidth q N = H)
    (hQR : ∀ i, i < H → nextColumns q N i = r i)
    (hK : nextWidth r H = K)
    (hRS : ∀ i, i < K → nextColumns r H i = S i)
    (hK5 : 5 ≤ K)
    (h0 : S 0 = 3) (h1 : S 1 = 4) (h2 : S 2 = 10)
    (hSng : carry S K = 0)
    (hSP : ∀ i, i < K → nextColumns S K i = P i)
    (hSlow : carry S 3 = 1) (hSback : backCarry S K 3 = 0)
    (hPback : backCarry P K 3 = 0) :
    carry r H = 1 ∧ 9 ≤ K ∧
      S 3 = 9 ∧ P 3 = 9 ∧ carry S 4 = 1 ∧
      backCarry S K 4 = 0 ∧ backCarry P K 4 = 0 := by
  have hOld := two_step_three_four_ten_source_lower q r S N H K
    hq hH hQR hK hRS hK5 h0 h1 h2
  have hRcomputed := NormalizationBridge.admissible_next q N hq
  rw [hH] at hRcomputed
  have hr : Admissible H r :=
    NormalizationBridge.admissible_congr H (nextColumns q N) r
      hRcomputed hQR
  have hScomputed := NormalizationBridge.admissible_next r H hr
  rw [hK] at hScomputed
  have hS : Admissible K S :=
    NormalizationBridge.admissible_congr K (nextColumns r H) S
      hScomputed hRS
  have hNine0 := one_zero_large_source_fixed_nine S P K 3
    hS hSng hSP (by omega) hSlow hSback hPback hOld.2
  have hNine : S 3 = 9 ∧ P 3 = 9 ∧ carry S 4 = 1 ∧
      backCarry S K 4 = 0 ∧ backCarry P K 4 = 0 := by
    exact hNine0
  have hRoom := three_four_ten_nine_room S K hS hK5 h1 h2
    hNine.1 hNine.2.2.1 hNine.2.2.2.1
  exact ⟨hOld.1, hRoom, hNine⟩

#print axioms one_zero_large_source_fixed_nine
#print axioms three_four_ten_nine_room
#print axioms two_step_three_four_ten_fixed_nine

end Direct196Nongrowth.KFourUnitFourZeroThirdSourceNineCore
