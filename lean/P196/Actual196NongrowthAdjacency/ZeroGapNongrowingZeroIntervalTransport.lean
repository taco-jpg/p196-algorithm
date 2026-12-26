import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_NATIVE_PENDING.
A zero interval survives a genuine nongrowing step when its two
neighboring boundary coefficients are at most eight. The proof uses
only the accepted physical carry bounds and emission laws.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapNongrowingZeroIntervalTransport

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem nongrowing_zero_interval_of_small_boundaries
    (x : Nat → Nat) (L a b : Nat)
    (hx : Admissible L x) (hNG : carry x L = 0)
    (ha : 0 < a) (hb : b < L)
    (hBefore : x (a-1) ≤ 8) (hAfter : x b ≤ 8)
    (hZeros : ∀ j, a ≤ j → j < b → x j = 0) :
    ∀ j, a ≤ j → j < b → nextColumns x L j = 0 := by
  intro j hja hjb
  have hj0 : 0 < j := by omega
  have hjL : j < L := by omega
  have hPreviousSmall : x (j-1) ≤ 8 := by
    by_cases hEq : j = a
    · simpa only [hEq] using hBefore
    · have hZero := hZeros (j-1) (by omega) (by omega)
      omega
  have hNextSmall : x (j+1) ≤ 8 := by
    by_cases hEq : j+1 = b
    · simpa only [hEq] using hAfter
    · have hZero := hZeros (j+1) (by omega) (by omega)
      omega
  have hPreviousBound :=
    carry_bounded x L hx.2.2.1 (j-1) (by omega)
  have hPreviousCell :=
    (folded_carry_transition x L (j-1) (by omega) hx.2.2.2.1).1
  have hPreviousIndex : j-1+1 = j := by omega
  rw [hPreviousIndex] at hPreviousCell
  have hLow : carry x j = 0 := by omega
  have hNextBound :=
    carry_bounded x L hx.2.2.1 (L-1-(j+1)) (by omega)
  have hNextCell :=
    (folded_carry_transition x L (j+1) (by omega) hx.2.2.2.1).2
  have hHigh : carry x (L-(j+1)) = 0 := by omega
  have hZero := hZeros j hja hjb
  have hReflect : L-1-j = L-(j+1) := by omega
  have hEmission :=
    folded_emission_no_overflow x L j hjL hx.2.2.2.1 hNG
  rw [hZero, hLow, hReflect, hHigh] at hEmission
  omega

#print axioms nongrowing_zero_interval_of_small_boundaries

end P196.Actual196NongrowthAdjacency.ZeroGapNongrowingZeroIntervalTransport
