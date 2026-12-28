import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED.
Exact growth clock of the second boundary-corrected crop row.
The original three nongrowths are not silently inherited by a crop. -/
namespace P196.Direct196Nongrowth.CorrectedSecondClock
open DecimalDigits FoldedDecimal OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def SecondClockSplit (u v : Nat → Nat) (L r K : Nat) : Prop :=
  v 0 = 2 * u r + 2 + carry u (L - (r + 1)) ∧
  carry v K =
    (2 * u r + 2 + carry u (L - (r + 1)) + carry v (K - 1)) / 10 ∧
  (carry v K = 1 ↔ 4 ≤ u r ∨
    (u r = 3 ∧ carry u (L - (r + 1)) = 1 ∧ carry v (K - 1) = 1)) ∧
  (carry v K = 0 ↔ u r ≤ 2 ∨
    (u r = 3 ∧
      (carry u (L - (r + 1)) = 0 ∨ carry v (K - 1) = 0)))

theorem corrected_second_clock
    (u v : Nat → Nat) (L r K : Nat)
    (hu : Admissible L u) (hv : Admissible K v)
    (hRoom : r < L) (hUZero : carry u L = 0)
    (hLow : carry u r = 1) (hSmall : u r ≤ 8)
    (hBoundary : v 0 = nextColumns u L r + 1) :
    SecondClockSplit u v L r K := by
  have hBackBit :=
    carry_bounded u L hu.2.2.1 (L - (r + 1)) (Nat.sub_le _ _)
  have hIndex : L - 1 - r = L - (r + 1) := by omega
  have hEmit := folded_emission_no_overflow u L r hRoom hu.2.2.2.1 hUZero
  rw [hIndex, hLow] at hEmit
  have hFront : v 0 = 2 * u r + 2 + carry u (L - (r + 1)) := by omega
  have hK : 0 < K := hv.1
  have hLast : v (K - 1) = v 0 := by
    have h := hv.2.2.2.1 0 hK
    simpa only [Nat.sub_zero] using h.symm
  have hStep : K = (K - 1) + 1 := by omega
  have hTerminal : carry v K =
      (2 * u r + 2 + carry u (L - (r + 1)) + carry v (K - 1)) / 10 := by
    calc
      carry v K = carry v ((K - 1) + 1) := congrArg (carry v) hStep
      _ = (v (K - 1) + carry v (K - 1)) / 10 := rfl
      _ = (2 * u r + 2 + carry u (L - (r + 1)) + carry v (K - 1)) / 10 := by
        rw [hLast, hFront]
  have hEndBit := carry_bounded v K hv.2.2.1 (K - 1) (Nat.sub_le _ _)
  have hFrontBound := hv.2.2.1 0 hK
  refine ⟨hFront, hTerminal, ?_, ?_⟩
  · rw [hTerminal]
    omega
  · rw [hTerminal]
    omega

#print axioms corrected_second_clock
end P196.Direct196Nongrowth.CorrectedSecondClock
