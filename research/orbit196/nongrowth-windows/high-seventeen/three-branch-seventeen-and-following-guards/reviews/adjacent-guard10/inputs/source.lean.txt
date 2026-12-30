import P196.Foundations.LychrelDigitSums
import P196.Direct196Nongrowth.Double

/-! SOURCE_ONLY_UNCOMPILED. Exact adjacent DoubleLowGuards exclude a current coefficient seven when the previous coefficient is at least nine. The current reflected bit is derived from its backward equation and the next bit bound; no clock, next-room, or V-admissibility assumption is added. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap
namespace P196.Direct196Nongrowth.PreviousLargeSevenGuardObstruction

theorem previous_large_seven_guard_impossible
    (s v : Nat → Nat) (L i : Nat)
    (hs : Admissible L s) (hRoom : 0<i ∧ i<L)
    (hPrevious : 9≤s (i-1)) (hSeven : s i=7)
    (hPreviousGuard : _root_.Direct196Nongrowth.DoubleLowGuard (s (i-1))
      (carry s (i-1)+backCarry s L ((i-1)+1))
      (carry v (i-1)+backCarry v L ((i-1)+1)))
    (hGuard : _root_.Direct196Nongrowth.DoubleLowGuard (s i)
      (carry s i+backCarry s L (i+1))
      (carry v i+backCarry v L (i+1))) :
    False := by
  have hGuardSeven :
      carry s i+backCarry s L (i+1)=0 ∧
      carry v i+backCarry v L (i+1)≤1 := by
    simpa [_root_.Direct196Nongrowth.DoubleLowGuard,hSeven] using hGuard
  have hLowZero : carry s i=0 := by
    have hZero := hGuardSeven.1
    omega
  have hNextBack := backCarry_bounded s L (i+1) hs.2.2.1
  have hHigh := back_column_equation s L i hs.2.2.2.1 hRoom.2
  have hBackZero : backCarry s L i=0 := by omega
  have hIndex : i-1+1=i := by omega
  have hLow := column_equation s (i-1)
  rw [hIndex,hLowZero] at hLow
  have hOut := output_bounded s (i-1)
  have hPreviousNine : s (i-1)=9 := by omega
  have hPreviousLow : carry s (i-1)=0 := by omega
  simp [_root_.Direct196Nongrowth.DoubleLowGuard,hIndex,
    hPreviousNine,hPreviousLow,hBackZero] at hPreviousGuard

#print axioms previous_large_seven_guard_impossible
end P196.Direct196Nongrowth.PreviousLargeSevenGuardObstruction
