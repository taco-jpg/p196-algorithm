import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_NATIVE_PENDING.
The growing output immediately after a physical nine prefix has a small
column at a10..15 departure. The actual Source35 port supplier is unfinished.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapSource35NextGrowingOutput

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem growing_output_after_nine_departure
    (r : Nat → Nat) (W i : Nat)
    (hr : Admissible W r) (hrG : carry r W = 1)
    (hi0 : 0 < i) (hiW : i < W)
    (hPrevious : r (i-1) = 9)
    (hLow : carry r i = 1)
    (hHigh : carry r (W-i) = 1)
    (hRange : 10 ≤ r i ∧ r i ≤ 15) :
    nextColumns r W i + 9 = r i ∧
      1 ≤ nextColumns r W i ∧ nextColumns r W i ≤ 6 := by
  have hjW : i-1 < W := by omega
  have hNext : (i-1)+1 = i := by omega
  have hReflect : W-1-(i-1) = W-i := by omega
  have hDelay := folded_delay_update r W (i-1) hjW hr.2.2.2.1
  rw [hNext, hReflect, hPrevious, hHigh] at hDelay
  have hDelayZero : extended r W (W-i) = 0 := by omega
  have hEmission := folded_emission_overflow r W i hiW hrG
  rw [hLow, hDelayZero] at hEmission
  exact ⟨by omega, by omega, by omega⟩

#print axioms growing_output_after_nine_departure

end P196.Actual196NongrowthAdjacency.ZeroGapSource35NextGrowingOutput
