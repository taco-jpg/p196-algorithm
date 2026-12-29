import Lean
import P196.Direct196Nongrowth.Earlier000S12FifthTwelveObstruction

/-! SOURCE_ONLY_UNCOMPILED.
Generalize the existing B12 obstruction to an arbitrary active seed and head !=9.
The prior provider remains source-reviewed/native-pending until its own admission.
Exact private state/step constants are referenced through official mkPrivateNameCore;
their definitions and proofs are neither copied nor rebuilt in this module. -/
namespace P196.Direct196Nongrowth.Earlier000GeneralGrowingNineTail
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 300000

local macro "B12NineRunState" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Direct196Nongrowth.Earlier000S12FifthTwelveObstruction
    `P196.Direct196Nongrowth.Earlier000S12FifthTwelveObstruction.NineRunState))

local macro "B12NineRunStep" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Direct196Nongrowth.Earlier000S12FifthTwelveObstruction
    `P196.Direct196Nongrowth.Earlier000S12FifthTwelveObstruction.nine_run_step))

private theorem tail_last_index (start K : Nat) (hStart : start < K) :
    start + (K - 1 - start) = K - 1 ∧ K - 1 < K := by
  omega

/-- A neutral-nine seed cannot propagate to a different symmetric leading column. -/
theorem growing_nine_tail_from_index
    (e c : Nat → Nat) (K L start : Nat)
    (he : Admissible K e) (hc : Admissible L c)
    (hLK : L = K + 1) (hStart : start < K)
    (hGrow : carry e K = 1)
    (hMap : ∀ i, i < L → nextColumns e K i = c i)
    (hHead : e 0 ≠ 9) (hNine : e start = 9)
    (hLow : carry e (start + 1) = 1)
    (hBackE : carry e (K - (start + 1)) = 0)
    (hBackC : carry c (L - (start + 1)) = 0) : False := by
  have hBase : B12NineRunState e c K L start :=
    ⟨hNine, hLow, hBackE, hBackC⟩
  have hOffsets : ∀ k, start + k < K →
      B12NineRunState e c K L (start + k) := by
    intro k
    induction k with
    | zero =>
      intro _hUpper
      exact hBase
    | succ k ih =>
      intro hUpper
      have hNext : start + k + 1 < K := hUpper
      have hCurrent : start + k < K :=
        Nat.lt_trans (Nat.lt_succ_self (start + k)) hNext
      exact B12NineRunStep e c K L (start + k) he hc hLK hGrow hMap
        hNext (ih hCurrent)
  obtain ⟨hLastIndex, hLastUpper⟩ := tail_last_index start K hStart
  have hLastActive : start + (K - 1 - start) < K := by
    rw [hLastIndex]
    exact hLastUpper
  have hLast : B12NineRunState e c K L (K - 1) := by
    have hState := hOffsets (K - 1 - start) hLastActive
    rw [hLastIndex] at hState
    exact hState
  have hSym : e 0 = e (K - 1) := by
    simpa only [Nat.sub_zero] using he.2.2.2.1 0 he.1
  exact hHead (hSym.trans hLast.1)

/-- The SAME G5=9 seed forces the next reflected output carry to be one. -/
theorem growing_sixth_nine_output_reverse_one
    (g f : Nat → Nat) (J M : Nat)
    (hg : Admissible J g) (hf : Admissible M f)
    (hJ : 6 ≤ J) (hMJ : M = J + 1)
    (hGrow : carry g J = 1)
    (hMap : ∀ i, i < M → nextColumns g J i = f i)
    (hHead : g 0 ≠ 9) (hG5 : g 5 = 9)
    (hLow6 : carry g 6 = 1) (hBack6 : carry g (J - 6) = 0) :
    carry f (M - 6) = 1 := by
  have hBound := carry_bounded f M hf.2.2.1 (M - 6) (Nat.sub_le M 6)
  have hNonzero : carry f (M - 6) ≠ 0 := by
    intro hZero
    exact growing_nine_tail_from_index g f J M 5 hg hf hMJ
      (by omega) hGrow hMap hHead hG5 hLow6 hBack6 hZero
  omega

#print axioms growing_nine_tail_from_index
#print axioms growing_sixth_nine_output_reverse_one
end P196.Direct196Nongrowth.Earlier000GeneralGrowingNineTail
