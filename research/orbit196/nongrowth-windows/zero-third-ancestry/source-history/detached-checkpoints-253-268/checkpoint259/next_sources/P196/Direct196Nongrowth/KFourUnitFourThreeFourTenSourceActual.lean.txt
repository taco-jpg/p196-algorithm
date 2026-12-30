import P196.Direct196Nongrowth.KFourUnitFourThreeFourTenAncestryCore
import P196.Direct196Nongrowth.KFourUnitFourPreviousImageCore

/-!
Literal actual-source helper extracted from selected9b8f.
Its proposition, proof, and source axiom query are unchanged.
Only the module/namespace and minimal explicit import context differ.
No first-reset or order module is imported.
SOURCE_ONLY_UNCOMPILED_EXTRACTION.
-/
namespace Direct196Nongrowth.KFourUnitFourThreeFourTenSourceActual

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourPreviousImageCore

set_option autoImplicit false
set_option Elab.async false

/-- The two earlier clocks are derived from the SAME canonical source.
The canonical-width bound supplies t ≥ 13; no extra history premise is used. -/
theorem actual_three_four_ten_source_lower
    (t J : Nat) (u : Nat → Nat)
    (hu : Canonical (orbit 196 (t - 11)) u J)
    (hJ5 : 5 ≤ J)
    (h0 : columnSum u J 0 = 3)
    (h1 : columnSum u J 1 = 4)
    (h2 : columnSum u J 2 = 10) :
    13 ≤ t ∧ 8 ≤ columnSum u J 3 := by
  obtain ⟨f, F, hf, _hLower, hUpper⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds (t - 11)
  have hFJ := (SevenColumnKernel.PalindromeBridge.canonical_unique hf hu).1
  have ht : 13 ≤ t := by omega
  obtain ⟨v, H, hv⟩ := canonical_exists (orbit 196 (t - 12))
    (orbit_positive 196 (by decide) (t - 12))
  obtain ⟨w, N, hw⟩ := canonical_exists (orbit 196 (t - 13))
    (orbit_positive 196 (by decide) (t - 13))
  have hTime13 : t - 13 + 1 = t - 12 := by omega
  have hStep13 : step (orbit 196 (t - 13)) = orbit 196 (t - 12) := by
    change orbit 196 (t - 13 + 1) = orbit 196 (t - 12)
    rw [hTime13]
  have hTime12 : t - 12 + 1 = t - 11 := by omega
  have hStep12 : step (orbit 196 (t - 12)) = orbit 196 (t - 11) := by
    change orbit 196 (t - 12 + 1) = orbit 196 (t - 11)
    rw [hTime12]
  have hWR := canonical_step_digits
    (orbit 196 (t - 13)) (orbit 196 (t - 12)) N H w v hw hv hStep13
  have hRS := canonical_step_digits
    (orbit 196 (t - 12)) (orbit 196 (t - 11)) H J v u hv hu hStep12
  have hW := NormalizationBridge.canonical_admissible _ _ _ hw
  have hBound :=
    Direct196Nongrowth.KFourUnitFourThreeFourTenAncestryCore.two_step_three_four_ten_source_lower
      (columnSum w N) (columnSum v H) (columnSum u J) N H J
      hW hWR.width hWR.columns hRS.width hRS.columns hJ5 h0 h1 h2
  exact ⟨ht, hBound.2⟩

#print axioms actual_three_four_ten_source_lower

end Direct196Nongrowth.KFourUnitFourThreeFourTenSourceActual
