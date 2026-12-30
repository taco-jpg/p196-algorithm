import P196.Direct196Nongrowth.KFourUnitFourZeroThirdSourceNineCore
import P196.Direct196Nongrowth.KFourUnitFourThreeFourTenSourceActual

/-!
Conditional strengthening on the one already-supplied canonical u.
Every input is an existing source/port field of the zero-third tuple.
No original29 theorem is changed and no new order or preceding-nine
assumption is introduced. The stronger actual clock is a conclusion.
SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourUnitFourZeroThirdSourceNineActual

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.KFourUnitFourZeroThirdAncestryCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceNineCore

set_option autoImplicit false
set_option Elab.async false

/-- The SAME actual source with prefix3/4/10 must take the source-nine
pause. In particular its actual width is at least9 and t is at least22.
The theorem consumes the original ancestry record, without choosing u
again or assuming a first-high/departure order. -/
theorem actual_six_nine_zero_source_fixed_nine
    (t K : Nat) (u v : Nat → Nat)
    (hu : Canonical (orbit 196 (t - 11)) u K)
    (hK5 : 5 ≤ K) (hMap : SameIncomingDigits u v K K)
    (hNG : carry (columnSum u K) K = 0)
    (hPorts : SixNineZeroPorts (columnSum u K) v K)
    (hPback : backCarry (columnSum v K) K 3 = 0) :
    22 ≤ t ∧ 9 ≤ K ∧
      columnSum u K 3 = 9 ∧ columnSum v K 3 = 9 ∧
      carry (columnSum u K) 4 = 1 ∧
      backCarry (columnSum u K) K 4 = 0 ∧
      backCarry (columnSum v K) K 4 = 0 := by
  have hOld :=
    Direct196Nongrowth.KFourUnitFourThreeFourTenSourceActual.actual_three_four_ten_source_lower
      t K u hu hK5 hPorts.outer hPorts.second hPorts.third
  have hS := NormalizationBridge.canonical_admissible _ _ _ hu
  have hSback : backCarry (columnSum u K) K 3 = 0 := by
    exact hPorts.back3
  have hNine0 := one_zero_large_source_fixed_nine
    (columnSum u K) (columnSum v K) K 3 hS hNG hMap.columns
    (by omega) hPorts.low3 hSback hPback hOld.2
  have hNine : columnSum u K 3 = 9 ∧ columnSum v K 3 = 9 ∧
      carry (columnSum u K) 4 = 1 ∧
      backCarry (columnSum u K) K 4 = 0 ∧
      backCarry (columnSum v K) K 4 = 0 := by
    exact hNine0
  have hRoom := three_four_ten_nine_room (columnSum u K) K hS hK5
    hPorts.second hPorts.third hNine.1 hNine.2.2.1 hNine.2.2.2.1
  obtain ⟨f, F, hf, _hLower, hUpper⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds (t - 11)
  have hFK := (SevenColumnKernel.PalindromeBridge.canonical_unique hf hu).1
  have hTime : 22 ≤ t := by omega
  exact ⟨hTime, hRoom, hNine⟩

#print axioms actual_six_nine_zero_source_fixed_nine

end Direct196Nongrowth.KFourUnitFourZeroThirdSourceNineActual
