import P196.Direct196Nongrowth.KFourUnitFourZeroThirdSourceNineActual

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.KFourUnitFourZeroThirdAncestryCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceNineCore
set_option autoImplicit false
set_option Elab.async false

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceNineActual.actual_six_nine_zero_source_fixed_nine; full explicit outer arguments: 10
example (t K : Nat) (u v : Nat → Nat)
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
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSourceNineActual.actual_six_nine_zero_source_fixed_nine t K u v hu hK5 hMap hNG hPorts hPback

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceNineActual.actual_six_nine_zero_source_fixed_nine
