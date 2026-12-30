import P196.Direct196Nongrowth.KFourUnitFourZeroThirdEarlierStepActual

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.KFourUnitFourZeroThirdAncestryCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceNineActual
open Direct196Nongrowth.KFourUnitFourZeroThirdEarlierStepCore
set_option autoImplicit false
set_option Elab.async false

-- Direct196Nongrowth.KFourUnitFourZeroThirdEarlierStepActual.actual_source_nine_one_more_step; full explicit outer arguments: 10
example (t K : Nat) (u v : Nat → Nat)
    (hu : Canonical (orbit 196 (t - 11)) u K)
    (hK5 : 5 ≤ K) (hMap : SameIncomingDigits u v K K)
    (hNG : carry (columnSum u K) K = 0)
    (hPorts : SixNineZeroPorts (columnSum u K) v K)
    (hPback : backCarry (columnSum v K) K 3 = 0) :
    (22 ≤ t ∧ 9 ≤ K ∧
      columnSum u K 3 = 9 ∧ columnSum v K 3 = 9 ∧
      carry (columnSum u K) 4 = 1 ∧
      backCarry (columnSum u K) K 4 = 0 ∧
      backCarry (columnSum v K) K 4 = 0) ∧
    ∃ (a b c : Nat → Nat) (M N H : Nat),
      Canonical (orbit 196 (t - 14)) a M ∧
      Canonical (orbit 196 (t - 13)) b N ∧
      Canonical (orbit 196 (t - 12)) c H ∧
      SameIncomingDigits a b M N ∧
      SameIncomingDigits b c N H ∧
      SameIncomingDigits c u H K ∧
      M = N ∧ N = H ∧ H + 1 = K ∧
      carry (columnSum a M) M = 0 ∧
      carry (columnSum b N) N = 0 ∧
      carry (columnSum c H) H = 1 ∧
      columnSum a M 0 = 3 ∧
      (columnSum a M 1 = 0 ∨ columnSum a M 1 = 2) ∧
      columnSum b N 0 = 6 ∧
      (columnSum b N 1 = 0 ∨
        (columnSum b N 1 = 5 ∧ columnSum b N 2 = 9 ∧
          (columnSum b N 3 = 0 ∨ columnSum b N 3 = 4))) := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdEarlierStepActual.actual_source_nine_one_more_step t K u v hu hK5 hMap hNG hPorts hPback

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdEarlierStepActual.actual_source_nine_one_more_step
