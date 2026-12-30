import P196.Direct196Nongrowth.KFourUnitFourOneTenAncestryCore
import P196.Direct196Nongrowth.KFourUnitFourZeroThirdOlderSecondZeroActual

/-!
The entire earlier-second-zero parent is preserved as the first
conjunct. Its SAME a,b,c,x,d rows and all original ten inputs are used.
No new canonical predecessor, clock hypothesis, selected reflected
carry, or post-departure band is introduced.
SOURCE_ONLY_UNCOMPILED. This is a conditional actual-history theorem;
it does not supply an unconditional original13/original29 witness.
-/
namespace Direct196Nongrowth.KFourUnitFourZeroThirdSourceImpossibleActual

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.KFourUnitFourZeroThirdAncestryCore
open Direct196Nongrowth.KFourUnitFourZeroThirdOlderSecondZeroActual
open Direct196Nongrowth.KFourUnitFourOneTenAncestryCore

set_option autoImplicit false
set_option Elab.async false

/-- The exact retained actual five-edge chain contradicts the sole
remaining nongrowing1/10 fork. The complete parent is returned first. -/
theorem actual_source_nine_one_ten_obstruction
    (t K : Nat) (u v : Nat → Nat)
    (hu : Canonical (orbit 196 (t - 11)) u K)
    (hK5 : 5 ≤ K) (hMap : SameIncomingDigits u v K K)
    (hNG : carry (columnSum u K) K = 0)
    (hPorts : SixNineZeroPorts (columnSum u K) v K)
    (hPback : backCarry (columnSum v K) K 3 = 0) :
    ((((22 ≤ t ∧ 9 ≤ K ∧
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
          (columnSum b N 3 = 0 ∨ columnSum b N 3 = 4)))) ∧
    ∃ (a b c : Nat → Nat) (M N H : Nat),
      (Canonical (orbit 196 (t - 14)) a M ∧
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
          (columnSum b N 3 = 0 ∨ columnSum b N 3 = 4)))) ∧
      ∃ (x d : Nat → Nat) (L D : Nat),
        Canonical (orbit 196 (t - 16)) x L ∧
        Canonical (orbit 196 (t - 15)) d D ∧
        SameIncomingDigits x d L D ∧
        SameIncomingDigits d a D M ∧
        ((carry (columnSum d D) D = 0 ∧ D = M ∧
          columnSum d D 0 = 1 ∧ columnSum d D 1 = 10 ∧
          carry (columnSum d D) 1 = 0 ∧ backCarry (columnSum d D) D 1 = 1 ∧
          carry (columnSum d D) 2 = 1 ∧ backCarry (columnSum d D) D 2 = 0 ∧
          columnSum a M 1 = 0) ∨
         (carry (columnSum d D) D = 1 ∧ D + 1 = M ∧
          columnSum d D 0 = 12 ∧ columnSum d D 1 = 9 ∧
          carry (columnSum d D) 1 = 1 ∧ carry (columnSum d D) 2 = 1 ∧
          backCarry (columnSum d D) D 1 = 0 ∧ backCarry (columnSum d D) D 2 = 0 ∧
          columnSum a M 1 = 2))) ∧
    ∃ (a b c : Nat → Nat) (M N H : Nat),
      (Canonical (orbit 196 (t - 14)) a M ∧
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
          (columnSum b N 3 = 0 ∨ columnSum b N 3 = 4)))) ∧
      ∃ (x d : Nat → Nat) (L D : Nat),
        Canonical (orbit 196 (t - 16)) x L ∧
        Canonical (orbit 196 (t - 15)) d D ∧
        SameIncomingDigits x d L D ∧
        SameIncomingDigits d a D M ∧
        (carry (columnSum d D) D = 0 ∧ D = M ∧
          columnSum d D 0 = 1 ∧ columnSum d D 1 = 10 ∧
          carry (columnSum d D) 1 = 0 ∧ backCarry (columnSum d D) D 1 = 1 ∧
          carry (columnSum d D) 2 = 1 ∧ backCarry (columnSum d D) D 2 = 0 ∧
          columnSum a M 1 = 0)) ∧ False := by
  have old := actual_source_nine_older_second_zero
    t K u v hu hK5 hMap hNG hPorts hPback
  have oldFull := old
  have hK9 : 9 ≤ K := old.1.1.1.2.1
  have s3 : columnSum u K 3 = 9 := old.1.1.1.2.2.1
  rcases old.2 with ⟨a, b, c, M, N, H, history, x, d, L, D,
    hx, _hd, hXD, hDA, onlyNG⟩
  rcases history with ⟨_ha, _hb, _hc, hAB, hBC, hCU,
    _hMN, _hNH, _hHK, _tNG, _qNG, _rGrow, _a0, _aEither, _q0, _qShape⟩
  rcases onlyNG with ⟨_dNG, _hDM, _d0, _d1, _cd1, _bd1, _cd2, _bd2, a1⟩
  have hX := NormalizationBridge.canonical_admissible _ _ _ hx
  have impossible := five_step_fixed_nine_zero_impossible
    (columnSum x L) (columnSum d D) (columnSum a M)
    (columnSum b N) (columnSum c H) (columnSum u K)
    L D M N H K hX hXD.width hXD.columns hDA.width hDA.columns
    hAB.width hAB.columns hBC.width hBC.columns hCU.width hCU.columns
    hK9 hPorts.outer hPorts.second hPorts.third s3 a1
  exact ⟨oldFull, impossible⟩

/-- Conditional impossibility of the exact supplied actual source
frame. Every original ten input remains explicit. -/
theorem actual_six_nine_zero_source_impossible
    (t K : Nat) (u v : Nat → Nat)
    (hu : Canonical (orbit 196 (t - 11)) u K)
    (hK5 : 5 ≤ K) (hMap : SameIncomingDigits u v K K)
    (hNG : carry (columnSum u K) K = 0)
    (hPorts : SixNineZeroPorts (columnSum u K) v K)
    (hPback : backCarry (columnSum v K) K 3 = 0) : False := by
  exact (actual_source_nine_one_ten_obstruction
    t K u v hu hK5 hMap hNG hPorts hPback).2

#print axioms actual_source_nine_one_ten_obstruction
#print axioms actual_six_nine_zero_source_impossible

end Direct196Nongrowth.KFourUnitFourZeroThirdSourceImpossibleActual
