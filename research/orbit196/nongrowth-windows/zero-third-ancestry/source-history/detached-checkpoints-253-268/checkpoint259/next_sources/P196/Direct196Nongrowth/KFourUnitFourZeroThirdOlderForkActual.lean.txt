import P196.Direct196Nongrowth.KFourUnitFourZeroThirdOlderForkCore
import P196.Direct196Nongrowth.KFourUnitFourZeroThirdEarlierStepActual

/-!
The entire existing actual ancestry result is retained first. The new
edges at t-16 and t-15 end at the SAME returned a at t-14, hence at the
original u through its existing three edges. Their clocks follow from
the retained t>=22 conclusion. No caller time or older-image premise
is added. SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourUnitFourZeroThirdOlderForkActual

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.KFourUnitFourZeroThirdAncestryCore
open Direct196Nongrowth.KFourUnitFourZeroThirdEarlierStepActual
open Direct196Nongrowth.KFourUnitFourZeroThirdOlderForkCore

set_option autoImplicit false
set_option Elab.async false

/-- The next predecessor is correlated with the existing oldest-second
alternative. The1/11 branch is excluded by its genuine older image;
the1/10 nongrowing and12/9 growing branches remain. -/
theorem actual_source_nine_older_fork
    (t K : Nat) (u v : Nat → Nat)
    (hu : Canonical (orbit 196 (t - 11)) u K)
    (hK5 : 5 ≤ K) (hMap : SameIncomingDigits u v K K)
    (hNG : carry (columnSum u K) K = 0)
    (hPorts : SixNineZeroPorts (columnSum u K) v K)
    (hPback : backCarry (columnSum v K) K 3 = 0) :
    ((22 ≤ t ∧ 9 ≤ K ∧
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
          columnSum a M 1 = 2)) := by
  have old := actual_source_nine_one_more_step
    t K u v hu hK5 hMap hNG hPorts hPback
  have oldFull := old
  have ht : 22 ≤ t := old.1.1
  have hK9 : 9 ≤ K := old.1.2.1
  rcases old.2 with ⟨a, b, c, M, N, H, history⟩
  have historyFull := history
  rcases history with ⟨ha, _hb, _hc, _hAB, _hBC, _hCU,
    hMN, hNH, hHK, _tNG, _qNG, _rGrow, t0, t1, _q0, _qShape⟩
  have hM8 : 8 ≤ M := by omega
  obtain ⟨x, L, hx⟩ := canonical_exists (orbit 196 (t - 16))
    (orbit_positive 196 (by decide) (t - 16))
  obtain ⟨d, D, hd⟩ := canonical_exists (orbit 196 (t - 15))
    (orbit_positive 196 (by decide) (t - 15))
  have clock16 : t - 16 + 1 = t - 15 := by omega
  have step16 : step (orbit 196 (t - 16)) = orbit 196 (t - 15) := by
    change orbit 196 (t - 16 + 1) = orbit 196 (t - 15)
    rw [clock16]
  have clock15 : t - 15 + 1 = t - 14 := by omega
  have step15 : step (orbit 196 (t - 15)) = orbit 196 (t - 14) := by
    change orbit 196 (t - 15 + 1) = orbit 196 (t - 14)
    rw [clock15]
  have hXD := canonical_step_digits
    (orbit 196 (t - 16)) (orbit 196 (t - 15)) L D x d hx hd step16
  have hDA := canonical_step_digits
    (orbit 196 (t - 15)) (orbit 196 (t - 14)) D M d a hd ha step15
  have hX := NormalizationBridge.canonical_admissible _ _ _ hx
  have fork := two_step_outer_three_zero_two_fork
    (columnSum x L) (columnSum d D) (columnSum a M)
    L D M hX hXD.width hXD.columns hDA.width hDA.columns
    (by omega) t0 t1
  exact ⟨oldFull, a, b, c, M, N, H, historyFull,
    x, d, L, D, hx, hd, hXD, hDA, fork⟩

#print axioms actual_source_nine_older_fork

end Direct196Nongrowth.KFourUnitFourZeroThirdOlderForkActual
