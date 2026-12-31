import P196.Direct196Nongrowth.KFourUnitFourThreeTwoAncestryCore
import P196.Direct196Nongrowth.KFourUnitFourZeroThirdOlderForkActual

/-!
The complete older-fork parent is retained first. Its SAME returned
a,b,c,x,d witnesses are retained; the growing12/9 branch is contradicted
by five genuine actual edges. All three additional clocks follow from
the unchanged parent's t>=22. The nongrowing1/10 branch remains open.
SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourUnitFourZeroThirdOlderSecondZeroActual

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.KFourUnitFourZeroThirdAncestryCore
open Direct196Nongrowth.KFourUnitFourZeroThirdOlderForkActual
open Direct196Nongrowth.KFourUnitFourThreeTwoAncestryCore

set_option autoImplicit false
set_option Elab.async false

/-- On the SAME actual ancestry witnesses, only the nongrowing1/10
fork remains. This conclusion neither excludes that fork nor supplies
an unconditional original29 existential. -/
theorem actual_source_nine_older_second_zero
    (t K : Nat) (u v : Nat → Nat)
    (hu : Canonical (orbit 196 (t - 11)) u K)
    (hK5 : 5 ≤ K) (hMap : SameIncomingDigits u v K K)
    (hNG : carry (columnSum u K) K = 0)
    (hPorts : SixNineZeroPorts (columnSum u K) v K)
    (hPback : backCarry (columnSum v K) K 3 = 0) :
    (((22 ≤ t ∧ 9 ≤ K ∧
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
          columnSum a M 1 = 0) := by
  have old := actual_source_nine_older_fork
    t K u v hu hK5 hMap hNG hPorts hPback
  have oldFull := old
  have ht : 22 ≤ t := old.1.1.1
  have hK9 : 9 ≤ K := old.1.1.2.1
  rcases old.2 with ⟨a, b, c, M, N, H, history, x, d, L, D,
    hx, hd, hXD, hDA, fork⟩
  have historyFull := history
  rcases history with ⟨ha, _hb, _hc, _hAB, _hBC, _hCU,
    hMN, hNH, hHK, _tNG, _qNG, _rGrow, a0, _a1, _q0, _qShape⟩
  have hM8 : 8 ≤ M := by omega
  have onlyNG : carry (columnSum d D) D = 0 ∧ D = M ∧
          columnSum d D 0 = 1 ∧ columnSum d D 1 = 10 ∧
          carry (columnSum d D) 1 = 0 ∧ backCarry (columnSum d D) D 1 = 1 ∧
          carry (columnSum d D) 2 = 1 ∧ backCarry (columnSum d D) D 2 = 0 ∧
          columnSum a M 1 = 0 := by
    rcases fork with hGood | hGrow
    · exact hGood
    · rcases hGrow with ⟨_hg, _hDM, _d0, _d1, _c1, _c2, _b1, _b2, a1⟩
      exfalso
      obtain ⟨w, A, hw⟩ := canonical_exists (orbit 196 (t - 19))
        (orbit_positive 196 (by decide) (t - 19))
      obtain ⟨z, B, hz⟩ := canonical_exists (orbit 196 (t - 18))
        (orbit_positive 196 (by decide) (t - 18))
      obtain ⟨y, C, hy⟩ := canonical_exists (orbit 196 (t - 17))
        (orbit_positive 196 (by decide) (t - 17))
      have clock19 : t - 19 + 1 = t - 18 := by omega
      have step19 : step (orbit 196 (t - 19)) = orbit 196 (t - 18) := by
        change orbit 196 (t - 19 + 1) = orbit 196 (t - 18)
        rw [clock19]
      have clock18 : t - 18 + 1 = t - 17 := by omega
      have step18 : step (orbit 196 (t - 18)) = orbit 196 (t - 17) := by
        change orbit 196 (t - 18 + 1) = orbit 196 (t - 17)
        rw [clock18]
      have clock17 : t - 17 + 1 = t - 16 := by omega
      have step17 : step (orbit 196 (t - 17)) = orbit 196 (t - 16) := by
        change orbit 196 (t - 17 + 1) = orbit 196 (t - 16)
        rw [clock17]
      have hWZ := canonical_step_digits
        (orbit 196 (t - 19)) (orbit 196 (t - 18)) A B w z hw hz step19
      have hZY := canonical_step_digits
        (orbit 196 (t - 18)) (orbit 196 (t - 17)) B C z y hz hy step18
      have hYX := canonical_step_digits
        (orbit 196 (t - 17)) (orbit 196 (t - 16)) C L y x hy hx step17
      have hW := NormalizationBridge.canonical_admissible _ _ _ hw
      exact five_step_three_two_impossible
        (columnSum w A) (columnSum z B) (columnSum y C)
        (columnSum x L) (columnSum d D) (columnSum a M)
        A B C L D M hW hWZ.width hWZ.columns hZY.width hZY.columns
        hYX.width hYX.columns hXD.width hXD.columns hDA.width hDA.columns
        (by omega) a0 a1
  exact ⟨oldFull, a, b, c, M, N, H, historyFull,
    x, d, L, D, hx, hd, hXD, hDA, onlyNG⟩

#print axioms actual_source_nine_older_second_zero

end Direct196Nongrowth.KFourUnitFourZeroThirdOlderSecondZeroActual
