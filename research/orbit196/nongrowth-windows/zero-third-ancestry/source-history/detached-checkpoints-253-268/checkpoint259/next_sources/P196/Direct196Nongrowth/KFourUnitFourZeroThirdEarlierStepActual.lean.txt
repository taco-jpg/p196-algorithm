import P196.Direct196Nongrowth.KFourUnitFourZeroThirdEarlierStepCore
import P196.Direct196Nongrowth.KFourUnitFourZeroThirdSourceNineActual

/-!
The next actual predecessor is selected at its derived clock t-14.
The SAME original u and the complete fixed-nine conclusion are retained.
No orbit membership or width is postulated for a fabricated row.
SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourUnitFourZeroThirdEarlierStepActual

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.KFourUnitFourZeroThirdAncestryCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceNineActual
open Direct196Nongrowth.KFourUnitFourZeroThirdEarlierStepCore

set_option autoImplicit false
set_option Elab.async false

/-- The earlier actual three-edge ancestry has mode sequence0/0/1.
Its additional oldest source has outer coefficient3 and second0 or2.
Both alternatives remain; this theorem does not assert a contradiction. -/
theorem actual_source_nine_one_more_step
    (t K : Nat) (u v : Nat → Nat)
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
  have fixed := actual_six_nine_zero_source_fixed_nine
    t K u v hu hK5 hMap hNG hPorts hPback
  have ht : 22 ≤ t := fixed.1
  obtain ⟨a, M, ha⟩ := canonical_exists (orbit 196 (t - 14))
    (orbit_positive 196 (by decide) (t - 14))
  obtain ⟨b, N, hb⟩ := canonical_exists (orbit 196 (t - 13))
    (orbit_positive 196 (by decide) (t - 13))
  obtain ⟨c, H, hc⟩ := canonical_exists (orbit 196 (t - 12))
    (orbit_positive 196 (by decide) (t - 12))
  have clock14 : t - 14 + 1 = t - 13 := by omega
  have step14 : step (orbit 196 (t - 14)) = orbit 196 (t - 13) := by
    change orbit 196 (t - 14 + 1) = orbit 196 (t - 13)
    rw [clock14]
  have clock13 : t - 13 + 1 = t - 12 := by omega
  have step13 : step (orbit 196 (t - 13)) = orbit 196 (t - 12) := by
    change orbit 196 (t - 13 + 1) = orbit 196 (t - 12)
    rw [clock13]
  have clock12 : t - 12 + 1 = t - 11 := by omega
  have step12 : step (orbit 196 (t - 12)) = orbit 196 (t - 11) := by
    change orbit 196 (t - 12 + 1) = orbit 196 (t - 11)
    rw [clock12]
  have hAB := canonical_step_digits
    (orbit 196 (t - 14)) (orbit 196 (t - 13)) M N a b ha hb step14
  have hBC := canonical_step_digits
    (orbit 196 (t - 13)) (orbit 196 (t - 12)) N H b c hb hc step13
  have hCU := canonical_step_digits
    (orbit 196 (t - 12)) (orbit 196 (t - 11)) H K c u hc hu step12
  have hA := NormalizationBridge.canonical_admissible _ _ _ ha
  have restrictions := three_step_fixed_nine_source_restriction
    (columnSum a M) (columnSum b N) (columnSum c H) (columnSum u K)
    M N H K hA hAB.width hAB.columns hBC.width hBC.columns hCU.width
    hCU.columns fixed.2.1 hPorts.outer hPorts.second hPorts.third
    fixed.2.2.1
  exact ⟨fixed, a, b, c, M, N, H, ha, hb, hc, hAB, hBC, hCU, restrictions⟩

#print axioms actual_source_nine_one_more_step

end Direct196Nongrowth.KFourUnitFourZeroThirdEarlierStepActual
