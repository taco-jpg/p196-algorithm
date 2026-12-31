import P196.Direct196Nongrowth.TwoEntryActual1211718Obstruction
import P196.Direct196Nongrowth.TwoEntryOneNextContractionCore
import P196.Direct196Nongrowth.TwoEntryGrowingCoupledNineContext

/-!
SOURCE_ONLY_UNCOMPILED. Keep the SAME actual q and every existing
canonical/map/mode field. q3=1 forces physical q4=8 or17; the unchanged
actual prefix obstruction excludes8. The separate actual seven result
uses the same retained q→v→u ports, without a downstream guard premise.
No Original7 caller header is replaced or strengthened.
-/
namespace Direct196Nongrowth.TwoEntryActualOneNextContraction
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryPrefix30951Obstruction
open Direct196Nongrowth.TwoEntryActual1211718Obstruction
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
open Direct196Nongrowth.TwoEntryOneNextContractionCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineContext
set_option autoImplicit false
set_option Elab.async false

theorem actual_1211717_impossible
    (tau H : Nat) (d : Nat → Nat)
    (ht : 105 ≤ tau) (hcan : Canonical (orbit 196 tau) d H)
    (hprefix : wordPrefix (columnSum d H) 3 = [12,1,17])
    (h3 : columnSum d H 3 = 1) (h4 : columnSum d H 4 = 7) : False := by
  have ancestry := actual_12117_ancestry tau H d ht hcan hprefix
  rcases ancestry with
    ⟨_hcan, _hprefix, v, V, hv, _stepV, hVQ, vports, _vmem, _qdigits,
      u, U, hu, _stepU, hUV, uports, _umem, _vdigits⟩
  rcases vports with
    ⟨hHV, _vz, vend, _v0, _vl1, _vb1, _v1, _vl2, _vb2, _v2, vl3, vb3⟩
  rcases uports with
    ⟨hVU, _uz, uend, u0, _ul1, _ub1, u1, _ul2, _ub2, u2, ul3, ub3⟩
  subst H
  subst V
  have huA : Admissible U (columnSum u U) :=
    NormalizationBridge.canonical_admissible _ _ _ hu
  have hvA : Admissible U (columnSum v U) :=
    NormalizationBridge.canonical_admissible _ _ _ hv
  have hU : 6 ≤ U := by
    obtain ⟨e, K, he, lower, _upper⟩ :=
      DecimalWidthGrowth.numeric196_width_bounds (tau - 2)
    have sameWidth : K = U :=
      (SevenColumnKernel.PalindromeBridge.canonical_unique he hu).1
    omega
  obtain ⟨_v3, _vl4, _vb4, _v4, u3, _ul4, _ub4, u4⟩ :=
    retained_ng_maps_force_30951_tail_seven U
      (columnSum u U) (columnSum v U) (columnSum d U)
      huA hvA uend vend hUV.columns hVQ.columns (by omega)
      ul3 ub3 vl3 vb3 h3 h4
  obtain ⟨r, M, hr0, hRu, mapRu⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns
      (tau - 2) U u (by omega) hu
  have timeR : tau - 2 - 1 = tau - 3 := by omega
  have hr : Canonical (orbit 196 (tau - 3)) r M := by
    simpa only [timeR] using hr0
  obtain ⟨a, L, ha0, hAr, mapAr⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns
      (tau - 3) M r (by omega) hr
  have timeA : tau - 3 - 1 = tau - 4 := by omega
  have ha : Canonical (orbit 196 (tau - 4)) a L := by
    simpa only [timeA] using ha0
  exact no_two_incoming_three_zero_nine_five_one L M U
    (columnSum a L) (columnSum r M) (columnSum u U)
    (NormalizationBridge.canonical_admissible _ _ _ ha)
    (NormalizationBridge.canonical_admissible _ _ _ hr)
    hAr hRu mapAr mapRu hU u0 u1 u2 u3 u4

/-- The old actual predecessor record is retained first. The start state
is the existing coupled state at3; no new Original7 hypothesis is needed
to supply either it or the original t≥110 clock. -/
theorem retain_existing_one_next
    (t P : Nat) (d p g : Nat → Nat)
    (ht : 110 ≤ t)
    (old : ActualGrowingCoupledPredecessor t P d p g)
    (start : CoupledNineAt P (columnSum d P) p g 3) :
    ActualGrowingCoupledPredecessor t P d p g ∧
    ∃ w W, Canonical (orbit 196 (t - 5)) w W ∧
      step (orbit 196 (t - 5)) = orbit 196 (t - 4) ∧
      SameIncomingDigits w d W P ∧
      Surviving349 (columnSum w W) W P ∧
      Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum w W) 3) ∧
      Output349Digits d P ∧
      SameGrowingCoupledContext W P (columnSum w W) (columnSum d P) p g ∧
      (columnSum w W 3 = 1 →
        columnSum w W 4 = 17 ∧
        carry (columnSum w W) 4 = 0 ∧
        carry (columnSum w W) 5 = 1 ∧
        carry (columnSum w W) (W - 3) = 0 ∧
        carry (columnSum w W) (W - 4) = 1 ∧
        GrowingCoupledNineAt W P (columnSum w W) (columnSum d P) p g 3 ∧
        GrowingCoupledNineAt W P (columnSum w W) (columnSum d P) p g 4 ∧
        columnSum d P 3 = 9 ∧ columnSum d P 4 = 9 ∧
        p 3 = 9 ∧ p 4 = 9 ∧ g 3 = 9 ∧ g 4 = 9) := by
  have original := old
  rcases old with
    ⟨_ancestry, _context, w, W, hw, hstep, map, surviving, membership,
      digits, coupled⟩
  refine ⟨original, w, W, hw, hstep, map, surviving, membership,
    digits, coupled, ?_⟩
  intro hq3
  have hW : 5 ≤ W := by
    obtain ⟨e, K, he, lower, _upper⟩ :=
      DecimalWidthGrowth.numeric196_width_bounds (t - 5)
    have sameWidth : K = W :=
      (SevenColumnKernel.PalindromeBridge.canonical_unique he hw).1
    omega
  have ports := surviving
  rcases ports with
    ⟨_width, _zero, _end, q0, _l1, q1, _l2, qb1, q2, _l3, qb2, _inner⟩
  have hPrefix : wordPrefix (columnSum w W) 3 = [12,1,17] := by
    change [columnSum w W 0, columnSum w W 1, columnSum w W 2] = [12,1,17]
    rw [q0, q1, q2]
  obtain ⟨full3, full4, h3, h4, p3, p4, g3, g4, lq4, bq3, nextCases⟩ :=
    one_at_retained_nine W P (columnSum w W) (columnSum d P) p g
      coupled hW q0 q1 q2 qb1 qb2 start hq3
  rcases nextCases with eight | seventeen
  · exact False.elim
      (actual_1211718_impossible (t - 5) W w (by omega) hw hPrefix hq3 eight.1)
  · rcases seventeen with ⟨q4, lq5, bq4⟩
    exact ⟨q4, lq4, lq5, bq3, bq4, full3, full4, h3, h4, p3, p4, g3, g4⟩

#print axioms actual_1211717_impossible
#print axioms retain_existing_one_next
end Direct196Nongrowth.TwoEntryActualOneNextContraction
