import P196.Direct196Nongrowth.KFourUnitFourZeroThirdAncestryExclusionActual
import P196.Direct196Nongrowth.KFourSixNineFourActualCore

/-!
The retained nine-third predicate gives contradictory bounds on the SAME Q3.
Its existing m=3 current-pair equation and the shared P3 upper bound give
Q3 at most 3. Its true reflected Q carry gives Q3 at least 9.
No departure, E1, new order, or extra history premise is used.
SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourUnitFourNineThirdImpossibleActual

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.FourEntryStrong
open Direct196Nongrowth.FullProfiledFrontier
open Direct196Nongrowth.KFourPositiveSecondCore
open Direct196Nongrowth.KFourPositiveContinuationCore
open Direct196Nongrowth.KFourPositiveExitResetCore
open Direct196Nongrowth.KFourUnitFourPositiveInteriorCore
open Direct196Nongrowth.KFourUnitFourPositiveInterior
open Direct196Nongrowth.KFourUnitFourExitSix
open Direct196Nongrowth.KFourUnitFourCoupledExitCore

open Direct196Nongrowth.KFourPositiveResetCore
open Direct196Nongrowth.KFourUnitFourCoupledExits
open Direct196Nongrowth.KFourUnitFourSmallCouplingCore

open Direct196Nongrowth.KFourUnitFourSmallCouplings
open Direct196Nongrowth.KFourUnitFourReverseDepartureCore

open Direct196Nongrowth.KFourUnitFourReverseNormalForm
open Direct196Nongrowth.KFourUnitFourReverseContinuationCore


open Direct196Nongrowth.KFourUnitFourReverseContinuation
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.KFourUnitFourReturnPhysicalAncestry
open Direct196Nongrowth.KFourUnitFourPreviousImageActual
open Direct196Nongrowth.KFourUnitFourEarlierImageCore

open Direct196Nongrowth.KFourUnitFourEarlierImageActual
open Direct196Nongrowth.KFourUnitFourEarlierHighCore


open Direct196Nongrowth.KFourUnitFourEarlierHighActual
open Direct196Nongrowth.KFourUnitFourZeroThirdAncestryCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceImpossibleActual
open Direct196Nongrowth.KFourUnitFourZeroThirdAncestryExclusionActual

set_option autoImplicit false
set_option Elab.async false

theorem original_earlier_high_nine_third_impossible
    (t L W U V R M : Nat) (e g b x z y : Nat → Nat)
    (hOld : OriginalEarlierHighNineThird t L W U V R M e g b x z y) :
    False := by
  rcases hOld with ⟨w, K, v, J, hKeep, hRows, m, _hFirst,
    _hLow, _hBack, hCurrent, _hPrevious, _hBalance, _hZeroMinimum,
    _hNineMinimum, _hDeparture, hNine, hm3⟩
  rcases hKeep with ⟨_hw, _hWZ, _hWMap, _hWPrefix, _hWg, _hZ9,
    hv, _hVW, _hVMap, hVPrefix, hCoupled, _hHigh, _hNotW, _hNotV⟩
  have hJK : J = K := hVPrefix.width
  rcases hCoupled with hz0 | hz9
  · have hQzero := hz0.2.1
    omega
  · rcases hz9 with ⟨hK7, _hQ2, hP2, _hPlow, _hPback, _hw2, _hwh2,
      _hQlow, _hQback2, hQback3, _hz2, _hzh2⟩
    have hUpper : columnSum v J 3 ≤ 11 :=
      Direct196Nongrowth.KFourSixNineFourActualCore.actual_six_nine_four_fourth_le_eleven
        (t - 10) J v hv (by omega) hVPrefix.outer hVPrefix.second hP2
    have hPbit : carry (columnSum v J) (K - 1 - 3) ≤ 1 :=
      carry_bounded (columnSum v J) K hRows.p_admissible.2.2.1
        (K - 1 - 3) (by omega)
    have hPair : columnSum w K 3 =
        2 * (columnSum v J 3 - 10) +
          carry (columnSum v J) (K - 1 - 3) := by
      simpa only [hm3] using hCurrent
    have hQupper : columnSum w K 3 ≤ 3 := by omega
    have hQbit : carry (columnSum w K) (K - 1 - 3) ≤ 1 :=
      carry_bounded (columnSum w K) K hRows.w_admissible.2.2.1
        (K - 1 - 3) (by omega)
    have hQstep := (folded_carry_transition (columnSum w K) K 3
      (by omega) hRows.w_admissible.2.2.2.1).2
    rw [hQback3] at hQstep
    have hQlower : 9 ≤ columnSum w K 3 := by omega
    omega

theorem same_supplied_unit_four_nine_third_impossible
    (t L W U V R M : Nat) (d e g b x z y : Nat → Nat)
    (hF : StrongFourFirstHit t L W d e g)
    (hb : Canonical (orbit 196 (t - 5)) b U)
    (hwidth : nextWidth (columnSum b U) U = W)
    (hcolumns : ∀ i, i < W → nextColumns (columnSum b U) U i = columnSum g W i)
    (hmodes : PreviousDomain (columnSum b U) U)
    (hx : Canonical (orbit 196 (t - 6)) x V)
    (hz : Canonical (orbit 196 (t - 8)) z R)
    (hy : Canonical (orbit 196 (t - 7)) y M)
    (hZY : step (orbit 196 (t - 8)) = orbit 196 (t - 7))
    (hYX : step (orbit 196 (t - 7)) = orbit 196 (t - 6))
    (hXB : step (orbit 196 (t - 6)) = orbit 196 (t - 5))
    (h0 : columnSum b U 0 = 5) (h1 : columnSum b U 1 = 4)
    (h2 : columnSum b U 2 = 9)
    (hp : RetainedIncomingPorts U V R M b x z y) :
    False := by
  have hOld := same_supplied_earlier_high_nine_third
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp
  exact original_earlier_high_nine_third_impossible
    t L W U V R M e g b x z y hOld.2

#print axioms original_earlier_high_nine_third_impossible
#print axioms same_supplied_unit_four_nine_third_impossible

end Direct196Nongrowth.KFourUnitFourNineThirdImpossibleActual
