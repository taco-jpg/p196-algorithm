import P196.Direct196Nongrowth.KFourUnitFourEighteenUpperNineActual
import P196.Direct196Nongrowth.KFourSixNineFourActualCore

/-!
The complete original29/original13 parent is retained on its SAME supplied rows.
The new actual-prefix bound applies to P = columnSum v J at clock t - 10.
The lower bound 16 is read only after the original E1 gate from the SAME
EarlierHighAlternatives. No j, m, k, following band, or new history input is added.
This excludes the selected unit-four/old-nine branch when E1 = 1; it does not
exclude the other original13 selectors or prove the global 196 conjecture.
SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourUnitFourEighteenHistoryActual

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
open Direct196Nongrowth.KFourUnitFourZeroThirdFinalLow
open Direct196Nongrowth.KFourUnitFourNineThirdDepartureActual
open Direct196Nongrowth.KFourUnitFourNineThirdFourteenSuccessorCore
open Direct196Nongrowth.KFourUnitFourNineThirdFourteenSuccessorActual
open Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingCore
open Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual
open Direct196Nongrowth.KFourUnitFourEighteenUpperNineCore

open Direct196Nongrowth.KFourUnitFourEighteenUpperNineActual

set_option autoImplicit false
set_option Elab.async false

private theorem selected_actual_prefix_fourth_bound
    (t R K J : Nat) (z w v : Nat → Nat)
    (hKeep : EarlierRowsRetained t R z w K v J)
    (hNine : columnSum w K 2 = 9) :
    columnSum v J 3 ≤ 11 := by
  rcases hKeep with ⟨_hw, _hWZ, _hWMap, _hWPrefix, _hWg, _hZ9,
    hv, _hVW, _hVMap, hVPrefix, hCoupled, _hHigh, _hNotW, _hNotV⟩
  have hJK : J = K := hVPrefix.width
  have selected : 7 ≤ J ∧ columnSum v J 2 = 4 := by
    rcases hCoupled with hZero | hThird
    · have hQzero := hZero.2.1
      omega
    · have hK7 := hThird.1
      have hP2 := hThird.2.2.1
      exact ⟨by omega, hP2⟩
  exact Direct196Nongrowth.KFourSixNineFourActualCore.actual_six_nine_four_fourth_le_eleven
    (t - 10) J v hv selected.1 hVPrefix.outer hVPrefix.second selected.2

theorem retained_lower_eighteen_small_z_excludes_one
    (t L W U V R M : Nat) (e g b x z y : Nat → Nat)
    (hOld : OriginalEarlierHighLowerEighteenSmallZ t L W U V R M e g b x z y) :
    columnSum e L 1 ≠ 1 := by
  rcases hOld with ⟨w, K, v, J, hKeep, _hAge, _hRows, _hC, m, _hFirst,
    _hLow, _hBack, _hCurrent, _hPrevious, _hBalance, _hZeroMinimum,
    _hNineMinimum, hDeparture, hNine, _hm3⟩
  have hUpper := selected_actual_prefix_fourth_bound t R K J z w v hKeep hNine
  intro hEone
  obtain ⟨j, k, _hTail, hAlternatives, _hRemaining⟩ := hDeparture hEone
  rcases hAlternatives with hZero | hHigh
  · have hQzero := hZero.1
    omega
  · have hLower : 16 ≤ columnSum v J 3 := hHigh.2.1
    omega

theorem same_supplied_earlier_high_lower_eighteen_history_exclusion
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
    (((((((((((((((columnSum e L 1 = 1 →
      ReverseContinuedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U) ∧
    OriginalPreviousImage t R M z y) ∧
    OriginalEarlierImage t R z) ∧
    OriginalEarlierHigh t L W U V R M e g b x z y) ∧
    OriginalEarlierHighNineThird t L W U V R M e g b x z y) ∧
    OriginalEarlierHighNineBoundary t L W U V R M e g b x z y) ∧
    OriginalEarlierHighFourteenSuccessor t L W U V R M e g b x z y) ∧
    OriginalEarlierHighSevenFollowing t L W U V R M e g b x z y) ∧
    OriginalEarlierHighLowerImmediate t L W U V R M e g b x z y) ∧
    OriginalEarlierHighLowerThirteenExcluded t L W U V R M e g b x z y) ∧
    OriginalEarlierHighLowerNextColumns t L W U V R M e g b x z y) ∧
    OriginalEarlierHighLowerEighteenSeven t L W U V R M e g b x z y) ∧
    OriginalEarlierHighLowerEighteenUpper t L W U V R M e g b x z y) ∧
    OriginalEarlierHighLowerEighteenAge t L W U V R M e g b x z y) ∧
    OriginalEarlierHighLowerEighteenSmallZ t L W U V R M e g b x z y) ∧ columnSum e L 1 ≠ 1 := by
  have hOld := same_supplied_earlier_high_lower_eighteen_small_z
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp
  have hNoOne := retained_lower_eighteen_small_z_excludes_one
    t L W U V R M e g b x z y hOld.2
  exact ⟨hOld, hNoOne⟩

theorem complete_four_first_hit_unit_four_lower_eighteen_history_exclusion (t L W : Nat) (d e g : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1)))
    (hfull : FullProfiledRun t L 4 d e)
    (hg : Canonical (orbit 196 (t - 4)) g W)
    (hov : carry (columnSum g W) W = 1) :
    StrongFourFirstHit t L W d e g ∧
    ∃ (b : Nat → Nat) (U : Nat),
      Canonical (orbit 196 (t - 5)) b U ∧
      nextWidth (columnSum b U) U = W ∧
      (∀ i, i < W → nextColumns (columnSum b U) U i = columnSum g W i) ∧
      ((carry (columnSum b U) U = 0 ∧ columnSum b U 0 = 5 ∧
        carry (columnSum b U) (U - 1) = 0 ∧
        (columnSum b U 1 = 0 ∨ columnSum b U 1 = 1 ∨
          columnSum b U 1 = 4 ∨ columnSum b U 1 = 5)) ∨
       (carry (columnSum b U) U = 1 ∧ columnSum b U 0 = 9 ∧
        carry (columnSum b U) (U - 1) = 1 ∧
        (columnSum b U 1 = 9 ∨ columnSum b U 1 = 10 ∨
          columnSum b U 1 = 11 ∨ columnSum b U 1 = 12))) ∧
      ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9) → ¬ (b 0 = 2 ∧ b 1 = 2 ∧ b 2 = 5)) ∧
      (columnSum b U 0 = 5 →
        ((b 0 = 2 ∧ b (U - 1) = 3) ∨ (b 0 = 4 ∧ b (U - 1) = 1))) ∧
      ¬ Palindrome (step (step (step (orbit 196 (t - 5))))) ∧
      ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9 ∧ b 0 = 4) →
        ∃ (x : Nat → Nat) (V : Nat),
          Canonical (orbit 196 (t - 6)) x V ∧
          step (orbit 196 (t - 6)) = orbit 196 (t - 5) ∧
          U = V + 1 ∧ 3 ≤ V ∧
    carry (columnSum x V) V = 1 ∧
    columnSum x V 0 = 14 ∧ columnSum x V 1 = 9 ∧ columnSum x V 2 = 9 ∧
    carry (columnSum x V) 1 = 1 ∧ carry (columnSum x V) 2 = 1 ∧
    carry (columnSum x V) 3 = 1 ∧
    carry (columnSum x V) (V - 1) = 0 ∧
    carry (columnSum x V) (V - 2) = 0 ∧
    carry (columnSum x V) (V - 3) = 0 ∧
    b (U - 1) = 1 ∧ b 1 = 0 ∧ b 2 = 0 ∧
    b (U - 2) = 4 ∧ b (U - 3) = 9 ∧ b (U - 4) = 9) ∧
      ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9 ∧ b 0 = 4) →
        ∃ (x : Nat → Nat) (V : Nat) (z y : Nat → Nat) (R M : Nat),
          Canonical (orbit 196 (t - 6)) x V ∧
          Canonical (orbit 196 (t - 8)) z R ∧
          Canonical (orbit 196 (t - 7)) y M ∧
          step (orbit 196 (t - 8)) = orbit 196 (t - 7) ∧
          step (orbit 196 (t - 7)) = orbit 196 (t - 6) ∧
          step (orbit 196 (t - 6)) = orbit 196 (t - 5) ∧
          ((((U = V + 1 ∧ 3 ≤ V ∧
    carry (columnSum x V) V = 1 ∧
    columnSum x V 0 = 14 ∧ columnSum x V 1 = 9 ∧ columnSum x V 2 = 9 ∧
    carry (columnSum x V) 1 = 1 ∧ carry (columnSum x V) 2 = 1 ∧
    carry (columnSum x V) 3 = 1 ∧
    carry (columnSum x V) (V - 1) = 0 ∧
    carry (columnSum x V) (V - 2) = 0 ∧
    carry (columnSum x V) (V - 3) = 0 ∧
    b (U - 1) = 1 ∧ b 1 = 0 ∧ b 2 = 0 ∧
    b (U - 2) = 4 ∧ b (U - 3) = 9 ∧ b (U - 4) = 9) ∧
    (M = V ∧ carry (columnSum y M) M = 0 ∧
    x 0 = 7 ∧ x (V - 1) = 7 ∧ x 1 = 4 ∧ x (V - 2) = 5 ∧
    columnSum y M 0 = 7 ∧ columnSum y M 1 = 4 ∧
    carry (columnSum y M) 1 = 0 ∧ carry (columnSum y M) 2 = 0 ∧
    carry (columnSum y M) (M - 1) = 0 ∧
    carry (columnSum y M) (M - 2) = 1 ∧
    carry (columnSum y M) (M - 3) = 1 ∧
    ((columnSum y M 2 = 9 ∧ carry (columnSum y M) 3 = 0 ∧
      x 2 = 9 ∧ x (V - 3) = 0) ∨
     (columnSum y M 2 = 14 ∧ carry (columnSum y M) 3 = 1 ∧
      x 2 = 4 ∧ x (V - 3) = 5)))) ∧
    (R = M ∧ carry (columnSum z R) R = 0 ∧
    y 0 = 3 ∧ y (M - 1) = 4 ∧ y 1 = 2 ∧ y (M - 2) = 2 ∧
    columnSum z R 0 = 3 ∧ columnSum z R 1 = 12 ∧
    carry (columnSum z R) 1 = 0 ∧ carry (columnSum z R) 2 = 1 ∧
    carry (columnSum z R) (R - 1) = 1 ∧
    carry (columnSum z R) (R - 2) = 0 ∧
    ¬ (y 0 = 6 ∧ y (M - 1) = 1) ∧
    ((columnSum y M 2 = 9 ∧ columnSum z R 2 = 4 ∧
      carry (columnSum z R) 3 = 0 ∧ carry (columnSum z R) (R - 3) = 0 ∧
      y 2 = 5 ∧ y (M - 3) = 4) ∨
     (columnSum y M 2 = 9 ∧ columnSum z R 2 = 9 ∧
      carry (columnSum z R) 3 = 1 ∧ carry (columnSum z R) (R - 3) = 0 ∧
      y 2 = 0 ∧ y (M - 3) = 9) ∨
     (columnSum y M 2 = 14 ∧ columnSum z R 2 = 6 ∧
      carry (columnSum z R) 3 = 0 ∧ carry (columnSum z R) (R - 3) = 1 ∧
      y 2 = 7 ∧ y (M - 3) = 7)))) ∧
          (columnSum e L 1 = 1 →
            IncomingInteriorRestriction (columnSum x V) (columnSum b U)
              (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U)) ∧
          ((((((((((((((((columnSum e L 1 = 1 →
      ReverseContinuedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U) ∧
    OriginalPreviousImage t R M z y) ∧
    OriginalEarlierImage t R z) ∧
    OriginalEarlierHigh t L W U V R M e g b x z y) ∧
    OriginalZeroThirdFinalLow t L W U V R M e g b x z y) ∧
          OriginalEarlierHighNineThird t L W U V R M e g b x z y) ∧
          OriginalEarlierHighNineBoundary t L W U V R M e g b x z y) ∧
          OriginalEarlierHighFourteenSuccessor t L W U V R M e g b x z y) ∧
          OriginalEarlierHighSevenFollowing t L W U V R M e g b x z y) ∧
          OriginalEarlierHighLowerImmediate t L W U V R M e g b x z y) ∧
          OriginalEarlierHighLowerThirteenExcluded t L W U V R M e g b x z y) ∧
          OriginalEarlierHighLowerNextColumns t L W U V R M e g b x z y) ∧
          OriginalEarlierHighLowerEighteenSeven t L W U V R M e g b x z y) ∧
          OriginalEarlierHighLowerEighteenUpper t L W U V R M e g b x z y) ∧
          OriginalEarlierHighLowerEighteenAge t L W U V R M e g b x z y) ∧
          (OriginalEarlierHighLowerEighteenSmallZ t L W U V R M e g b x z y ∧ columnSum e L 1 ≠ 1))) := by
  obtain ⟨hOld, b, U, hb, hwidth, hcolumns, hmodes, h225, houter, hNoEarly,
    hIncoming, hThird⟩ :=
    complete_four_first_hit_unit_four_lower_eighteen_small_z
      t L W d e g ht hcan hfirst hpal hfull hg hov
  refine ⟨hOld, b, U, hb, hwidth, hcolumns, hmodes, h225, houter, hNoEarly,
    hIncoming, ?_⟩
  rintro ⟨h0, h1, h2, hUnit⟩
  obtain ⟨x, V, z, y, R, M, hx, hz, hy, hZY, hYX, hXB,
    hPortsAndInterior, hOldTail⟩ := hThird ⟨h0, h1, h2, hUnit⟩
  have hNoOne := retained_lower_eighteen_small_z_excludes_one
    t L W U V R M e g b x z y hOldTail.2
  exact ⟨x, V, z, y, R, M, hx, hz, hy, hZY, hYX, hXB,
    hPortsAndInterior, hOldTail.1, hOldTail.2, hNoOne⟩

#print axioms retained_lower_eighteen_small_z_excludes_one
#print axioms same_supplied_earlier_high_lower_eighteen_history_exclusion
#print axioms complete_four_first_hit_unit_four_lower_eighteen_history_exclusion

end Direct196Nongrowth.KFourUnitFourEighteenHistoryActual
