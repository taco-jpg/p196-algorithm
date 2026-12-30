import P196.Direct196Nongrowth.KFourUnitFourNineThirdSevenFollowingActual
import P196.Direct196Nongrowth.KFourUnitFourEighteenUpperNineCore

/-!
SAME original29/original13 witnesses; the complete age parent is retained.
Only the E18 alternative Z7 = 9 is removed. The E1 gate, original k,
all other current-column alternatives and all actual-history inputs remain.
SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourUnitFourEighteenUpperNineActual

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

set_option autoImplicit false
set_option Elab.async false

def OriginalEarlierHighLowerEighteenSmallZ (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) : Prop :=
  ∃ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J : Nat),
    EarlierRowsRetained t R z w K v J ∧
    (110 ≤ t ∧ t + 2 ≤ 4 * K ∧ 2 * K + 2 ≤ t ∧ 28 ≤ K ∧ K ≠ 15) ∧
    FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
      (columnSum y M) (columnSum x V) K ∧
    CoupledRows (columnSum x V) (columnSum b U)
      (columnSum g W) (columnSum e L) V U ∧
    ∃ m, FirstHighCut (columnSum v J) K 3 m ∧
      w m = columnSum v J m - 10 ∧
      w (K - 1 - m) = columnSum v J m - 10 + carry (columnSum v J) (K - 1 - m) ∧
      columnSum w K m = 2 * (columnSum v J m - 10) +
        carry (columnSum v J) (K - 1 - m) ∧
      ((columnSum v J (m - 1) ≤ 8 ∧ carry (columnSum v J) (K - m + 1) = 0 ∧
          columnSum w K (m - 1) = 2 * columnSum v J (m - 1) + 1) ∨
        (columnSum v J (m - 1) = 9 ∧ carry (columnSum v J) (K - m + 1) = 1 ∧
          columnSum w K (m - 1) = 9)) ∧
      (columnSum z R m +
          10 * (carry (columnSum w K) (m + 1) + carry (columnSum w K) (K - m + 1)) =
        2 * (columnSum v J m - 10) + carry (columnSum v J) (K - 1 - m) +
          columnSum w K (m - 1) + carry (columnSum w K) m +
          carry (columnSum w K) (K - m)) ∧
      (columnSum w K 2 = 0 → 4 ≤ m) ∧
      (columnSum w K 2 = 9 → m = 3) ∧
      (columnSum e L 1 = 1 →
        ∃ j k,
          RetainedDepartureAt (columnSum x V) (columnSum b U)
            (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U j k ∧
          EarlierHighAlternatives (columnSum v J) (columnSum w K) (columnSum z R) K j k ∧
          (columnSum w K 2 = 9 → m ≤ j ∧ m < k) ∧
          m ≤ j ∧ m < k ∧
          columnSum w K (m - 2) = 18 ∧ columnSum w K (m - 1) = 9 ∧
          ¬ (columnSum w K (m - 2) = 9 ∧ columnSum w K (m - 1) = 9) ∧
          NineThirdCurrentRows (columnSum v J) (columnSum w K)
            (columnSum z R) (columnSum y M) (columnSum x V) K j ∧
          (j = 3 ∧ columnSum w K 3 = 14 →
            FourteenEndpointSuccessor (columnSum v J) (columnSum w K)
              (columnSum z R) (columnSum y M) (columnSum x V)
              (columnSum b U) (columnSum g W) (columnSum e L) K U ∧
            (backCarry (columnSum y M) (K + 1) 4 = 0 → 6 ≤ k ∧ 10 ≤ K) ∧
            (backCarry (columnSum y M) (K + 1) 4 = 1 → 5 ≤ k)) ∧
          (j = 3 ∧ columnSum w K 3 = 15 ∧ columnSum y M 3 = 13 →
            backCarry (columnSum y M) (K + 1) 4 = 1 ∧
            columnSum x V 3 = 7 ∧ columnSum e L 3 = 5 ∧
            backCarry (columnSum b U) U 4 = 0 ∧
            5 ≤ columnSum z R 4 ∧ 10 ≤ columnSum y M 4) ∧
          (j = 3 ∧ columnSum w K 3 = 15 ∧ columnSum y M 3 = 13 →
            SevenFiveFollowing (columnSum x V) (columnSum b U)
              (columnSum g W) (columnSum e L) V U 3 k) ∧
          (j = 3 ∧ columnSum w K 3 = 15 ∧ columnSum y M 3 = 13 ∧
              columnSum e L 4 = 4 →
            ((columnSum x V 4 = 11 ∧ columnSum y M 4 = 15 ∧ columnSum z R 4 = 7 ∧
            ((columnSum w K 4 = 1 ∧ carry (columnSum w K) 5 = 0 ∧
                backCarry (columnSum w K) K 4 = 0) ∨
              (columnSum w K 4 = 10 ∧ carry (columnSum w K) 5 = 1 ∧
                backCarry (columnSum w K) K 4 = 1)) ∧
            LowerMiddleNineCut (columnSum g W) (columnSum e L) U 5 ∧
            columnSum g W 5 ≤ 8 ∧ columnSum e L 5 = columnSum g W 5 + 10 ∧
            10 ≤ columnSum e L 5 ∧ columnSum e L 5 ≤ 18 ∧ 5 ≤ k ∧
            2 * 5 < U + 1 ∧ row3 (columnSum e L) (U + 1) 5 ≤ 9) ∧
            columnSum e L 5 ≠ 13) ∧
            (columnSum e L 5 = 14 ∨ columnSum e L 5 = 15 ∨ columnSum e L 5 = 18) ∧
            5 ≤ k ∧ LowerFourNextColumns
              (columnSum w K) (columnSum z R) (columnSum y M)
              (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L) K U ∧
            (columnSum e L 5 = 18 →
              ((15 ≤ K ∧ 2 * 7 < U + 1 ∧
              carry (columnSum x V) 7 = 1 ∧ carry (columnSum b U) 7 = 1 ∧ 9 ≤ (columnSum b U) 7 ∧ carry (columnSum b U) 8 = 1 ∧
              (columnSum b U) 7 + 10 * carry (columnSum x V) 8 = (columnSum x V) 7 + 9 + backCarry (columnSum x V) (K + 1) 7 ∧
              (columnSum g W) 7 + 20 = 2 * (columnSum b U) 7 + 1 + backCarry (columnSum b U) U 8 ∧
              carry (columnSum g W) 7 = 0 ∧ backCarry (columnSum g W) U 6 = 0 ∧
              (columnSum e L) 7 + 10 * carry (columnSum g W) 8 = (columnSum g W) 7 + 1 + backCarry (columnSum g W) U 7 ∧
              (((columnSum g W) 7 ≤ 8 ∧ carry (columnSum g W) 8 = 0 ∧ backCarry (columnSum g W) U 7 = 0 ∧ (columnSum e L) 7 = (columnSum g W) 7 + 1) ∨
                (10 ≤ (columnSum g W) 7 ∧ (columnSum g W) 7 ≤ 17 ∧ carry (columnSum g W) 8 = 1 ∧ backCarry (columnSum g W) U 7 = 1 ∧
                  (columnSum e L) 7 + 8 = (columnSum g W) 7)) ∧
              carry (columnSum e L) 7 = 1 ∧ carry (row1 (columnSum e L) (U + 1)) 7 = 1 ∧
              carry (row2 (columnSum e L) (U + 1)) 7 + backCarry (row1 (columnSum e L) (U + 1)) (U + 1) 7 = 1 ∧
              1 ≤ (columnSum e L) 7 ∧ (columnSum e L) 7 ≤ 9 ∧ (columnSum e L) 7 ≠ 3 ∧ (columnSum e L) 7 ≠ 8) ∧
              carry (columnSum z R) 7 = 1 ∧ carry (columnSum y M) 7 = 0 ∧ carry (columnSum y M) 8 = 0 ∧
              1 ≤ (columnSum y M) 7 ∧ (columnSum y M) 7 ≤ 9 ∧ 2 ≤ (columnSum x V) 7 ∧ (columnSum x V) 7 ≤ 18 ∧
              (columnSum x V) 7 = 2 * (columnSum y M) 7 + backCarry (columnSum y M) (K + 1) 8 ∧
              ((columnSum z R) 7 ≤ 4 ∨
                ((columnSum z R) 7 = 9 ∧ (columnSum y M) 7 = 9 ∧ (columnSum x V) 7 = 18 ∧
                  backCarry (columnSum z R) (K + 1) 8 = 0 ∧ backCarry (columnSum y M) (K + 1) 8 = 0)) ∧
              (K = 15 →
                ((columnSum z R) 7 = 2 ∧ (columnSum y M) 7 = 5 ∧ (columnSum x V) 7 = 10 ∧ (columnSum b U) 7 = 10 ∧ (columnSum b U) 8 = 2 ∧
                  (columnSum g W) 7 = 1 ∧ (columnSum g W) 8 = 6 ∧ (columnSum e L) 7 = 2 ∧ (columnSum e L) 8 = 7 ∧
                  (columnSum w K) 6 = 0 ∧ (columnSum w K) 7 = 2 ∧ carry (columnSum w K) 7 = 0 ∧ carry (columnSum w K) 8 = 0 ∧
                  backCarry (columnSum w K) K 6 = 0 ∧ backCarry (columnSum w K) K 7 = 0) ∨
                ((columnSum z R) 7 = 3 ∧ (columnSum y M) 7 = 7 ∧ (columnSum x V) 7 = 14 ∧ (columnSum b U) 7 = 14 ∧ (columnSum b U) 8 = 10 ∧
                  (columnSum g W) 7 = 10 ∧ (columnSum g W) 8 = 2 ∧ (columnSum e L) 7 = 2 ∧ (columnSum e L) 8 = 3 ∧
                  (columnSum w K) 7 = 12 ∧ carry (columnSum w K) 8 = 1 ∧ backCarry (columnSum w K) K 7 = 1 ∧
                  (((columnSum w K) 6 = 0 ∧ carry (columnSum w K) 7 = 0 ∧ backCarry (columnSum w K) K 6 = 0) ∨
                   ((columnSum w K) 6 = 9 ∧ carry (columnSum w K) 7 = 1 ∧ backCarry (columnSum w K) K 6 = 1))))) ∧
              columnSum z R 7 ≤ 4)))
      ∧ columnSum w K 2 = 9 ∧ m = 3

theorem original_earlier_high_lower_eighteen_small_z
    (t L W U V R M : Nat) (e g b x z y : Nat → Nat)
    (hp : RetainedIncomingPorts U V R M b x z y)
    (hOld : OriginalEarlierHighLowerEighteenAge t L W U V R M e g b x z y) :
    OriginalEarlierHighLowerEighteenSmallZ t L W U V R M e g b x z y := by
  rcases hOld with ⟨w, K, v, J, hKeep, hAge, hRows, hC, m, hFirst,
    hLow, hBack, hCurrent, hPrevious, hBalance, hZeroMinimum, hNineMinimum,
    hDeparture, hNine, hm3⟩
  have hKeepFull := hKeep
  rcases hKeep with ⟨_hw, _hWZ, _hWMap, hWPrefix, hWg, _hZ9,
    _hv, _hVW, _hVMap, _hVPrefix, _hCoupled, _hHigh, _hNotW, _hNotV⟩
  have hRK : R = K + 1 := by
    rcases hWPrefix with hng | hg
    · have hn := hng.2.1
      omega
    · exact hg.1
  have hRM : R = M := hp.2.1
  have hMV : M = V := hp.1.2.1
  have hVK : V = K + 1 := by omega
  have hCoupledRows : CoupledRows (columnSum x V) (columnSum b U)
      (columnSum g W) (columnSum e L) (K + 1) U := by
    simpa only [hVK] using hC
  have hK28 : 28 ≤ K := hAge.2.2.2.1
  refine ⟨w, K, v, J, hKeepFull, hAge, hRows, hC, m, hFirst,
    hLow, hBack, hCurrent, hPrevious, hBalance, hZeroMinimum, hNineMinimum,
    ?_, hNine, hm3⟩
  intro hEone
  obtain ⟨j, k, hTail, hAlternatives, hNineOrder, hMJ, hMK,
    hPrev18, hPrev9, hNotPair, hCurrentRows, hFourteen, hThirteen, hSeven, hImmediate⟩ :=
    hDeparture hEone
  refine ⟨j, k, hTail, hAlternatives, hNineOrder, hMJ, hMK,
    hPrev18, hPrev9, hNotPair, hCurrentRows, hFourteen, hThirteen, hSeven, ?_⟩
  rintro ⟨hj, hQ15, hY13, hE4⟩
  obtain ⟨hPrevious, hValues, hFive, hColumns, hColumnSeven⟩ :=
    hImmediate ⟨hj, hQ15, hY13, hE4⟩
  refine ⟨hPrevious, hValues, hFive, hColumns, ?_⟩
  intro hE18
  have hSevenFull := hColumnSeven hE18
  refine ⟨hSevenFull, ?_⟩
  rcases hSevenFull with ⟨hDown, _zLow7, _yLow7, _yLow8,
    _yLower, _yUpper, _aLower, _aUpper, _aBalance, hZCases, _hCentre⟩
  rcases hZCases with hSmall | hNineAtSeven
  · exact hSmall
  · have hZ7 := hNineAtSeven.1
    rcases hDown with ⟨_k15, _room, _aLow7, _bLow7, _bLower,
      _bLow8, _ab7, _bg7, _gLow7, _gBack6, _ge7, hGCases,
      _eLow7, _fLow7, _hLink, _eLower, _eUpper, _eNotThree, _eNotEight⟩
    have hG7 : columnSum g W 7 ≤ 17 := by
      rcases hGCases with ⟨hSmallG, _gl, _gb, _ge⟩ |
        ⟨_gLower, hUpperG, _gl, _gb, _ge⟩ <;> omega
    rcases hColumns with ⟨_bLow6, _gLow6, hPhases⟩
    rcases hPhases with hNineAtFive | hEighteen
    · rcases hNineAtFive with ⟨_a9, _y9, _z9, _qCases, _yl6, _yb6,
        _zl6, _zb6, _al6, hValue⟩
      rcases hValue with h14 | h15
      · have h14Value := h14.1
        omega
      · have h15Value := h15.1
        omega
    · rcases hEighteen with ⟨_e18, _g8, _b3, _a1, yZero, zTen,
        qModes, _aLow6, _aBack5, _aBack6, _bBack6, _eBack6,
        qSix, zNine, yNine, aEighteen, bTen, _gOne, _eNine,
        zBack7, yBack7, _eBack7, _bBack7, _eLow6, _fLow6, _hLow6⟩
      exact False.elim
        (Direct196Nongrowth.KFourUnitFourEighteenUpperNineCore.lower_eighteen_z_seven_nine_impossible
          (columnSum v J) (columnSum w K) (columnSum z R) (columnSum y M)
          (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L)
          K U hRows hCoupledRows hK28 qModes qSix zTen zNine
          yZero yNine zBack7 yBack7 aEighteen bTen hG7 hZ7)

theorem same_supplied_earlier_high_lower_eighteen_small_z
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
    ((((((((((((((columnSum e L 1 = 1 →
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
    OriginalEarlierHighLowerEighteenSmallZ t L W U V R M e g b x z y := by
  have hOld := same_supplied_earlier_high_lower_eighteen_age
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp
  have hNew := original_earlier_high_lower_eighteen_small_z
    t L W U V R M e g b x z y hp hOld.2
  exact ⟨hOld, hNew⟩

theorem complete_four_first_hit_unit_four_lower_eighteen_small_z (t L W : Nat) (d e g : Nat → Nat)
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
          OriginalEarlierHighLowerEighteenSmallZ t L W U V R M e g b x z y)) := by
  obtain ⟨hOld, b, U, hb, hwidth, hcolumns, hmodes, h225, houter, hNoEarly,
    hIncoming, hThird⟩ :=
    complete_four_first_hit_unit_four_lower_eighteen_age
      t L W d e g ht hcan hfirst hpal hfull hg hov
  refine ⟨hOld, b, U, hb, hwidth, hcolumns, hmodes, h225, houter, hNoEarly,
    hIncoming, ?_⟩
  rintro ⟨h0, h1, h2, hUnit⟩
  obtain ⟨x, V, z, y, R, M, hx, hz, hy, hZY, hYX, hXB,
    hPortsAndInterior, hOldTail⟩ := hThird ⟨h0, h1, h2, hUnit⟩
  have hp : RetainedIncomingPorts U V R M b x z y := hPortsAndInterior.1
  have hNew := original_earlier_high_lower_eighteen_small_z
    t L W U V R M e g b x z y hp hOldTail.2
  exact ⟨x, V, z, y, R, M, hx, hz, hy, hZY, hYX, hXB,
    hPortsAndInterior, ⟨hOldTail, hNew⟩⟩

#print axioms OriginalEarlierHighLowerEighteenSmallZ
#print axioms original_earlier_high_lower_eighteen_small_z
#print axioms same_supplied_earlier_high_lower_eighteen_small_z
#print axioms complete_four_first_hit_unit_four_lower_eighteen_small_z

end Direct196Nongrowth.KFourUnitFourEighteenUpperNineActual
