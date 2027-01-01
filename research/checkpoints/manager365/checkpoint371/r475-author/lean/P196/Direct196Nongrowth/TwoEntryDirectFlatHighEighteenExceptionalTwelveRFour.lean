import P196.Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExceptionalTwelvePredecessor

/-!
SOURCE_ONLY_UNCOMPILED.
Retain the entire R474/original17 result. In the same exceptional A12 branch,
join the actual B/C/E cells at s-12 to the F9 growing cell and its true predecessor.
The two R9 alternatives force an A-linked lower bound at least4 while the same
R/U/V cuts force at most1. Only the R4/A0 branch remains, with a new actual
B0/C10/E4/F14 predecessor profile and intrinsic17<=s. No transport is selected.
-/
set_option autoImplicit false
set_option Elab.async false
namespace Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExceptionalTwelveRFour
open DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryTenContinuationTransportCore
open Direct196Nongrowth.TwoEntryTenEightFirstExitCore
open Direct196Nongrowth.TwoEntryTenSeventeenAncestorPorts
open Direct196Nongrowth.TwoEntryTenSeventeenOuterPorts
open Direct196Nongrowth.TwoEntryTenSeventeenShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenSixShortExit
open Direct196Nongrowth.TwoEntryTenSeventeenFifteenLongPhase
open Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport
open Direct196Nongrowth.TwoEntryTenSixDepartureTransition
open Direct196Nongrowth.TwoEntryTenFifteenPhaseDeparture
open Direct196Nongrowth.TwoEntryReversedHNineTransport
open Direct196Nongrowth.TwoEntryReversedHFifteenComposition
open Direct196Nongrowth.TwoEntryReversedHSixExit
open Direct196Nongrowth.TwoEntryReversedHFourTransport
open Direct196Nongrowth.TwoEntryResolvedHDepartures
open Direct196Nongrowth.TwoEntryReversedClusterCertificate
open Direct196Nongrowth.TwoEntryTenOneTwoStepReturn
open Direct196Nongrowth.TwoEntryDirectFlatUVInverse
open Direct196Nongrowth.TwoEntryDirectFlatUVCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighTransport
open Direct196Nongrowth.TwoEntryTenEighteenDepartureExit
open Direct196Nongrowth.TwoEntryTenNineDepartureExit
open Direct196Nongrowth.TwoEntryTenNineZeroCarryGate
open Direct196Nongrowth.TwoEntryTenNineRIncomingGate
open Direct196Nongrowth.TwoEntryTenOnePhaseDeparture
open Direct196Nongrowth.TwoEntryTenOneZeroOrdinaryContinuation
open Direct196Nongrowth.TwoEntryResolvedHClusterAttachment
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExit
open Direct196Nongrowth.TwoEntryTenNineAIncomingGate
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorCut
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorExclusion
open Direct196Nongrowth.TwoEntryTenNineBIncomingGate
open Direct196Nongrowth.TwoEntryTenEightAcceptedAncestorPorts
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenZeroInletAncestry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedBCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenSecondAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedCCompatibility
open Direct196Nongrowth.TwoEntryTenEightSevenOuterAncestor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenSharedOuterCompatibility
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryChronology
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenEntryPrecursor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterEntryExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterCarryZero
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExceptionalEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourFarEight
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenZeroEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorThree
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorClusterCoverage
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourteenPriorEight
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightBand
open Direct196Nongrowth.TwoEntryTenOneVariableTransport
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTransport
open Direct196Nongrowth.TwoEntryEarlierQOneFlatTransport
open Direct196Nongrowth.TwoEntryDirectFlatHighNineU11EarlierQOne
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneFlat
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneSharedCuts
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroEta
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroBits
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneResidual
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTightCut
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneZeroLambda
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneRhoOne
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneDeltaOne
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneEarlierMiddle
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneEarlierBand
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTauTenExclusion

open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTauZero

open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOneTauZeroQOne

open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenPriorEightOnePhysicalMiddle

open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExceptionalTwelvePredecessor

private def Cell (x y l h lo bi : Nat) : Prop :=
  x ≤ 18 ∧ l ≤ 1 ∧ h ≤ 1 ∧ lo ≤ 1 ∧ bi ≤ 1 ∧
  lo = (x + l) / 10 ∧ h = (x + bi) / 10 ∧
  y + 10 * (lo + h) = 2 * x + l + bi

private theorem actual_ng_cell (L : Nat) (a : Nat → Nat) (i : Nat)
    (ha : Admissible L a) (hc : carry a L = 0) (hi : i < L) :
    Cell (a i) (nextColumns a L i) (carry a i) (carry a (L - i))
      (carry a (i + 1)) (carry a (L - (i + 1))) := by
  have cb := carry_bounded a L ha.2.2.1
  have tr := folded_carry_transition a L i hi ha.2.2.2.1
  have eq := next_column_no_overflow a L i hi ha.2.2.2.1 hc
  have index : L - 1 - i = L - (i + 1) := by omega
  rw [index] at tr eq
  exact ⟨ha.2.2.1 i hi, cb i (by omega), cb (L - i) (by omega),
    cb (i + 1) (by omega), cb (L - (i + 1)) (by omega), tr.1, tr.2, eq⟩

private def GCell (x previous y l outer lo b bi : Nat) : Prop :=
  x ≤ 18 ∧ l ≤ 1 ∧ outer ≤ 1 ∧ lo ≤ 1 ∧ b ≤ 1 ∧ bi ≤ 1 ∧
  lo = (x + l) / 10 ∧ b = (x + bi) / 10 ∧
  y + 10 * (lo + outer) = x + previous + l + b

private theorem actual_growing_eq (L : Nat) (a : Nat → Nat) (i : Nat)
    (ha : Admissible L a) (hc : carry a L = 1)
    (hi0 : 0 < i) (hi : i < L) :
    nextColumns a L i +
      10 * (carry a (i + 1) + carry a (L - (i - 1))) =
    a i + a (i - 1) + carry a i + carry a (L - i) := by
  have eq := next_column_overflow_interior a L i hi0 hi ha.2.2.2.1 hc
  have index : L - i + 1 = L - (i - 1) := by omega
  rw [index] at eq
  exact eq

private theorem actual_growing_cell
    (L : Nat) (a : Nat → Nat) (i : Nat)
    (ha : Admissible L a) (endA : carry a L = 1)
    (positive : 0 < i) (room : i < L) :
    GCell (a i) (a (i - 1)) (nextColumns a L i)
      (carry a i) (carry a (L - (i - 1))) (carry a (i + 1))
      (carry a (L - i)) (carry a (L - (i + 1))) := by
  have cb := carry_bounded a L ha.2.2.1
  have tr := folded_carry_transition a L i room ha.2.2.2.1
  have index : L - 1 - i = L - (i + 1) := by omega
  rw [index] at tr
  exact ⟨ha.2.2.1 i room, cb i (by omega),
    cb (L - (i - 1)) (by omega), cb (i + 1) (by omega),
    cb (L - i) (by omega), cb (L - (i + 1)) (by omega),
    tr.1, tr.2, actual_growing_eq L a i ha endA positive room⟩

def EighteenExceptionalTwelveRFourAt
    (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) (i s j : Nat) : Prop :=
  EighteenExceptionalTwelvePredecessorAt L W P J a r u v q h p g b c e f i s j ∧
  (q (s - 8) = 1 → a (s - 9) = 12 →
    17 ≤ s ∧
    r (s - 11) = 4 ∧
    carry r (W - (s - 11)) = 0 ∧
    a (s - 12) = 0 ∧
    carry a (s - 11) = 0 ∧
    carry a (L - (s - 12)) = 0 ∧
    b (s - 12) = 0 ∧
    c (s - 12) = 10 ∧
    e (s - 12) = 4 ∧
    f (s - 13) = 14 ∧
    carry b (s - 12) = 0 ∧
    carry b (L - (s - 12)) = 0 ∧
    carry c (s - 12) = 0 ∧
    carry c (L - (s - 12)) = 1 ∧
    carry e (s - 12) = 1 ∧
    carry e (L - (s - 12)) = 0 ∧
    carry f (J - (s - 13)) = 1 ∧
    carry f (s - 13) ≤ 1 ∧
    r (s - 12) ≤ 2 ∧
    u (s - 12) ≤ 4 ∧
    v (s - 12) ≤ 9 ∧
    carry r (W - (s - 12)) = 0 ∧
    carry u (W - (s - 12)) = 0 ∧
    u (s - 12) = 2 * r (s - 12) + carry r (s - 12) ∧
    v (s - 12) = 2 * u (s - 12) + carry u (s - 12) ∧
    TrueUVAt W u v q (s - 12))

theorem actual_exceptional_twelve_r_four
    (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) (i s j : Nat)
    (old : EighteenExceptionalTwelvePredecessorAt L W P J a r u v q h p g b c e f i s j) :
    EighteenExceptionalTwelveRFourAt L W P J a r u v q h p g b c e f i s j := by
  have saved := old
  rcases old with ⟨middle, predecessorSupply⟩
  rcases middle with ⟨parent, physicalSupply⟩
  rcases parent with ⟨zeroData, profileSupply⟩
  rcases zeroData with ⟨tauData, tauZero⟩
  rcases tauData with ⟨bandData, _tenTauZero, _tauOneQOneFromParent⟩
  rcases bandData with ⟨middleData, originalBefore, previousBand, _currentBand,
    _cells, _notOne, oneCore, currentModes⟩
  rcases middleData with ⟨deltaData, nextFlat, _middle, _sameReturn,
    hNextIn, hNextInner, pNextIn, pNextInner,
    qValues, qLowAtNext, qBackAtCurrent, earlierOne, earlierTen⟩
  rcases deltaData with ⟨rhoData,
    thirteen,
    deltaOne,
    fEarlierNine,
    fEarlierLowZero,
    fEarlierBackOne,
    fOldestFourteen,
    fOldestLowZero,
    fOldestBackOne,
    eOldestFour,
    eOldestLowOne,
    eOldestBackZero,
    cOldestNine,
    cOldestLowOne,
    cOldestBackOne,
    bOldestZero,
    bOldestBackZero,
    tauBound,
    aOldestValue,
    aOldestBackZero,
    rPreviousValue,
    rPreviousLowZero,
    rPreviousBackOne,
    uPreviousValue,
    uPreviousLowOne,
    uPreviousBackZero,
    vPreviousValue,
    vPreviousLow,
    vPreviousBackZero,
    qPreviousValue,
    qPreviousLow,
    qPreviousBack⟩
  rcases rhoData with ⟨zeroLambda, rhoOne⟩
  rcases zeroLambda with ⟨tightData, lambdaZero, betaOne⟩
  have residual := tightData.1
  rcases residual with
    ⟨zeroBits, twelve,
      _bDeepValue, _bDeepLow, _bDeepBack,
      _cDeepValue, _cDeepLow, _cDeepBack,
      _eDeepValue, _eDeepLow, _eDeepBack,
      lambdaBound, betaBound, rhoBound, _lambdaBeta, betaRho,
      aPreviousValue, aPreviousBack, aPreviousLowZero,
      bPreviousValue, bPreviousLow, cPreviousValue, cPreviousLow,
      ePreviousValue, ePreviousLow, ePreviousBack, _ePreviousLower, _ePreviousUpper,
      _thetaBound, deltaBound, _fPreviousValue, _fPreviousBack,
      fOldestValue, fOldestBack⟩
  have eta := zeroBits.1
  have shared := eta.1
  have flat := shared.1
  have transported := flat.1
  have sameExit : j = s + 1 := transported.2.2.2.2.1
  have qTen : q (s - 6) = 10 := transported.2.1
  have hNine : h (s - 6) = 9 := transported.2.2.1
  have earlier := transported.1
  have outer := earlier.1
  have entry := outer.2.1
  rcases entry with
    ⟨precursor, _qFar, _rFar, _uFar, _vFar,
      _rFarLow, _rFarBack, _uFarLow, _uFarBack, _vFarLow, _vFarBack,
      _farFlat, _farUV, _farModes, deepModes⟩
  have deepCuts :
      carry r (s - 6) = 1 ∧ carry r (W - (s - 6)) = 1 ∧
      carry u (s - 6) = 0 ∧ carry u (W - (s - 6)) = 1 ∧
      carry v (s - 6) = 0 ∧ carry v (W - (s - 6)) = 0 ∧
      carry q (s - 5) = 1 ∧ carry q (W - (s - 6)) = 1 := by
    rcases deepModes with one | tenCase
    · rcases one with ⟨qOne, _rest⟩
      omega
    · rcases tenCase with
        ⟨_qTen, _rValue, _uValue, _vValue,
          rLow, rBack, uLow, uBack, vLow, vBack, qOut, qBack⟩
      exact ⟨rLow, rBack, uLow, uBack, vLow, vBack, qOut, qBack⟩
  rcases deepCuts with
    ⟨rDeepLow, rDeepBack, uDeepLow, uDeepBack,
      vDeepLow, vDeepBack, qDeepOut, qDeepBack⟩
  have system := precursor.1
  rcases system with
    ⟨_large, widths, ctx, aa, ar, au, av,
      endA, endR, endU, endV, mapA, mapR, mapU, mapV, _start⟩
  have savedCtx := ctx
  rcases ctx with ⟨widthP, aq, endQ, mapQ, hp⟩
  rcases hp with ⟨ah, ap, _ag, endH, endP, _endG, mapH, mapP, _guard⟩
  rcases outer with
    ⟨_prior, _entry, joint, incoming, roomJ, _fWindow,
      _bZero, _bLow, _bBack, _cZero, _cLow, _cBack, _eZero, _eLow, _eBack,
      _outerModes, _fEarlier, _fEarlierBack, _fPrevious, _fShared⟩
  have earlyB := joint.1.1.2.1
  have earlyC := joint.1.2.1
  rcases earlyB.2.2.1 with ⟨ab, endB, mapB, _bHead⟩
  rcases earlyC.2.2.1 with ⟨ac, endC, mapC, _cHead⟩
  rcases incoming with
    ⟨width, ae, endE, mapE, _e0, _e1, _e2, _e3,
      af, endF, mapF, _f0, _f1, _f2, fThree⟩
  have room : s + 1 < L := by omega
  have currentNext : s - 8 + 1 = s - 7 := by omega
  have currentPrevious : (s - 8) - 1 = s - 9 := by omega
  have precedingNext : s - 9 + 1 = s - 8 := by omega
  have precedingPrevious : (s - 9) - 1 = s - 10 := by omega
  have earlierNext : s - 10 + 1 = s - 9 := by omega
  have aRefCurrent : L - 1 - (s - 9) = L - (s - 8) := by omega
  have aRefPrevious : L - 1 - (s - 10) = L - (s - 9) := by omega
  have qRefCurrent : W - 1 - (s - 9) = W - (s - 8) := by omega
  have aNextLow : carry a (s - 7) = 0 :=
    aPreviousLowZero lambdaZero

  have olderPrevious : (s - 10) - 1 = s - 11 := by omega
  have oldestNext : s - 11 + 1 = s - 10 := by omega
  have aRefOlder : L - 1 - (s - 11) = L - (s - 10) := by omega
  have qRefPrevious : W - 1 - (s - 10) = W - (s - 9) := by omega

  have oldestPrevious : (s - 11) - 1 = s - 12 := by omega
  have lastNext : s - 12 + 1 = s - 11 := by omega
  have aRefOldest : L - 1 - (s - 12) = L - (s - 11) := by omega
  have fRefOldest : J - 1 - (s - 12) = J - (s - 11) := by omega
  have qRefOlder : W - 1 - (s - 11) = W - (s - 10) := by omega

  have deepPrevious : (s - 12) - 1 = s - 13 := by omega
  have deepNext : s - 13 + 1 = s - 12 := by omega
  have fRefDeep : J - 1 - (s - 13) = J - (s - 12) := by omega
  have aRefDeep : L - 1 - (s - 13) = L - (s - 12) := by omega
  refine ⟨saved, ?_⟩
  intro qOneHere aTwelveHere
  rcases predecessorSupply qOneHere aTwelveHere with
    ⟨sixteen, qTenAtZ, qSeventeenAtW, reversed, savedCellsZ,
      hZNine, pZNine, hZLowOne, hZBackZero, pZLowZero, pZBackOne,
      rZThirteen, uZSeven, vZFourteen, rZLowZero, rZBackOne,
      uZLowZero, uZBackZero, vZLowOne, vZBackOne,
      aWFour, bWTwo, cWZero, eWTen, fAtWZero, fVNine,
      aZLowZero, aWBackZero, bWLowZero, bWBackZero,
      cWLowOne, cWBackZero, eWLowZero, eWBackOne,
      fWInOne, fVInOne, fVRefZero,
      uWNine, vWEighteen, rWLowZero, uWLowZero, uWBackZero,
      vWLowZero, vWBackOne, trueUVW, remaining⟩

  have bcV := actual_ng_cell L b (s - 12) ab endB (by omega)
  rw [mapB (s - 12) (by omega), lastNext] at bcV
  have ccV := actual_ng_cell L c (s - 12) ac endC (by omega)
  rw [mapC (s - 12) (by omega), lastNext] at ccV
  have ecV := actual_ng_cell L e (s - 12) ae endE (by omega)
  rw [mapE (s - 12) (by omega), lastNext] at ecV
  rcases bcV with
    ⟨bVCap, bVLowBound, bVBackBound, bVOutBound, bVInnerBound,
      bVLowQuotient, bVBackQuotient, bVEquation⟩
  rcases ccV with
    ⟨cVCap, cVLowBound, cVBackBound, cVOutBound, cVInnerBound,
      cVLowQuotient, cVBackQuotient, cVEquation⟩
  rcases ecV with
    ⟨eVCap, eVLowBound, eVBackBound, eVOutBound, eVInnerBound,
      eVLowQuotient, eVBackQuotient, eVEquation⟩
  have fcV := actual_growing_cell J f (s - 12) af endF (by omega) (by omega)
  rw [mapF (s - 12) (by omega), lastNext, deepPrevious] at fcV
  rcases fcV with
    ⟨fVCap, fVLowBound, fTBackBound, fVOutBound, fVBackBound,
      fVInnerBound, fVLowQuotient, fVBackQuotient, fVEquation⟩
  have fTTransition := folded_carry_transition f J (s - 13)
    (by omega) af.2.2.2.1
  rw [deepNext, fRefDeep] at fTTransition
  have fTCap := af.2.2.1 (s - 13) (by omega)
  have fTLowBound := carry_bounded f J af.2.2.1 (s - 13) (by omega)
  have eVUpper : e (s - 12) ≤ 9 := by
    rcases fTTransition with ⟨fTLowQuotient, fTBackQuotient⟩
    omega
  have aVValues :
      a (s - 12) = 0 ∨ a (s - 12) = 5 ∨ a (s - 12) = 14 := by omega
  have outerModes :
      (a (s - 12) = 0 ∧ b (s - 12) = 0 ∧
        c (s - 12) = 10 ∧ e (s - 12) = 4 ∧ f (s - 13) = 14 ∧
        carry b (s - 12) = 0 ∧ carry b (L - (s - 12)) = 0 ∧
        carry c (s - 12) = 0 ∧ carry c (L - (s - 12)) = 1 ∧
        carry e (s - 12) = 1 ∧ carry e (L - (s - 12)) = 0 ∧
        carry f (J - (s - 13)) = 1) ∨
      (a (s - 12) = 5 ∧ b (s - 12) = 2 ∧
        c (s - 12) = 11 ∧ e (s - 12) = 5 ∧ f (s - 13) = 15 ∧
        carry b (s - 12) = 1 ∧ carry b (L - (s - 12)) = 0 ∧
        carry c (s - 12) = 0 ∧ carry c (L - (s - 12)) = 1 ∧
        carry e (s - 12) = 0 ∧ carry e (L - (s - 12)) = 0 ∧
        carry f (J - (s - 13)) = 1) ∨
      (a (s - 12) = 14 ∧ b (s - 12) = 7 ∧
        c (s - 12) = 13 ∧ e (s - 12) = 6 ∧ f (s - 13) = 16 ∧
        carry b (s - 12) = 0 ∧ carry b (L - (s - 12)) = 0 ∧
        carry c (s - 12) = 1 ∧ carry c (L - (s - 12)) = 1 ∧
        carry e (s - 12) = 0 ∧ carry e (L - (s - 12)) = 0 ∧
        carry f (J - (s - 13)) = 1) := by
    rcases fTTransition with ⟨fTLowQuotient, fTBackQuotient⟩
    omega

  have rcV := actual_ng_cell W r (s - 12) ar endR (by omega)
  rw [mapR (s - 12) (by omega), lastNext] at rcV
  have ucV := actual_ng_cell W u (s - 12) au endU (by omega)
  rw [mapU (s - 12) (by omega), lastNext] at ucV
  have vcV := actual_ng_cell W v (s - 12) av endV (by omega)
  rw [mapV (s - 12) (by omega), lastNext] at vcV
  rcases rcV with
    ⟨rVCap, rVLowBound, rVBackBound, rVOutBound, rVInnerBound,
      rVLowQuotient, rVBackQuotient, rVEquation⟩
  rcases ucV with
    ⟨uVCap, uVLowBound, uVBackBound, uVOutBound, uVInnerBound,
      uVLowQuotient, uVBackQuotient, uVEquation⟩
  rcases vcV with
    ⟨vVCap, vVLowBound, vVBackBound, vVOutBound, vVInnerBound,
      vVLowQuotient, vVBackQuotient, vVEquation⟩
  have uVSmall : u (s - 12) ≤ 4 := by omega
  have vVSmall : v (s - 12) ≤ 9 := by omega

  have acV := actual_growing_cell L a (s - 12) aa endA (by omega) (by omega)
  rw [mapA (s - 12) (by omega), lastNext, deepPrevious] at acV
  rcases acV with
    ⟨aVCap, aVLowBound, aTBackBound, aVOutBound, aVBackBound,
      aVInnerBound, aVLowQuotient, aVBackQuotient, aVEquation⟩
  have aTTransition := folded_carry_transition a L (s - 13)
    (by omega) aa.2.2.2.1
  rw [deepNext, aRefDeep] at aTTransition
  have aTCap := aa.2.2.1 (s - 13) (by omega)
  have aTLowBound := carry_bounded a L aa.2.2.1 (s - 13) (by omega)
  have rWFour : r (s - 11) = 4 := by
    rcases remaining with four | nine
    · exact four.1
    · rcases nine with ⟨rWNine, rWBackOne, aAlternatives⟩
      have rVUpperOne : r (s - 12) ≤ 1 := by omega
      rcases aAlternatives with five | fourteen
      · rcases five with ⟨aVFive, aWLowZero, aVBackZero⟩
        have rVLowerFive : 5 ≤ r (s - 12) := by
          rcases aTTransition with ⟨aTLowQuotient, aTBackQuotient⟩
          omega
        omega
      · rcases fourteen with ⟨aVFourteen, aWLowOne, aVBackOne⟩
        have rVLowerFour : 4 ≤ r (s - 12) := by
          rcases aTTransition with ⟨aTLowQuotient, aTBackQuotient⟩
          omega
        omega
  have selectedA :
      carry r (W - (s - 11)) = 0 ∧ a (s - 12) = 0 ∧
      carry a (s - 11) = 0 ∧ carry a (L - (s - 12)) = 0 := by omega
  rcases selectedA with ⟨rWBackZero, aVZero, aWLowZero, aVBackZero⟩
  have selectedOuter :
      b (s - 12) = 0 ∧ c (s - 12) = 10 ∧ e (s - 12) = 4 ∧
      f (s - 13) = 14 ∧
      carry b (s - 12) = 0 ∧ carry b (L - (s - 12)) = 0 ∧
      carry c (s - 12) = 0 ∧ carry c (L - (s - 12)) = 1 ∧
      carry e (s - 12) = 1 ∧ carry e (L - (s - 12)) = 0 ∧
      carry f (J - (s - 13)) = 1 := by omega
  rcases selectedOuter with
    ⟨bVZero, cVTen, eVFour, fTFourteen,
      bVLowZero, bVBackZero, cVLowZero, cVBackOne,
      eVLowOne, eVBackZero, fTBackOne⟩
  have seventeen : 17 ≤ s := by
    by_cases boundary : s = 16
    · have atThree : s - 13 = 3 := by omega
      rw [atThree, fThree] at fTFourteen
      omega
    · omega
  have rVSmall : r (s - 12) ≤ 2 := by omega
  have finalCuts :
      carry r (W - (s - 12)) = 0 ∧ carry u (W - (s - 12)) = 0 ∧
      u (s - 12) = 2 * r (s - 12) + carry r (s - 12) ∧
      v (s - 12) = 2 * u (s - 12) + carry u (s - 12) := by omega
  rcases finalCuts with ⟨rVBackZero, uVBackZero, uVExact, vVExact⟩
  have trueUVV := true_uv_at W u v q (s - 12)
    au av endU endV mapU mapV (by omega)
  exact ⟨seventeen, rWFour, rWBackZero, aVZero, aWLowZero, aVBackZero,
    bVZero, cVTen, eVFour, fTFourteen,
    bVLowZero, bVBackZero, cVLowZero, cVBackOne, eVLowOne, eVBackZero,
    fTBackOne, fTLowBound, rVSmall, uVSmall, vVSmall,
    rVBackZero, uVBackZero, uVExact, vVExact, trueUVV⟩


def SeventeenHighEighteenExceptionalTwelveRFourData
    (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) : Prop :=
  ∀ k, 6 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    ∀ i, HighDirectFlatExitData W P q h p g u v i (3 + k) →
      HighDirectFlatExitData W P q h p g u v i (3 + k) ∧
      (∀ count, 0 < count → i + 2 * count ≤ 3 + k →
        HighDirectFlatWalk W P q h p g u v i (3 + k) count →
        q (i + 2 * count) = 18 →
        3 + k = i + 2 * count + 1 ∧
        HighEighteenSharedOuterAt L W P J a r u v q h p g b c e f
          (i + 2 * count) ∧
        (q (i + 2 * count + 1) = 9 →
          carry u (i + 2 * count + 1) = 0 →
          carry v (i + 2 * count + 1) = 1 →
          v (i + 2 * count + 1) = 14 →
          carry r (i + 2 * count + 1) = 1 →
          count = 1 ∧
          HighEighteenEntryPrecursorAt L W P a r u v q h p g
            (i + 2 * count) ∧
          (carry b (i + 2 * count) = 1 →
            carry a (i + 2 * count + 1) = 1 →
            carry b (i + 2 * count + 1) = 1 →
            carry a (i + 2 * count + 2) = 0 →
            carry c (i + 2 * count - 1) = 0 →
            (EighteenOuterFourteenPriorClusterAt L W P a r u v q h p g b e
              i (i + 2 * count) (3 + k) ∧
              (q (i + 2 * count - 5) = 8 →
                (EighteenPriorEightEarlierAt L W P J a r u v q h p g b c e f
                  i (i + 2 * count) (3 + k) ∧
                (q (i + 2 * count - 6) = 10 →
                  h (i + 2 * count - 6) = 9 →
                  EighteenExceptionalTwelveRFourAt L W P J a r u v q h p g b c e f
                    i (i + 2 * count) (3 + k))))))))

theorem seventeen_high_eighteen_exceptional_twelve_r_four
(L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    ((((((((((((((((((((((((((((((((((((((((((((((EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
      (q 6 = 8 → SeventeenEightExitData W P u v q h p g)) ∧
    (q 6 = 17 → a 6 = 6 →
      SeventeenSixExitData L W P J a r u v q h p g b c e f)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenLongData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenSixPhaseData W P q h p g u v)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenReversedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 →
      SeventeenFifteenDeparturePhaseData W P q h p g u v ∧
      SeventeenFifteenReversedHPhaseData W P q h p g u v)) ∧
      (q 6 = 17 → a 6 = 15 → SeventeenResolvedHData L W P a r u v q h p g)) ∧
    (q 6 = 17 → a 6 = 15 → SeventeenClusterAttachmentData L W P a r u v q h p g)) ∧
    SeventeenHighEighteenAncestryData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroInletData L W P a r u v q h p g) ∧
    SeventeenHighEighteenZeroIncomingData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedBData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenSharedCData L W P a r u v q h p g b c) ∧
    SeventeenHighEighteenSharedOuterData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenFirstCountData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenEntryPrecursorData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterEntryExclusionData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterCarryZeroData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourEntryData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourNormalData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourFarEightData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenZeroEntryData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorThreeData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorTransportData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorClusterData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenOuterFourteenPriorEightData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightBandData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneFlatData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneSharedCutsData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneZeroEtaData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneZeroBitsData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneResidualData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneTightCutData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneZeroLambdaData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneRhoOneData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneDeltaOneData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneEarlierMiddleData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneEarlierBandData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneTauTenData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneTauZeroData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOneTauZeroQOneData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenPriorEightOnePhysicalMiddleData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenExceptionalTwelvePredecessorData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenExceptionalTwelveRFourData L W P J a r u v q h p g b c e f := by
  have retained := seventeen_high_eighteen_exceptional_twelve_predecessor
    L W P J a r u v q h p g b c e f old
  refine ⟨retained, ?_⟩
  intro k hk exited before i data
  have supplied := retained.2 k hk exited before i data
  refine ⟨supplied.1, ?_⟩
  intro count positive bounded walk eighteen
  obtain ⟨sameExit, incoming, precursorSupply⟩ :=
    supplied.2 count positive bounded walk eighteen
  refine ⟨sameExit, incoming, ?_⟩
  intro regularNine uOutZero vOutOne nextVFourteen kappa
  obtain ⟨one, sameEntry, priorSupply⟩ :=
    precursorSupply regularNine uOutZero vOutOne nextVFourteen kappa
  refine ⟨one, sameEntry, ?_⟩
  intro bHigh aFirst bFirst aLast cLow
  have prior := priorSupply bHigh aFirst bFirst aLast cLow
  refine ⟨prior.1, ?_⟩
  intro eightValue
  have earlier := prior.2 eightValue
  refine ⟨earlier.1, ?_⟩
  intro qTen hNine
  have sameCuts := earlier.2 qTen hNine
  exact actual_exceptional_twelve_r_four
    L W P J a r u v q h p g b c e f i (i + 2 * count) (3 + k) sameCuts

end Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExceptionalTwelveRFour
