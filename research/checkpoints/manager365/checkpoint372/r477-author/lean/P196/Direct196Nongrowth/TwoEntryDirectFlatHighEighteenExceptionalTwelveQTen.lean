import P196.Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExceptionalTwelveROne

/-!
SOURCE_ONLY_UNCOMPILED.
Retain the entire R476/original17 history and its actual Q10/Q15 physical modes.
The same A10 growing cell bounds the earlier R coefficient by10. In the Q15
branch the genuine preceding R/U/V cells force Q18, so the actual Q growing
cell requires H15 against the retained H11/H14 alternatives. Only Q10 remains,
with its complete existing RH state. Both F predecessor modes remain; no
transport, phase substitution, occurrence premise or global exclusion is added.
-/
set_option autoImplicit false
set_option Elab.async false
namespace Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExceptionalTwelveQTen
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

open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExceptionalTwelveRFour

open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExceptionalTwelveROne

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

def EighteenExceptionalTwelveQTenAt
    (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) (i s j : Nat) : Prop :=
  EighteenExceptionalTwelveROneAt L W P J a r u v q h p g b c e f i s j ∧
  (q (s - 8) = 1 → a (s - 9) = 12 →
    r (s - 13) ≤ 10 ∧
    q (s - 12) = 10 ∧
    u (s - 12) = 2 ∧
    v (s - 12) = 4 ∧
    carry r (s - 12) = 0 ∧
    carry u (s - 12) = 0 ∧
    carry v (s - 12) = 1 ∧
    h (s - 12) = 9 ∧
    p (s - 12) = 9 ∧
    carry h (s - 12) = 1 ∧
    carry h (P - (s - 12)) = 0 ∧
    carry p (s - 12) = 0 ∧
    carry p (P - (s - 12)) = 1 ∧
    ReversedHNineAt W P q h p g u v (s - 12) ∧
    H4NineAt W P q h p g u v (s - 11) 8 9 9 1 0 0 1)

theorem actual_exceptional_twelve_q_ten
    (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat) (i s j : Nat)
    (old : EighteenExceptionalTwelveROneAt L W P J a r u v q h p g b c e f i s j) :
    EighteenExceptionalTwelveQTenAt L W P J a r u v q h p g b c e f i s j := by
  have saved := old
  rcases old with ⟨prior, rOneSupply⟩
  rcases prior with ⟨previous, rFourSupply⟩
  rcases previous with ⟨middle, predecessorSupply⟩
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
  rcases rOneSupply qOneHere aTwelveHere with
    ⟨eighteen, rVOne, aTTen, _bTFive, _cTTwo, _eTEleven,
      aVLowOne, aTBackOne, _bTLowZero, _bTBackZero,
      _cTLowZero, _cTBackZero, _eTLowZero, _eTBackOne,
      _fModes, vVBackZero, qVOutOne, qVBackOne,
      _cellsV, _cellsW, profiles⟩
  rcases rFourSupply qOneHere aTwelveHere with
    ⟨_seventeen, _rWFour, _rWBackZero, _aVZero, _aWLowZero, _aVBackZero,
      _bVZero, _cVTen, _eVFour, _fTFourteen,
      _bVLowZero, _bVBackZero, _cVLowZero, _cVBackOne,
      _eVLowOne, _eVBackZero, _fTBackOne, _fTLowBound,
      _rVSmall, _uVSmall, _vVSmall, rVBackZero, uVBackZero,
      _uVExact, _vVExact, _trueUVV⟩
  have fartherPrevious : (s - 13) - 1 = s - 14 := by omega
  have fartherNext : s - 14 + 1 = s - 13 := by omega
  have aRefFarther : L - 1 - (s - 14) = L - (s - 13) := by omega
  have qRefDeep : W - 1 - (s - 13) = W - (s - 12) := by omega
  have aTEquation := actual_growing_eq L a (s - 13) aa endA (by omega) (by omega)
  rw [mapA (s - 13) (by omega), deepNext, fartherPrevious] at aTEquation
  have aFarTransition := folded_carry_transition a L (s - 14)
    (by omega) aa.2.2.2.1
  rw [fartherNext, aRefFarther] at aFarTransition
  have aFarCap := aa.2.2.1 (s - 14) (by omega)
  have aTLowBound := carry_bounded a L aa.2.2.1 (s - 13) (by omega)
  have rTUpper : r (s - 13) ≤ 10 := by
    rcases aFarTransition with ⟨_aFarOrdinary, aFarReflected⟩
    omega

  have rcT := actual_ng_cell W r (s - 13) ar endR (by omega)
  rw [mapR (s - 13) (by omega), deepNext] at rcT
  have ucT := actual_ng_cell W u (s - 13) au endU (by omega)
  rw [mapU (s - 13) (by omega), deepNext] at ucT
  have vcT := actual_ng_cell W v (s - 13) av endV (by omega)
  rw [mapV (s - 13) (by omega), deepNext] at vcT
  rcases rcT with
    ⟨rTCap, rTLowBound, rTBackBound, rTOutBound, rTInnerBound,
      rTLowQuotient, rTBackQuotient, rTEquation⟩
  rcases ucT with
    ⟨uTCap, uTLowBound, uTBackBound, uTOutBound, uTInnerBound,
      uTLowQuotient, uTBackQuotient, uTEquation⟩
  rcases vcT with
    ⟨vTCap, vTLowBound, vTBackBound, vTOutBound, vTInnerBound,
      vTLowQuotient, vTBackQuotient, vTEquation⟩
  rcases profiles with ten | fifteen
  · rcases ten with
      ⟨qVTen, uVTwo, vVFour, rVLowZero, uVLowZero, vVLowOne,
        fullW, hVNine, pVNine, hVLowOne, hVBackZero,
        pVLowZero, pVBackOne, reversedV⟩
    exact ⟨rTUpper, qVTen, uVTwo, vVFour, rVLowZero, uVLowZero, vVLowOne,
      hVNine, pVNine, hVLowOne, hVBackZero, pVLowZero, pVBackOne,
      reversedV, fullW⟩
  · rcases fifteen with
      ⟨qVFifteen, _uVThree, _vVSeven, rVLowOne, uVLowOne, vVLowZero,
        _fullW, hpModes⟩
    have actualPredecessor :
        r (s - 13) = 9 ∧ u (s - 13) = 9 ∧ v (s - 13) = 9 ∧
        q (s - 13) = 18 ∧
        carry r (s - 13) = 1 ∧ carry u (s - 13) = 1 ∧
        carry v (s - 13) = 0 ∧
        carry r (W - (s - 13)) = 0 ∧
        carry u (W - (s - 13)) = 0 ∧
        carry v (W - (s - 13)) = 0 := by omega
    rcases actualPredecessor with
      ⟨_rTNine, _uTNine, _vTNine, qTEighteen,
        _rTLowOne, _uTLowOne, _vTLowZero,
        _rTBackZero, _uTBackZero, _vTBackZero⟩
    have qTTransition := folded_carry_transition q W (s - 13)
      (by omega) aq.2.2.2.1
    rw [deepNext, qRefDeep] at qTTransition
    have qTLowBound := carry_bounded q W aq.2.2.1 (s - 13) (by omega)
    have qVEquation := actual_growing_eq W q (s - 12) aq endQ (by omega) (by omega)
    rw [mapQ (s - 12) (by omega), lastNext, deepPrevious] at qVEquation
    have hVFifteen : h (s - 12) = 15 := by
      rcases qTTransition with ⟨qTOrdinary, qTReflected⟩
      omega
    rcases hpModes with eleven | fourteen
    · rcases eleven with ⟨fullV, _hl, _hb, _pl, _pb⟩
      have hVEleven : h (s - 12) = 11 := fullV.2.2.1
      omega
    · rcases fourteen with ⟨fullV, _hl, _hb, _pl, _pb⟩
      have hVFourteen : h (s - 12) = 14 := fullV.2.2.1
      omega

def SeventeenHighEighteenExceptionalTwelveQTenData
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
                  EighteenExceptionalTwelveQTenAt L W P J a r u v q h p g b c e f
                    i (i + 2 * count) (3 + k))))))))

theorem seventeen_high_eighteen_exceptional_twelve_q_ten
(L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    ((((((((((((((((((((((((((((((((((((((((((((((((EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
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
    SeventeenHighEighteenExceptionalTwelveRFourData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenExceptionalTwelveROneData L W P J a r u v q h p g b c e f) ∧
    SeventeenHighEighteenExceptionalTwelveQTenData L W P J a r u v q h p g b c e f := by
  have retained := seventeen_high_eighteen_exceptional_twelve_r_one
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
  exact actual_exceptional_twelve_q_ten
    L W P J a r u v q h p g b c e f i (i + 2 * count) (3 + k) sameCuts

end Direct196Nongrowth.TwoEntryDirectFlatHighEighteenExceptionalTwelveQTen
