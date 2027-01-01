import P196.Direct196Nongrowth.TwoEntryDirectFlatHighEighteenKappaZeroTwelveEightSixExclusion

set_option autoImplicit false
set_option Elab.async false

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
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenKappaZeroAProfile
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenKappaZeroCountBound
open Direct196Nongrowth.TwoEntryDirectFlatHighNineU11EarlierQOne
open Direct196Nongrowth.TwoEntryEarlierQOneTwelveConsumer
open Direct196Nongrowth.TwoEntryEarlierQOneActualFlat
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenKappaZeroCountTwoEntry
open Direct196Nongrowth.TwoEntryEarlierQOnePredecessor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenKappaZeroCountTwoPredecessor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenKappaZeroCountOneEntry
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenKappaZeroCountOneEightPriorTen
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenKappaZeroCountOneEightAThirteen
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenKappaZeroCountOneEightPreviousPorts
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenKappaZeroCountOneSeventeenPredecessor
open Direct196Nongrowth.TwoEntryEarlierQOneFlatTransport
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenKappaZeroCountOneSeventeenOnePhase
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenKappaZeroCountOneSeventeenHFourConsumer
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenKappaZeroCountOneSeventeenHFourShape
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenKappaZeroCountOneSeventeenReversedPredecessor
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenKappaZeroCountOneSeventeenReversedRRestriction
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenKappaZeroCountOneSeventeenTenRestriction
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenKappaZeroCountOneSeventeenTenSevenExclusion
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenKappaZeroCountOneSeventeenTenEightPhases
open Direct196Nongrowth.TwoEntryEarlierQOnePreviousHistory
open Direct196Nongrowth.TwoEntryEarlierQOneBackwardBoundary
open Direct196Nongrowth.TwoEntryEarlierQOneBackwardPhase
open Direct196Nongrowth.TwoEntryEarlierQOneBackwardEightOneExclusion
open Direct196Nongrowth.TwoEntryEarlierSeventeenOnePreviousPhysical
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenKappaZeroCountOneSeventeenTenTwoInterfaces
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenKappaZeroCountOneTwelveReversedReturn
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenKappaZeroTwelveBackwardPhase
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenKappaZeroTwelveSeventeenPriorOne
open Direct196Nongrowth.TwoEntryDirectFlatHighEighteenKappaZeroTwelveEightSixExclusion

example (L W P : Nat) (a r u v q h p g : Nat → Nat) (s : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenKappaZeroTwelveEightSixExclusion.KappaZeroTwelveEightSixExcludedAt L W P a r u v q h p g s ↔
    (KappaZeroTwelveSeventeenPriorOneAt L W P a r u v q h p g s ∧
  (q (s - 6) = 10 → q (s - 9) = 8 →
    (h (s - 9) = 9 ∧ (q (s - 10) = 1 ∨ q (s - 10) = 10)) ∨
    (h (s - 9) = 14 ∧ q (s - 10) = 15))) := by
  exact Iff.rfl

example
    (L W P : Nat) (a r u v q h p g : Nat → Nat) (s : Nat)
    (system : EightEntrySystem L W P a r u v q h p g)
    (room : s + 1 < L)
    (known : KappaZeroTwelveSeventeenPriorOneAt L W P a r u v q h p g s) :
    KappaZeroTwelveEightSixExcludedAt L W P a r u v q h p g s := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenKappaZeroTwelveEightSixExclusion.actual_count_one_twelve_eight_six_excluded L W P a r u v q h p g s system room known

example (L W P : Nat) (a r u v q h p g : Nat → Nat) (i s j : Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenKappaZeroTwelveEightSixExclusion.KappaZeroTwelveEightSixExcludedConsumerAt L W P a r u v q h p g i s j ↔
    (KappaZeroTwelveSeventeenPriorOneConsumerAt L W P a r u v q h p g i s j ∧
  (q (s - 4) = 10 → q (s - 5) = 12 →
    KappaZeroTwelveEightSixExcludedAt L W P a r u v q h p g s)) := by
  exact Iff.rfl

example (L W P : Nat) (a r u v q h p g b : Nat → Nat) :
    Direct196Nongrowth.TwoEntryDirectFlatHighEighteenKappaZeroTwelveEightSixExclusion.SeventeenHighEighteenKappaZeroTwelveEightSixExcludedData L W P a r u v q h p g b ↔
    (∀ k, 6 ≤ k →
    GrowingCoupledLowExit W P q h p g (3 + k) →
    (∀ n, n < k → GrowingCoupledNineAt W P q h p g (3 + n)) →
    ∀ i, HighDirectFlatExitData W P q h p g u v i (3 + k) →
      HighDirectFlatExitData W P q h p g u v i (3 + k) ∧
      (∀ count, 0 < count → i + 2 * count ≤ 3 + k →
        HighDirectFlatWalk W P q h p g u v i (3 + k) count →
        q (i + 2 * count) = 18 →
        3 + k = i + 2 * count + 1 ∧
        HighEighteenZeroIncomingAt L W P a r u v q h p g b (i + 2 * count) ∧
        (q (i + 2 * count + 1) = 9 →
          carry u (i + 2 * count + 1) = 0 →
          carry v (i + 2 * count + 1) = 1 →
          v (i + 2 * count + 1) = 14 →
          carry r (i + 2 * count + 1) = 0 →
          EighteenKappaZeroAProfileAt L a (i + 2 * count) ∧ count ≤ 2 ∧
          (count = 1 → 7 ≤ i ∧
            KappaZeroTwelveEightSixExcludedConsumerAt L W P a r u v q h p g i (i + 2 * count) (3 + k))))) := by
  exact Iff.rfl

example
    (L W P J : Nat) (a r u v q h p g b c e f : Nat → Nat)
    (old : EightSeventeenOlderData L W P J a r u v q h p g b c e f) :
    (((((((((((((((((((((((((((((((((((((((((((EightSeventeenOlderData L W P J a r u v q h p g b c e f ∧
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
    SeventeenHighEighteenKappaZeroAData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenKappaZeroCountData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenKappaZeroCountTwoData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenKappaZeroCountTwoPredecessorData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenKappaZeroCountOneData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenKappaZeroCountOneEightPriorTenData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenKappaZeroCountOneEightAThirteenData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenKappaZeroCountOneEightExcludedData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenKappaZeroCountOneSeventeenPredecessorData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenKappaZeroCountOneSeventeenOneData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenKappaZeroCountOneSeventeenHFourData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenKappaZeroCountOneSeventeenHFourShapeData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenKappaZeroCountOneSeventeenReversedPredecessorData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenKappaZeroCountOneSeventeenReversedNineData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenKappaZeroCountOneSeventeenReversedRData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenKappaZeroCountOneSeventeenReversedRExcludedData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenKappaZeroCountOneSeventeenTenData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenKappaZeroCountOneSeventeenTenSevenData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenKappaZeroCountOneSeventeenTenEightData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenKappaZeroCountOneSeventeenTenTwoInterfacesData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenKappaZeroCountOneTwelveReversedData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenKappaZeroTwelveBackwardData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenKappaZeroTwelveSeventeenPriorOneData L W P a r u v q h p g b) ∧
    SeventeenHighEighteenKappaZeroTwelveEightSixExcludedData L W P a r u v q h p g b := by
  exact Direct196Nongrowth.TwoEntryDirectFlatHighEighteenKappaZeroTwelveEightSixExclusion.seventeen_high_eighteen_kappa_zero_twelve_eight_six_excluded L W P J a r u v q h p g b c e f old

#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenKappaZeroTwelveEightSixExclusion.KappaZeroTwelveEightSixExcludedAt
#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenKappaZeroTwelveEightSixExclusion.actual_count_one_twelve_eight_six_excluded
#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenKappaZeroTwelveEightSixExclusion.KappaZeroTwelveEightSixExcludedConsumerAt
#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenKappaZeroTwelveEightSixExclusion.SeventeenHighEighteenKappaZeroTwelveEightSixExcludedData
#print axioms Direct196Nongrowth.TwoEntryDirectFlatHighEighteenKappaZeroTwelveEightSixExclusion.seventeen_high_eighteen_kappa_zero_twelve_eight_six_excluded
