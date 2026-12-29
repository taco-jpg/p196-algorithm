import P196.Direct196Nongrowth.KFourUnitFourDepartureCoverageActual

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourGenuinePrefixCore
open Direct196Nongrowth.KFourUnitFourOddDepartureCoverageCore

set_option autoImplicit false
set_option Elab.async false

example (s t : PrefixCut) (p q z y a : Nat) : Prop :=
  DepartureEdge s t p q z y a

example (s : PrefixCut) (c : PrefixCandidate) : Nat := candidateA s c

example (s : PrefixCut) : Prop := SelectedOddCut s

example
    (s t : PrefixCut) (p q z y a : Nat)
    (hI : PrefixInvariant s) (hEdge : DepartureEdge s t p q z y a)
    (hOdd : s.previousQ % 2 = 1) (hQ : q = 9) :
    SelectedOddCut s := by
  exact odd_departure_profiles s t p q z y a hI hEdge hOdd hQ

example
    (P Q Z Y A : Nat → Nat) (K m j : Nat)
    (hR : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hInvariant : PrefixInvariant (samePrefixCut P Q Z Y K j))
    (hj : 3 ≤ j) (hBad : j < m)
    (hLower : 4 ≤ A j) (hUpper : A j ≤ 8)
    (hOdd : Q (j - 1) % 2 = 1) :
    SelectedOddCut (samePrefixCut P Q Z Y K j) := by
  exact bad_order_odd_departure_profiles P Q Z Y A K m j hR hFirst hInvariant hj hBad hLower hUpper hOdd

#check @DepartureEdge
#print axioms DepartureEdge
#check @candidateA
#print axioms candidateA
#check @SelectedOddCut
#print axioms SelectedOddCut
#check @odd_departure_profiles
#print axioms odd_departure_profiles
#check @bad_order_odd_departure_profiles
#print axioms bad_order_odd_departure_profiles


example
    (s t : PrefixCut) (p q z y a : Nat)
    (h : DepartureEdge s t p q z y a) :
    (prefixCandidate s p t.pBack t.qBack t.zBack t.yBack).target = t ∧
    (prefixCandidate s p t.pBack t.qBack t.zBack t.yBack).q = q ∧
    (prefixCandidate s p t.pBack t.qBack t.zBack t.yBack).z = z ∧
    (prefixCandidate s p t.pBack t.qBack t.zBack t.yBack).y = y := by
  exact departure_candidate_equations s t p q z y a h

example
    (P Q Z Y A : Nat → Nat) (K i : Nat)
    (hR : FourStepRows P Q Z Y A K) (hi0 : 0 < i) (hi : i < K)
    (hPL : carry P i = 0) (hPLNext : carry P (i + 1) = 0)
    (hSmall : P i ≤ 9) (hLower : 4 ≤ A i) (hUpper : A i ≤ 8) :
    DepartureEdge (samePrefixCut P Q Z Y K i)
      (samePrefixCut P Q Z Y K (i + 1)) (P i) (Q i) (Z i) (Y i) (A i) := by
  exact same_departure_edge P Q Z Y A K i hR hi0 hi hPL hPLNext hSmall hLower hUpper

#check @departure_candidate_equations
#print axioms departure_candidate_equations
#check @same_departure_edge
#print axioms same_departure_edge


open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourGenuinePrefixCore
open Direct196Nongrowth.KFourUnitFourOddDepartureCoverageCore
open Direct196Nongrowth.KFourUnitFourEvenDepartureCoverageCore

set_option autoImplicit false
set_option Elab.async false

example (s : PrefixCut) : Prop := SelectedEvenCut s

example
    (s t : PrefixCut) (p q z y a : Nat)
    (hI : PrefixInvariant s) (hEdge : DepartureEdge s t p q z y a)
    (hEven : s.previousQ % 2 = 0) :
    SelectedEvenCut s := by
  exact even_departure_profiles s t p q z y a hI hEdge hEven

example
    (P Q Z Y A : Nat → Nat) (K m j : Nat)
    (hR : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hInvariant : PrefixInvariant (samePrefixCut P Q Z Y K j))
    (hj : 3 ≤ j) (hBad : j < m)
    (hLower : 4 ≤ A j) (hUpper : A j ≤ 8)
    (hEven : Q (j - 1) % 2 = 0) :
    SelectedEvenCut (samePrefixCut P Q Z Y K j) := by
  exact bad_order_even_departure_profiles P Q Z Y A K m j hR hFirst hInvariant hj hBad hLower hUpper hEven

example
    (P Q Z Y A : Nat → Nat) (K m j : Nat)
    (hR : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hInvariant : PrefixInvariant (samePrefixCut P Q Z Y K j))
    (hj : 3 ≤ j) (hBad : j < m)
    (hLower : 4 ≤ A j) (hUpper : A j ≤ 8) :
    SelectedOddCut (samePrefixCut P Q Z Y K j) ∨
    SelectedEvenCut (samePrefixCut P Q Z Y K j) := by
  exact bad_order_departure_coverage P Q Z Y A K m j hR hFirst hInvariant hj hBad hLower hUpper

#check @SelectedEvenCut
#print axioms SelectedEvenCut
#check @even_departure_profiles
#print axioms even_departure_profiles
#check @bad_order_even_departure_profiles
#print axioms bad_order_even_departure_profiles
#check @bad_order_departure_coverage
#print axioms bad_order_departure_coverage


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

open Direct196Nongrowth.KFourUnitFourGenuinePrefixCore
open Direct196Nongrowth.KFourUnitFourZeroThirdFinalLow
open Direct196Nongrowth.KFourUnitFourZeroThirdOrderReductionCore

open Direct196Nongrowth.KFourUnitFourZeroThirdOrderReductionActual
open Direct196Nongrowth.KFourUnitFourFirstHighReflectionConstraintCore
open Direct196Nongrowth.KFourUnitFourZeroThirdElevenBoundaryCore

open Direct196Nongrowth.KFourUnitFourZeroThirdElevenBoundaryActual
open Direct196Nongrowth.KFourUnitFourZeroThirdBoundaryTerminalCore

open Direct196Nongrowth.KFourUnitFourZeroThirdQ01TerminalActual
open Direct196Nongrowth.KFourUnitFourZeroThirdQ01OrderCore

open Direct196Nongrowth.KFourUnitFourZeroThirdQ01OrderActual
open Direct196Nongrowth.KFourUnitFourOddDepartureCoverageCore

open Direct196Nongrowth.KFourUnitFourOddDepartureCoverageActual
open Direct196Nongrowth.KFourUnitFourEvenDepartureCoverageCore
open Direct196Nongrowth.KFourUnitFourDepartureCoverageActual

set_option autoImplicit false
set_option Elab.async false

example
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
  (((  (((((((columnSum e L 1 = 1 →
      ReverseContinuedIncomingInteriorRestriction (columnSum x V) (columnSum b U)
        (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U) ∧
    OriginalPreviousImage t R M z y) ∧
    OriginalEarlierImage t R z) ∧
    OriginalEarlierHigh t L W U V R M e g b x z y) ∧
    OriginalZeroThirdFinalLow t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdOrderReduction t L W U V R M e g b x z y) ∧
    SameRetainedElevenBoundary t L W U V R M e g b x z y) ∧
    SameRetainedQ01Terminal t L W U V R M e g b x z y) ∧
    SameRetainedQ01Order t L W U V R M e g b x z y) ∧
    SameRetainedOddDepartureCoverage t L W U V R M e g b x z y) ∧
    SameRetainedDepartureCoverage t L W U V R M e g b x z y := by
  exact same_supplied_zero_third_departure_coverage
    t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes
    hx hz hy hZY hYX hXB h0 h1 h2 hp

example (t L W U V R M : Nat) (e g b x z y : Nat → Nat) : Prop :=
  SameRetainedDepartureCoverage t L W U V R M e g b x z y

#check @same_supplied_zero_third_departure_coverage
#print axioms same_supplied_zero_third_departure_coverage
#check @SameRetainedDepartureCoverage
#print axioms SameRetainedDepartureCoverage
