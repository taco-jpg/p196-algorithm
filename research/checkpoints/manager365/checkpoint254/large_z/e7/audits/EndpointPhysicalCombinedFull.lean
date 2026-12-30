import P196.Direct196Nongrowth.KFourUnitFourZeroThirdEndpointPhysicalActual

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
set_option autoImplicit false
set_option Elab.async false
open Direct196Nongrowth.KFourUnitFourZeroThirdSelectorActual
open Direct196Nongrowth.KFourUnitFourZeroThirdAncestryCore
open Direct196Nongrowth.KFourUnitFourZeroThirdAncestryActual
open Direct196Nongrowth.KFourUnitFourZeroThirdFirstResetCore
open Direct196Nongrowth.KFourUnitFourZeroThirdFirstResetActual
open Direct196Nongrowth.KFourUnitFourZeroThirdOrderReductionCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceResidualCore
open Direct196Nongrowth.KFourUnitFourGenuinePrefixCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceResidualActual
open Direct196Nongrowth.KFourUnitFourZeroThirdBandExitCore
open Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore
open Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationActual
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionActual
open Direct196Nongrowth.KFourUnitFourZeroThirdSourcePulseCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourcePulseActual
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnActual
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceSpliceCore

open Direct196Nongrowth.KFourUnitFourZeroThirdSourceSpliceActual
open Direct196Nongrowth.KFourUnitFourZeroThirdLargeEndpointCore

open Direct196Nongrowth.KFourUnitFourZeroThirdLargeEndpointActual
open Direct196Nongrowth.KFourUnitFourZeroThirdEndpointPhysicalCore
open Direct196Nongrowth.KFourUnitFourZeroThirdFinalLow

open Direct196Nongrowth.KFourUnitFourZeroThirdEndpointPhysicalActual

-- Direct196Nongrowth.KFourUnitFourZeroThirdEndpointPhysicalCore.EightNinePhysicalRows; full explicit outer arguments: 7
example (A B G E : Nat → Nat) (V U i : Nat) :
    (Direct196Nongrowth.KFourUnitFourZeroThirdEndpointPhysicalCore.EightNinePhysicalRows A B G E V U i) ↔ (
A i = 8 ∧ A (i + 1) = 9 ∧ carry A (i + 1 + 1) = 0 ∧
  B (i + 1) = 17 + backCarry A V (i + 1) ∧
  backCarry B U (i + 1) = 1 ∧ E i = 8 ∧ G i = 17 ∧
  ((B (i + 1) = 17 ∧ backCarry A V (i + 1) = 0 ∧
      backCarry A V (i + 1 + 1) = 0) ∨
    (B (i + 1) = 18 ∧ backCarry A V (i + 1) = 1 ∧
      backCarry A V (i + 1 + 1) = 1))
) := Iff.rfl

-- Direct196Nongrowth.KFourUnitFourZeroThirdEndpointPhysicalCore.eight_nine_physical_rows; full explicit outer arguments: 12
example (A B G E : Nat → Nat) (V U i : Nat)
    (hC : CoupledRows A B G E V U)
    (hD : RetainedDeparture A B G E V U i)
    (hRoom : i + 1 < V) (hA8 : A i = 8) (hANine : A (i + 1) = 9) :
    EightNinePhysicalRows A B G E V U i := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdEndpointPhysicalCore.eight_nine_physical_rows A B G E V U i hC hD hRoom hA8 hANine

-- Direct196Nongrowth.KFourUnitFourZeroThirdEndpointPhysicalCore.large_endpoint_eight_physical; full explicit outer arguments: 23
example (S P Q Z Y A B G E : Nat → Nat) (K m V U j : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hC : CoupledRows A B G E V U) (hVK : V = K + 1)
    (hClass : ClassifiedExit S P Q Z Y A K m j j)
    (hRetained : EndpointRetainedNext A B G E V U j)
    (hLarge : 16 ≤ Z j) (hGap : j + 1 < m) (hA8 : A j = 8) :
    EightNinePhysicalRows A B G E V U j := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdEndpointPhysicalCore.large_endpoint_eight_physical S P Q Z Y A B G E K m V U j hRows hFirst hC hVK hClass hRetained hLarge hGap hA8

-- Direct196Nongrowth.KFourUnitFourZeroThirdEndpointPhysicalCore.large_endpoint_seven_is_first_high; full explicit outer arguments: 22
example (S P Q Z Y A B G E : Nat → Nat) (K m V U j : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hC : CoupledRows A B G E V U) (hVK : V = K + 1)
    (hClass : ClassifiedExit S P Q Z Y A K m j j)
    (hRetained : EndpointRetainedNext A B G E V U j)
    (hLarge : 16 ≤ Z j) (hSeven : E j = 7) :
    m = j + 1 := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdEndpointPhysicalCore.large_endpoint_seven_is_first_high S P Q Z Y A B G E K m V U j hRows hFirst hC hVK hClass hRetained hLarge hSeven

-- Direct196Nongrowth.KFourUnitFourZeroThirdEndpointPhysicalActual.SameRetainedEndpointPhysical; full explicit outer arguments: 13
example (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) :
    (Direct196Nongrowth.KFourUnitFourZeroThirdEndpointPhysicalActual.SameRetainedEndpointPhysical t L W U V R M e g b x z y) ↔ (
∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J m j k : Nat),
    EarlierRowsRetained t R z w K v J →
    FourStepRows (columnSum v J) (columnSum w K) (columnSum z R)
      (columnSum y M) (columnSum x V) K →
    FirstHighCut (columnSum v J) K 3 m →
    RetainedDepartureAt (columnSum x V) (columnSum b U)
      (columnSum g W) (columnSum e L) (columnSum y M) (columnSum z R) V U j k →
    columnSum w K 2 = 0 →
    m ≤ j ∨
      ∃ u : Nat → Nat,
        Canonical (orbit 196 (t - 11)) u J ∧
        SameIncomingDigits u v J J ∧ carry (columnSum u J) J = 0 ∧
        SixNineZeroPorts (columnSum u J) v J ∧
        ∃ r, ClassifiedExit (columnSum u J) (columnSum v J) (columnSum w K)
          (columnSum z R) (columnSum y M) (columnSum x V) K m j r ∧
          (16 ≤ columnSum z R r → r = j) ∧
          (16 ≤ columnSum z R r →
            CoupledRows (columnSum x V) (columnSum b U)
              (columnSum g W) (columnSum e L) V U ∧ V = K + 1 ∧
            (columnSum e L r = 7 → m = r + 1) ∧
            (r + 1 < m → columnSum x V r = 8 →
              EightNinePhysicalRows (columnSum x V) (columnSum b U)
                (columnSum g W) (columnSum e L) V U r)) ∧
          (16 ≤ columnSum z R r →
            EndpointFrame (columnSum u J) (columnSum v J) (columnSum w K)
              (columnSum z R) (columnSum y M) (columnSum x V)
              (columnSum b U) (columnSum g W) (columnSum e L) K V U r ∧
            (columnSum w K r % 2 = 1 →
              m = r + 1 ∨
                (columnSum v J r = 3 ∧ columnSum w K r = 7 ∧
                  columnSum z R r = 16 ∧ columnSum y M r = 13 ∧
                  columnSum x V r = 7 ∧ columnSum e L r = 5)) ∧
            (r + 1 < m →
              EndpointNextRows (columnSum v J) (columnSum w K)
                (columnSum z R) (columnSum y M) (columnSum x V)
                (columnSum b U) (columnSum g W) (columnSum e L) K V U r)) ∧
          (16 ≤ columnSum z R r →
            ∃ q, ReignitionRefinement (columnSum u J) (columnSum v J)
              (columnSum w K) (columnSum z R) (columnSum y M)
              (columnSum x V) K m j r q ∧
              (q < r → SourcePulseAlternative (columnSum u J) (columnSum v J) K r q) ∧
              (∀ c, q < c → c < r →
                carry (columnSum u J) c = 1 →
                carry (columnSum u J) (c + 1) = 0 →
                SourceReturnTransition (columnSum u J) (columnSum v J)
                  (columnSum w K) (columnSum z R) (columnSum y M) K r c))
) := Iff.rfl

-- Direct196Nongrowth.KFourUnitFourZeroThirdEndpointPhysicalActual.same_supplied_endpoint_physical; full explicit outer arguments: 29
example (t L W U V R M : Nat) (d e g b x z y : Nat → Nat)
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
    ((((((((((OriginalEarlierHigh t L W U V R M e g b x z y ∧
      SameRetainedZeroThirdExclusion t L W U V R M e g b x z y) ∧
      SameRetainedZeroThirdAncestry t R z) ∧
      SameRetainedZeroThirdFirstReset t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdSourceResidual t L W U V R M e g b x z y) ∧
    SameRetainedYExitClassification t L W U V R M e g b x z y) ∧
    SameRetainedSourceReignition t L W U V R M e g b x z y) ∧
    SameRetainedSourcePulse t L W U V R M e g b x z y) ∧
    SameRetainedSourceReturn t L W U V R M e g b x z y) ∧
      SameRetainedSourceSplice t L W U V R M e g b x z y) ∧
      SameRetainedLargeEndpoint t L W U V R M e g b x z y) ∧
      SameRetainedEndpointPhysical t L W U V R M e g b x z y := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdEndpointPhysicalActual.same_supplied_endpoint_physical t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdEndpointPhysicalCore.EightNinePhysicalRows
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdEndpointPhysicalCore.eight_nine_physical_rows
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdEndpointPhysicalCore.large_endpoint_eight_physical
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdEndpointPhysicalCore.large_endpoint_seven_is_first_high
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdEndpointPhysicalActual.SameRetainedEndpointPhysical
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdEndpointPhysicalActual.same_supplied_endpoint_physical
