import P196.Direct196Nongrowth.KFourUnitFourZeroThirdEndpointBoundaryActual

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
open Direct196Nongrowth.KFourUnitFourZeroThirdEndpointBoundaryCore
open Direct196Nongrowth.KFourUnitFourZeroThirdEndpointBoundaryActual

-- Direct196Nongrowth.KFourUnitFourZeroThirdEndpointBoundaryCore.EightFirstHighBoundaryRows; full explicit outer arguments: 7
example (P Q Z Y A : Nat → Nat) (K i : Nat) :
    (Direct196Nongrowth.KFourUnitFourZeroThirdEndpointBoundaryCore.EightFirstHighBoundaryRows P Q Z Y A K i) ↔ (
Z (i + 1) = 9 ∧ Y (i + 1) = 9 ∧ A (i + 1) = 9 ∧
  P i = 8 ∧ Q i = 17 ∧ Z i = 17 ∧ Y i = 14 ∧ A i = 8 ∧
  carry P (i + 1) = 0 ∧ backCarry P K (i + 1) = 1 ∧
  carry P (i + 1 + 1) = 1 ∧
  carry Q (i + 1) = 1 ∧ carry Z (i + 1) = 1 ∧ carry Y (i + 1) = 1 ∧
  backCarry Z (K + 1) (i + 1) = 0 ∧
  backCarry Y (K + 1) (i + 1) = 0 ∧
  carry Z (i + 1 + 1) = 1 ∧ backCarry Z (K + 1) (i + 1 + 1) = 0 ∧
  carry Y (i + 1 + 1) = 1 ∧ backCarry Y (K + 1) (i + 1 + 1) = 0 ∧
  2 * (i + 1) + 1 < K ∧
  ((P (i + 1) = 10 ∧ Q (i + 1) = 1 ∧
      backCarry P K (i + 1 + 1) = 1 ∧
      carry Q (i + 1 + 1) = 0 ∧ backCarry Q K (i + 1) = 0) ∨
    (P (i + 1) = 15 ∧ Q (i + 1) = 10 ∧
      backCarry P K (i + 1 + 1) = 0 ∧
      carry Q (i + 1 + 1) = 1 ∧ backCarry Q K (i + 1) = 1))
) := Iff.rfl

-- Direct196Nongrowth.KFourUnitFourZeroThirdEndpointBoundaryCore.large_endpoint_boundary_eight_rows; full explicit outer arguments: 21
example (S P Q Z Y A B G E : Nat → Nat) (K m V U j : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hClass : ClassifiedExit S P Q Z Y A K m j j)
    (hRetained : EndpointRetainedNext A B G E V U j)
    (hLarge : 16 ≤ Z j) (hBoundary : m = j + 1) (hA8 : A j = 8) :
    EightFirstHighBoundaryRows P Q Z Y A K j := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdEndpointBoundaryCore.large_endpoint_boundary_eight_rows S P Q Z Y A B G E K m V U j hRows hFirst hClass hRetained hLarge hBoundary hA8

-- Direct196Nongrowth.KFourUnitFourZeroThirdEndpointBoundaryCore.large_endpoint_eight_physical_all; full explicit outer arguments: 22
example (S P Q Z Y A B G E : Nat → Nat) (K m V U j : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hC : CoupledRows A B G E V U) (hVK : V = K + 1)
    (hClass : ClassifiedExit S P Q Z Y A K m j j)
    (hRetained : EndpointRetainedNext A B G E V U j)
    (hLarge : 16 ≤ Z j) (hA8 : A j = 8) :
    EightNinePhysicalRows A B G E V U j := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdEndpointBoundaryCore.large_endpoint_eight_physical_all S P Q Z Y A B G E K m V U j hRows hFirst hC hVK hClass hRetained hLarge hA8

-- Direct196Nongrowth.KFourUnitFourZeroThirdEndpointBoundaryCore.large_endpoint_no_seven; full explicit outer arguments: 21
example (S P Q Z Y A B G E : Nat → Nat) (K m V U j : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hC : CoupledRows A B G E V U) (hVK : V = K + 1)
    (hClass : ClassifiedExit S P Q Z Y A K m j j)
    (hRetained : EndpointRetainedNext A B G E V U j)
    (hLarge : 16 ≤ Z j) :
    E j ≠ 7 := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdEndpointBoundaryCore.large_endpoint_no_seven S P Q Z Y A B G E K m V U j hRows hFirst hC hVK hClass hRetained hLarge

-- Direct196Nongrowth.KFourUnitFourZeroThirdEndpointBoundaryActual.SameRetainedEndpointBoundary; full explicit outer arguments: 13
example (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) :
    (Direct196Nongrowth.KFourUnitFourZeroThirdEndpointBoundaryActual.SameRetainedEndpointBoundary t L W U V R M e g b x z y) ↔ (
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
            columnSum e L r ≠ 7 ∧
            (columnSum x V r = 8 →
              EightNinePhysicalRows (columnSum x V) (columnSum b U)
                (columnSum g W) (columnSum e L) V U r) ∧
            (m = r + 1 → columnSum x V r = 8 →
              EightFirstHighBoundaryRows (columnSum v J) (columnSum w K)
                (columnSum z R) (columnSum y M) (columnSum x V) K r)) ∧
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

-- Direct196Nongrowth.KFourUnitFourZeroThirdEndpointBoundaryActual.same_supplied_endpoint_boundary; full explicit outer arguments: 29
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
    (((((((((((OriginalEarlierHigh t L W U V R M e g b x z y ∧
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
      SameRetainedEndpointPhysical t L W U V R M e g b x z y) ∧
      SameRetainedEndpointBoundary t L W U V R M e g b x z y := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdEndpointBoundaryActual.same_supplied_endpoint_boundary t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdEndpointBoundaryCore.EightFirstHighBoundaryRows
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdEndpointBoundaryCore.large_endpoint_boundary_eight_rows
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdEndpointBoundaryCore.large_endpoint_eight_physical_all
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdEndpointBoundaryCore.large_endpoint_no_seven
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdEndpointBoundaryActual.SameRetainedEndpointBoundary
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdEndpointBoundaryActual.same_supplied_endpoint_boundary
