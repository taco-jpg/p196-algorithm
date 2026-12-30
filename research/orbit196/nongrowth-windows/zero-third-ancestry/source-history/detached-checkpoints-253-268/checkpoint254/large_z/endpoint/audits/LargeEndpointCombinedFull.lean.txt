import P196.Direct196Nongrowth.KFourUnitFourZeroThirdLargeEndpointActual

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourPositiveContinuationCore
open Direct196Nongrowth.KFourUnitFourPositiveInteriorCore
open Direct196Nongrowth.KFourUnitFourCoupledExitCore
open Direct196Nongrowth.KFourUnitFourSmallCouplingCore
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourGenuinePrefixCore
open Direct196Nongrowth.KFourUnitFourZeroThirdBandExitCore
open Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceResidualCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceSpliceCore

set_option autoImplicit false
set_option Elab.async false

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

open Direct196Nongrowth.KFourUnitFourZeroThirdLargeEndpointCore
open Direct196Nongrowth.KFourUnitFourZeroThirdLargeEndpointActual

-- Direct196Nongrowth.KFourUnitFourZeroThirdLargeEndpointCore.EndpointUpperRows; full explicit outer arguments: 7
example (s t : PrefixCut) (p q z y a : Nat) :
    (Direct196Nongrowth.KFourUnitFourZeroThirdLargeEndpointCore.EndpointUpperRows s t p q z y a) ↔ (
UpperEdge s t p q z y ∧
  s.previousQ = 18 ∧ s.pBack = 0 ∧ s.qLow = 1 ∧
  s.zLow = 0 ∧ s.zBack = 1 ∧ s.yLow = 0 ∧ s.yBack = 1 ∧
  t.zLow = 1 ∧ t.yLow = 1 ∧
  ((p = 3 ∧ q = 7 ∧ z = 16 ∧ s.qBack = 0 ∧ t.qLow = 0 ∧ t.pBack = 1) ∨
    (p = 8 ∧ q = 16 ∧ z = 16 ∧ s.qBack = 1 ∧ t.qLow = 1 ∧ t.pBack = 0) ∨
    (p = 4 ∧ q = 8 ∧ z = 17 ∧ s.qBack = 0 ∧ t.qLow = 0 ∧ t.pBack = 0) ∨
    (p = 8 ∧ q = 17 ∧ z = 17 ∧ s.qBack = 1 ∧ t.qLow = 1 ∧ t.pBack = 1)) ∧
  ((z = 16 ∧ y = 12 ∧ t.zBack = 0 ∧
      ((a = 4 ∧ t.yBack = 0) ∨ (a = 5 ∧ t.yBack = 1))) ∨
    (z = 16 ∧ y = 13 ∧ t.zBack = 1 ∧
      ((a = 6 ∧ t.yBack = 0) ∨ (a = 7 ∧ t.yBack = 1))) ∨
    (z = 17 ∧ y = 14 ∧ a = 8 ∧ t.zBack = 0 ∧ t.yBack = 0))
) := Iff.rfl

-- Direct196Nongrowth.KFourUnitFourZeroThirdLargeEndpointCore.EndpointSourceRows; full explicit outer arguments: 4
example (S P : Nat → Nat) (K i : Nat) :
    (Direct196Nongrowth.KFourUnitFourZeroThirdLargeEndpointCore.EndpointSourceRows S P K i) ↔ (
LowImagePorts S P K i ∧
  ((P i = 3 ∧
      ((S i = 1 ∧ carry S (i + 1) = 0 ∧ backCarry S K i = 0 ∧
          carry S i + backCarry S K (i + 1) = 1) ∨
        (S i = 11 ∧ carry S (i + 1) = 1 ∧ backCarry S K i = 1 ∧
          carry S i + backCarry S K (i + 1) = 1))) ∨
    (P i = 4 ∧
      ((S i = 1 ∧ carry S i = 1 ∧ backCarry S K (i + 1) = 1 ∧
          carry S (i + 1) = 0 ∧ backCarry S K i = 0) ∨
        (S i = 2 ∧ carry S i = 0 ∧ backCarry S K (i + 1) = 0 ∧
          carry S (i + 1) = 0 ∧ backCarry S K i = 0) ∨
        (S i = 11 ∧ carry S i = 1 ∧ backCarry S K (i + 1) = 1 ∧
          carry S (i + 1) = 1 ∧ backCarry S K i = 1) ∨
        (S i = 12 ∧ carry S i = 0 ∧ backCarry S K (i + 1) = 0 ∧
          carry S (i + 1) = 1 ∧ backCarry S K i = 1))) ∨
    (P i = 8 ∧
      ((S i = 3 ∧ carry S i = 1 ∧ backCarry S K (i + 1) = 1 ∧
          carry S (i + 1) = 0 ∧ backCarry S K i = 0) ∨
        (S i = 4 ∧ carry S i = 0 ∧ backCarry S K (i + 1) = 0 ∧
          carry S (i + 1) = 0 ∧ backCarry S K i = 0) ∨
        (S i = 13 ∧ carry S i = 1 ∧ backCarry S K (i + 1) = 1 ∧
          carry S (i + 1) = 1 ∧ backCarry S K i = 1) ∨
        (S i = 14 ∧ carry S i = 0 ∧ backCarry S K (i + 1) = 0 ∧
          carry S (i + 1) = 1 ∧ backCarry S K i = 1))))
) := Iff.rfl

-- Direct196Nongrowth.KFourUnitFourZeroThirdLargeEndpointCore.EndpointEmissionRows; full explicit outer arguments: 5
example (a b g e beta : Nat) :
    (Direct196Nongrowth.KFourUnitFourZeroThirdLargeEndpointCore.EndpointEmissionRows a b g e beta) ↔ (
(a = 4 ∧ b = 14 ∧ g = 9 ∧ e = 0 ∧ beta = 1) ∨
  (a = 5 ∧ b = 15 ∧ g = 10 ∧ e = 1 ∧ beta = 0) ∨
  (a = 5 ∧ b = 15 ∧ g = 11 ∧ e = 2 ∧ beta = 1) ∨
  (a = 6 ∧ b = 16 ∧ g = 12 ∧ e = 3 ∧ beta = 0) ∨
  (a = 6 ∧ b = 16 ∧ g = 13 ∧ e = 4 ∧ beta = 1) ∨
  (a = 7 ∧ b = 17 ∧ g = 14 ∧ e = 5 ∧ beta = 0) ∨
  (a = 8 ∧ b = 18 ∧ g = 16 ∧ e = 7 ∧ beta = 0) ∨
  (a = 8 ∧ b = 18 ∧ g = 17 ∧ e = 8 ∧ beta = 1)
) := Iff.rfl

-- Direct196Nongrowth.KFourUnitFourZeroThirdLargeEndpointCore.EndpointRetainedNext; full explicit outer arguments: 7
example (A B G E : Nat → Nat) (V U i : Nat) :
    (Direct196Nongrowth.KFourUnitFourZeroThirdLargeEndpointCore.EndpointRetainedNext A B G E V U i) ↔ (
RetainedDeparture A B G E V U i ∧ E i ≠ 6 ∧
  (E i = 0 → ZeroNext A B G E V U i ∧ E (i + 1) = 0) ∧
  (E i = 1 → OneFollowing A B G E V U i) ∧
  (E i = 2 → TwoFollowing A B G E V U i) ∧
  (E i = 3 → ThreeFollowing A B G E V U i) ∧
  (E i = 4 → FourLowerNext A B G E V U i)
) := Iff.rfl

-- Direct196Nongrowth.KFourUnitFourZeroThirdLargeEndpointCore.EndpointFrame; full explicit outer arguments: 13
example (S P Q Z Y A B G E : Nat → Nat)
    (K V U i : Nat) :
    (Direct196Nongrowth.KFourUnitFourZeroThirdLargeEndpointCore.EndpointFrame S P Q Z Y A B G E K V U i) ↔ (
EndpointUpperRows (samePrefixCut P Q Z Y K i)
    (samePrefixCut P Q Z Y K (i + 1)) (P i) (Q i) (Z i) (Y i) (A i) ∧
  EndpointSourceRows S P K i ∧
  EndpointEmissionRows (A i) (B i) (G i) (E i) (backCarry B U (i + 1)) ∧
  EndpointRetainedNext A B G E V U i
) := Iff.rfl

-- Direct196Nongrowth.KFourUnitFourZeroThirdLargeEndpointCore.large_endpoint_upper_rows; full explicit outer arguments: 13
example
    (s t : PrefixCut) (p q z y a : Nat)
    (hEdge : UpperEdge s t p q z y)
    (hFamily : HighExitFamilies s t p q z y)
    (ha4 : 4 ≤ a) (ha8 : a ≤ 8)
    (hYA : a + 10 * (t.yLow + s.yBack) = 2 * y + s.yLow + t.yBack)
    (hLarge : 16 ≤ z) :
    EndpointUpperRows s t p q z y a := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdLargeEndpointCore.large_endpoint_upper_rows s t p q z y a hEdge hFamily ha4 ha8 hYA hLarge

-- Direct196Nongrowth.KFourUnitFourZeroThirdLargeEndpointCore.large_endpoint_source_rows; full explicit outer arguments: 6
example (S P : Nat → Nat) (K i : Nat)
    (h : LowImagePorts S P K i) (hP : P i = 3 ∨ P i = 4 ∨ P i = 8) :
    EndpointSourceRows S P K i := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdLargeEndpointCore.large_endpoint_source_rows S P K i h hP

-- Direct196Nongrowth.KFourUnitFourZeroThirdLargeEndpointCore.endpoint_emission_rows; full explicit outer arguments: 9
example (A B G E : Nat → Nat) (V U i : Nat)
    (hD : RetainedDeparture A B G E V U i) (hNoSix : E i ≠ 6) :
    EndpointEmissionRows (A i) (B i) (G i) (E i) (backCarry B U (i + 1)) := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdLargeEndpointCore.endpoint_emission_rows A B G E V U i hD hNoSix

-- Direct196Nongrowth.KFourUnitFourZeroThirdLargeEndpointCore.large_endpoint_rows; full explicit outer arguments: 17
example
    (S P Q Z Y A B G E : Nat → Nat) (K m V U j : Nat)
    (hClass : ClassifiedExit S P Q Z Y A K m j j)
    (hRetained : EndpointRetainedNext A B G E V U j)
    (hLarge : 16 ≤ Z j) :
    EndpointFrame S P Q Z Y A B G E K V U j := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdLargeEndpointCore.large_endpoint_rows S P Q Z Y A B G E K m V U j hClass hRetained hLarge

-- Direct196Nongrowth.KFourUnitFourZeroThirdLargeEndpointCore.large_endpoint_next_scalar; full explicit outer arguments: 16
example
    (s t u : PrefixCut) (p q z y a pn qn zn yn an : Nat)
    (hUpper : EndpointUpperRows s t p q z y a)
    (hNext : UpperEdge t u pn qn zn yn)
    (hYA : an + 10 * (u.yLow + t.yBack) = 2 * yn + t.yLow + u.yBack) :
    (q % 2 = 1 → p = 3 ∧ q = 7 ∧ z = 16 ∧ y = 13 ∧ a = 7) ∧
    (y = 12 → an = 0 ∨ (7 ≤ an ∧ an ≤ 18)) ∧
    (t.yBack = 0 → an ≠ 0) ∧
    (a = 4 → yn = 9 ∧ an = 9) ∧
    (a = 8 → yn = 9 ∧ an = 9) ∧
    (a = 6 →
      (an = 6 → zn = 10 ∧ yn = 2) ∧
      (an = 15 → zn = 13 ∧ yn = 7)) := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdLargeEndpointCore.large_endpoint_next_scalar s t u p q z y a pn qn zn yn an hUpper hNext hYA

-- Direct196Nongrowth.KFourUnitFourZeroThirdLargeEndpointCore.EndpointNextRows; full explicit outer arguments: 12
example (P Q Z Y A B G E : Nat → Nat) (K V U i : Nat) :
    (Direct196Nongrowth.KFourUnitFourZeroThirdLargeEndpointCore.EndpointNextRows P Q Z Y A B G E K V U i) ↔ (
UpperEdge (samePrefixCut P Q Z Y K (i + 1))
    (samePrefixCut P Q Z Y K (i + 1 + 1))
    (P (i + 1)) (Q (i + 1)) (Z (i + 1)) (Y (i + 1)) ∧
  PreHighColumn P Q Z Y A K (i + 1) ∧
  (Q i % 2 = 1 →
    P i = 3 ∧ Q i = 7 ∧ Z i = 16 ∧ Y i = 13 ∧ A i = 7 ∧ E i = 5) ∧
  (A i = 4 →
    Y (i + 1) = 9 ∧ A (i + 1) = 9 ∧
    ZeroNext A B G E V U i ∧ E (i + 1) = 0 ∧
    ReverseNineCut A B G V U (i + 1 + 1)) ∧
  (E i = 1 →
    OneFollowing A B G E V U i ∧
    ((B (i + 1) = 5 ∧ A (i + 1) = 0) ∨
      (B (i + 1) = 9 ∧ A (i + 1) = 13 ∧
        carry A (i + 1 + 1) = 1 ∧ backCarry A V (i + 1) = 1))) ∧
  (E i = 2 →
    TwoFollowing A B G E V U i ∧
    (B (i + 1) = 10 →
      A (i + 1) = 14 ∧ carry A (i + 1 + 1) = 1 ∧
        backCarry A V (i + 1) = 1)) ∧
  (E i = 3 →
    ThreeFollowing A B G E V U i ∧ 7 ≤ B (i + 1)) ∧
  (E i = 4 →
    FourLowerNext A B G E V U i ∧
    ((Z (i + 1) = 10 ∧ Y (i + 1) = 2 ∧ A (i + 1) = 6) ∨
      (Z (i + 1) = 13 ∧ Y (i + 1) = 7 ∧ A (i + 1) = 15))) ∧
  (A i = 8 → Y (i + 1) = 9 ∧ A (i + 1) = 9)
) := Iff.rfl

-- Direct196Nongrowth.KFourUnitFourZeroThirdLargeEndpointCore.large_endpoint_next_before_high; full explicit outer arguments: 20
example
    (S P Q Z Y A B G E : Nat → Nat) (K m V U j : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hClass : ClassifiedExit S P Q Z Y A K m j j)
    (hRetained : EndpointRetainedNext A B G E V U j)
    (hLarge : 16 ≤ Z j) (hGap : j + 1 < m) :
    EndpointNextRows P Q Z Y A B G E K V U j := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdLargeEndpointCore.large_endpoint_next_before_high S P Q Z Y A B G E K m V U j hRows hFirst hClass hRetained hLarge hGap

-- Direct196Nongrowth.KFourUnitFourZeroThirdLargeEndpointCore.large_endpoint_odd_or_first_high; full explicit outer arguments: 20
example
    (S P Q Z Y A B G E : Nat → Nat) (K m V U j : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hClass : ClassifiedExit S P Q Z Y A K m j j)
    (hRetained : EndpointRetainedNext A B G E V U j)
    (hLarge : 16 ≤ Z j) (hOdd : Q j % 2 = 1) :
    m = j + 1 ∨
      (P j = 3 ∧ Q j = 7 ∧ Z j = 16 ∧ Y j = 13 ∧ A j = 7 ∧ E j = 5) := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdLargeEndpointCore.large_endpoint_odd_or_first_high S P Q Z Y A B G E K m V U j hRows hFirst hClass hRetained hLarge hOdd

-- Direct196Nongrowth.KFourUnitFourZeroThirdLargeEndpointActual.SameRetainedLargeEndpoint; full explicit outer arguments: 13
example (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) :
    (Direct196Nongrowth.KFourUnitFourZeroThirdLargeEndpointActual.SameRetainedLargeEndpoint t L W U V R M e g b x z y) ↔ (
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

-- Direct196Nongrowth.KFourUnitFourZeroThirdLargeEndpointActual.same_supplied_large_endpoint; full explicit outer arguments: 29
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
    (((((((((OriginalEarlierHigh t L W U V R M e g b x z y ∧
      SameRetainedZeroThirdExclusion t L W U V R M e g b x z y) ∧
      SameRetainedZeroThirdAncestry t R z) ∧
      SameRetainedZeroThirdFirstReset t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdSourceResidual t L W U V R M e g b x z y) ∧
    SameRetainedYExitClassification t L W U V R M e g b x z y) ∧
    SameRetainedSourceReignition t L W U V R M e g b x z y) ∧
    SameRetainedSourcePulse t L W U V R M e g b x z y) ∧
    SameRetainedSourceReturn t L W U V R M e g b x z y) ∧
      SameRetainedSourceSplice t L W U V R M e g b x z y) ∧
      SameRetainedLargeEndpoint t L W U V R M e g b x z y := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdLargeEndpointActual.same_supplied_large_endpoint t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdLargeEndpointCore.EndpointUpperRows
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdLargeEndpointCore.EndpointSourceRows
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdLargeEndpointCore.EndpointEmissionRows
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdLargeEndpointCore.EndpointRetainedNext
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdLargeEndpointCore.EndpointFrame
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdLargeEndpointCore.large_endpoint_upper_rows
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdLargeEndpointCore.large_endpoint_source_rows
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdLargeEndpointCore.endpoint_emission_rows
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdLargeEndpointCore.large_endpoint_rows
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdLargeEndpointCore.large_endpoint_next_scalar
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdLargeEndpointCore.EndpointNextRows
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdLargeEndpointCore.large_endpoint_next_before_high
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdLargeEndpointCore.large_endpoint_odd_or_first_high
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdLargeEndpointActual.SameRetainedLargeEndpoint
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdLargeEndpointActual.same_supplied_large_endpoint
