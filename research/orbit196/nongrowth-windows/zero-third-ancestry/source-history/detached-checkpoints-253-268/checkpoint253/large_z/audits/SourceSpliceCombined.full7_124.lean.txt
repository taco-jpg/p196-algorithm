import P196.Direct196Nongrowth.KFourUnitFourZeroThirdSourceSpliceActual

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourGenuinePrefixCore
open Direct196Nongrowth.KFourUnitFourZeroThirdBandExitCore
open Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore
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
open Direct196Nongrowth.KFourUnitFourEarlierHighActual
open Direct196Nongrowth.KFourUnitFourZeroThirdSelectorActual
open Direct196Nongrowth.KFourUnitFourZeroThirdAncestryCore
open Direct196Nongrowth.KFourUnitFourZeroThirdAncestryActual
open Direct196Nongrowth.KFourUnitFourZeroThirdFirstResetCore
open Direct196Nongrowth.KFourUnitFourZeroThirdFirstResetActual
open Direct196Nongrowth.KFourUnitFourZeroThirdOrderReductionCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceResidualCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceResidualActual
open Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationActual
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionActual
open Direct196Nongrowth.KFourUnitFourZeroThirdSourcePulseCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourcePulseActual
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnActual
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceSpliceCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceSpliceCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceSpliceActual

set_option autoImplicit false
set_option Elab.async false

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceSpliceCore.seventeen_exit_next_rows; full explicit outer arguments: 12
example
    (s t u : PrefixCut) (p q pn qn zn yn : Nat)
    (hCurrent : UpperEdge s t p q 17 14)
    (hNext : UpperEdge t u pn qn zn yn)
    (hQ : q = 8 ∨ q = 17) :
    t.zLow = 1 ∧ t.zBack = 0 ∧ t.yLow = 1 ∧
      ((zn = 9 ∧ yn = 9 ∧ u.zLow = 1 ∧ u.zBack = 0) ∨
        (7 ≤ zn ∧ zn ≤ 8 ∧ 15 ≤ yn ∧ yn ≤ 18 ∧ u.zLow = 0)) := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSourceSpliceCore.seventeen_exit_next_rows s t u p q pn qn zn yn hCurrent hNext hQ

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceSpliceCore.seventeen_exit_successor_gap; full explicit outer arguments: 15
example
    (s t u : PrefixCut) (p q pn qn zn yn an : Nat)
    (hCurrent : UpperEdge s t p q 17 14)
    (hNext : UpperEdge t u pn qn zn yn)
    (hQ : q = 8 ∨ q = 17)
    (hBack : t.yBack = 1)
    (hYA : an + 10 * (u.yLow + t.yBack) =
      2 * yn + t.yLow + u.yBack) :
    an = 0 ∨ (11 ≤ an ∧ an ≤ 18) := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSourceSpliceCore.seventeen_exit_successor_gap s t u p q pn qn zn yn an hCurrent hNext hQ hBack hYA

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceSpliceCore.large_Z_exit_is_departure; full explicit outer arguments: 18
example
    (S P Q Z Y A : Nat → Nat) (K m j r : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hBand : ∀ i, 3 ≤ i → i < j → A i = 9)
    (hAjLower : 4 ≤ A j) (hAjUpper : A j ≤ 8)
    (hBad : j < m)
    (hClass : ClassifiedExit S P Q Z Y A K m j r)
    (hLargeZ : 16 ≤ Z r) :
    r = j := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSourceSpliceCore.large_Z_exit_is_departure S P Q Z Y A K m j r hRows hFirst hBand hAjLower hAjUpper hBad hClass hLargeZ

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceSpliceCore.large_Z_refinement_at_departure; full explicit outer arguments: 19
example
    (S P Q Z Y A : Nat → Nat) (K m j r q : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hBand : ∀ i, 3 ≤ i → i < j → A i = 9)
    (hAjLower : 4 ≤ A j) (hAjUpper : A j ≤ 8)
    (hBad : j < m)
    (hRe : ReignitionRefinement S P Q Z Y A K m j r q)
    (hLargeZ : 16 ≤ Z r) :
    ReignitionRefinement S P Q Z Y A K m j r q ∧ r = j := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSourceSpliceCore.large_Z_refinement_at_departure S P Q Z Y A K m j r q hRows hFirst hBand hAjLower hAjUpper hBad hRe hLargeZ

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceSpliceCore.strict_exit_has_small_Z; full explicit outer arguments: 18
example
    (S P Q Z Y A : Nat → Nat) (K m j r : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hBand : ∀ i, 3 ≤ i → i < j → A i = 9)
    (hAjLower : 4 ≤ A j) (hAjUpper : A j ≤ 8)
    (hBad : j < m)
    (hClass : ClassifiedExit S P Q Z Y A K m j r)
    (hStrict : r < j) :
    Z r = 6 ∨ Z r = 7 := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSourceSpliceCore.strict_exit_has_small_Z S P Q Z Y A K m j r hRows hFirst hBand hAjLower hAjUpper hBad hClass hStrict

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceSpliceActual.SameRetainedSourceSplice; full explicit outer arguments: 13
example (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) :
    (Direct196Nongrowth.KFourUnitFourZeroThirdSourceSpliceActual.SameRetainedSourceSplice t L W U V R M e g b x z y) ↔ (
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

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceSpliceActual.same_supplied_source_splice; full explicit outer arguments: 29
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
    ((((((((OriginalEarlierHigh t L W U V R M e g b x z y ∧
      SameRetainedZeroThirdExclusion t L W U V R M e g b x z y) ∧
      SameRetainedZeroThirdAncestry t R z) ∧
      SameRetainedZeroThirdFirstReset t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdSourceResidual t L W U V R M e g b x z y) ∧
    SameRetainedYExitClassification t L W U V R M e g b x z y) ∧
    SameRetainedSourceReignition t L W U V R M e g b x z y) ∧
    SameRetainedSourcePulse t L W U V R M e g b x z y) ∧
    SameRetainedSourceReturn t L W U V R M e g b x z y) ∧
      SameRetainedSourceSplice t L W U V R M e g b x z y := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSourceSpliceActual.same_supplied_source_splice t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceSpliceCore.seventeen_exit_next_rows
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceSpliceCore.seventeen_exit_successor_gap
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceSpliceCore.large_Z_exit_is_departure
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceSpliceCore.large_Z_refinement_at_departure
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceSpliceCore.strict_exit_has_small_Z
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceSpliceActual.SameRetainedSourceSplice
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceSpliceActual.same_supplied_source_splice
