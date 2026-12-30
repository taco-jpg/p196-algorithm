import P196.Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore
import P196.Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnActual

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourGenuinePrefixCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceResidualCore
open Direct196Nongrowth.KFourUnitFourZeroThirdBandDriftCore
open Direct196Nongrowth.KFourUnitFourZeroThirdBandExitCore
open Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourcePulseCore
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
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceResidualActual
open Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationActual
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionActual
open Direct196Nongrowth.KFourUnitFourZeroThirdSourcePulseActual
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnActual

set_option autoImplicit false
set_option Elab.async false

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.ReturnPhase; full explicit arguments: 5
example (s : PrefixCut) (previous low zl zb : Nat)  :
  (Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.ReturnPhase s previous low zl zb) ↔ (
s.previousQ = previous ∧ s.qLow = low ∧ s.zLow = zl ∧ s.zBack = zb
) := Iff.rfl

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.ReturnRowCases; full explicit arguments: 7
example (s t : PrefixCut) (source p q z inner : Nat)  :
  (Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.ReturnRowCases s t source p q z inner) ↔ (
s.pBack = 0 ∧ t.pBack = 0 ∧
  s.yLow = 0 ∧ s.yBack = 1 ∧ t.yLow = 0 ∧ t.yBack = 1 ∧
  ((source = 0 ∧ p = 2 ∧ q = 4 ∧ z = 4 ∧ inner = 1 ∧
      ReturnPhase s 0 0 1 0 ∧ s.qBack = 0 ∧ ReturnPhase t 4 0 0 0) ∨
    (source = 3 ∧ p = 7 ∧ q = 14 ∧ z = 14 ∧ inner = 0 ∧
      ReturnPhase s 18 1 0 1 ∧ s.qBack = 1 ∧ ReturnPhase t 14 1 1 1) ∨
    (source = 4 ∧ p = 9 ∧ q = 18 ∧ z = 9 ∧ inner = 0 ∧
      s.previousQ = 0 ∧ s.qLow = 0 ∧ s.qBack = 1 ∧
      ((s.zLow = 1 ∧ s.zBack = 0 ∧ ReturnPhase t 18 1 1 0) ∨
        (s.zLow = 0 ∧ s.zBack = 1 ∧ ReturnPhase t 18 1 0 1))) ∨
    (source = 4 ∧ p = 9 ∧ q = 18 ∧ z = 14 ∧ inner = 0 ∧
      ReturnPhase s 14 1 1 1 ∧ s.qBack = 1 ∧ ReturnPhase t 18 1 1 0))
) := Iff.rfl

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.ReturnSuccessorRows; full explicit arguments: 7
example (S P Q Z Y : Nat → Nat) (K d : Nat)  :
  (Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.ReturnSuccessorRows S P Q Z Y K d) ↔ (
Y (d + 1) = 9 ∧
  (S d = 0 →
    S (d + 1) = 10 ∧ P (d + 1) = 0 ∧ Q (d + 1) = 0 ∧ Z (d + 1) = 4 ∧
    carry S (d + 2) = 1 ∧ backCarry S K (d + 2) = 0 ∧
    ReturnPhase (samePrefixCut P Q Z Y K (d + 2)) 0 0 0 1) ∧
  (S d = 3 →
    S (d + 1) = 4 ∧ P (d + 1) = 9 ∧ Q (d + 1) = 18 ∧ Z (d + 1) = 14 ∧
    carry S (d + 2) = 0 ∧ backCarry S K (d + 2) = 1 ∧
    ReturnPhase (samePrefixCut P Q Z Y K (d + 2)) 18 1 1 0) ∧
  (S d = 4 →
    (S (d + 1) = 0 ∧ P (d + 1) = 0 ∧ Q (d + 1) = 0 ∧ Z (d + 1) = 9 ∧
      carry S (d + 2) = 0 ∧ backCarry S K (d + 2) = 0 ∧
      ((ReturnPhase (samePrefixCut P Q Z Y K (d + 1)) 18 1 1 0 ∧
          ReturnPhase (samePrefixCut P Q Z Y K (d + 2)) 0 0 1 0) ∨
        (ReturnPhase (samePrefixCut P Q Z Y K (d + 1)) 18 1 0 1 ∧
          ReturnPhase (samePrefixCut P Q Z Y K (d + 2)) 0 0 0 1))) ∨
    (S (d + 1) = 3 ∧ P (d + 1) = 7 ∧ Q (d + 1) = 14 ∧ Z (d + 1) = 14 ∧
      carry S (d + 2) = 0 ∧ backCarry S K (d + 2) = 1 ∧
      ReturnPhase (samePrefixCut P Q Z Y K (d + 1)) 18 1 0 1 ∧
      ReturnPhase (samePrefixCut P Q Z Y K (d + 2)) 14 1 1 1))
) := Iff.rfl

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.SourceReturnTransition; full explicit arguments: 8
example (S P Q Z Y : Nat → Nat) (K r d : Nat)  :
  (Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.SourceReturnTransition S P Q Z Y K r d) ↔ (
ReturnRowCases (samePrefixCut P Q Z Y K d)
    (samePrefixCut P Q Z Y K (d + 1))
    (S d) (P d) (Q d) (Z d) (backCarry S K (d + 1)) ∧
  (d + 1 < r →
    ReturnSuccessorRows S P Q Z Y K d ∧
    (carry S (d + 2) = 1 ↔ S d = 0) ∧
    (carry S (d + 2) = 0 ↔ S d = 3 ∨ S d = 4))
) := Iff.rfl

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.carry_return_transition; full explicit arguments: 23
example
    (S P Q Z Y A : Nat → Nat) (K m j r q d : Nat)
    (hS : Admissible K S) (hNG : carry S K = 0)
    (hSP : ∀ i, i < K → nextColumns S K i = P i)
    (hRows : FourStepRows P Q Z Y A K) (hFirst : FirstHighCut P K 3 m)
    (hBand : ∀ i, 3 ≤ i → i < j → A i = 9)
    (hRe : ReignitionRefinement S P Q Z Y A K m j r q)
    (hqd : q < d) (hdr : d < r)
    (hLow : carry S d = 1) (hDrop : carry S (d + 1) = 0)  :
  SourceReturnTransition S P Q Z Y K r d := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.carry_return_transition S P Q Z Y A K m j r q d hS hNG hSP hRows hFirst hBand hRe hqd hdr hLow hDrop

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.first_return_transition; full explicit arguments: 21
example
    (S P Q Z Y A : Nat → Nat) (K m j r q d : Nat)
    (hS : Admissible K S) (hNG : carry S K = 0)
    (hSP : ∀ i, i < K → nextColumns S K i = P i)
    (hRows : FourStepRows P Q Z Y A K) (hFirst : FirstHighCut P K 3 m)
    (hBand : ∀ i, 3 ≤ i → i < j → A i = 9)
    (hRe : ReignitionRefinement S P Q Z Y A K m j r q)
    (hReturn : SourcePulseReturnAt S P K q d) (hdr : d < r)  :
  SourceReturnTransition S P Q Z Y K r d := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.first_return_transition S P Q Z Y A K m j r q d hS hNG hSP hRows hFirst hBand hRe hReturn hdr

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.local_return_then_reignition; full explicit arguments: 0
example  :
  let s : EarlierCut := ⟨1, 0, ⟨0, 0, 0, 0, 1, 0, 0, 1⟩⟩
    let t : EarlierCut := ⟨0, 1, ⟨4, 0, 0, 0, 0, 0, 0, 1⟩⟩
    let u : EarlierCut := ⟨1, 0, ⟨0, 0, 0, 0, 0, 1, 0, 1⟩⟩
    PrefixInvariant s.prefix ∧ PrefixInvariant t.prefix ∧ PrefixInvariant u.prefix ∧
    EarlierEdge s t 0 2 4 4 9 ∧ EarlierEdge t u 10 0 0 4 9 ∧
    s.sourceLow = 1 ∧ t.sourceLow = 0 ∧ u.sourceLow = 1 := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.local_return_then_reignition

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnActual.SameRetainedSourceReturn; full explicit arguments: 13
example (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat)  :
  (Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnActual.SameRetainedSourceReturn t L W U V R M e g b x z y) ↔ (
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

-- Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnActual.same_supplied_source_return; full explicit arguments: 29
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
    (hp : RetainedIncomingPorts U V R M b x z y)  :
  (((((((OriginalEarlierHigh t L W U V R M e g b x z y ∧
      SameRetainedZeroThirdExclusion t L W U V R M e g b x z y) ∧
      SameRetainedZeroThirdAncestry t R z) ∧
      SameRetainedZeroThirdFirstReset t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdSourceResidual t L W U V R M e g b x z y) ∧
    SameRetainedYExitClassification t L W U V R M e g b x z y) ∧
    SameRetainedSourceReignition t L W U V R M e g b x z y) ∧
    SameRetainedSourcePulse t L W U V R M e g b x z y) ∧
    SameRetainedSourceReturn t L W U V R M e g b x z y := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnActual.same_supplied_source_return t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.ReturnPhase
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.ReturnRowCases
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.ReturnSuccessorRows
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.SourceReturnTransition
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.carry_return_transition
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.first_return_transition
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnCore.local_return_then_reignition
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnActual.SameRetainedSourceReturn
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSourceReturnActual.same_supplied_source_return
