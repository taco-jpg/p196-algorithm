import P196.Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore
import P196.Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationActual

namespace YExitClassificationCombinedFull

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

open Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore
open Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationActual

example (s t : PrefixCut) (p q z y : Nat)  :
    Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore.UpperEdge s t p q z y ↔
    (PrefixBounded s ∧ PrefixBounded t ∧
  p ≤ 9 ∧ q ≤ 18 ∧ z ≤ 18 ∧ y ≤ 18 ∧
  t.previousQ = q ∧
  s.pBack = (p + t.pBack) / 10 ∧
  t.qLow = (q + s.qLow) / 10 ∧ s.qBack = (q + t.qBack) / 10 ∧
  t.zLow = (z + s.zLow) / 10 ∧ s.zBack = (z + t.zBack) / 10 ∧
  t.yLow = (y + s.yLow) / 10 ∧ s.yBack = (y + t.yBack) / 10 ∧
  q + 10 * s.pBack = 2 * p + t.pBack ∧
  z + 10 * (t.qLow + (s.previousQ + s.qBack) / 10) =
    q + s.previousQ + s.qLow + s.qBack ∧
  y + 10 * (t.zLow + s.zBack) = 2 * z + s.zLow + t.zBack) := Iff.rfl

example
    (P Q Z Y A : Nat → Nat) (K m r : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m) (hr3 : 3 ≤ r) (hrm : r < m)  :    UpperEdge (samePrefixCut P Q Z Y K r)
      (samePrefixCut P Q Z Y K (r + 1)) (P r) (Q r) (Z r) (Y r) := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore.same_upper_edge P Q Z Y A K m r hRows hFirst hr3 hrm

example (s : PrefixCut)  :
    Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore.Y01Shape s ↔
    (PrefixBounded s ∧
    ((s.pBack = 0 ∧ s.previousQ = 0 ∧ s.qLow = 0 ∧
        ((s.zLow = 1 ∧ s.zBack = 0) ∨ (s.zLow = 0 ∧ s.zBack = 1))) ∨
      (s.pBack = 0 ∧ s.previousQ = 4 ∧ s.qLow = 0 ∧
        s.zLow = 0 ∧ s.zBack = 0) ∨
      (s.pBack = 0 ∧ s.previousQ = 18 ∧ s.qLow = 1 ∧
        ((s.zLow = 1 ∧ s.zBack = 0) ∨ (s.zLow = 0 ∧ s.zBack = 1))) ∨
      (s.pBack = 0 ∧ s.previousQ = 14 ∧ s.qLow = 1 ∧
        s.zLow = 1 ∧ s.zBack = 1) ∨
      (s.pBack = 1 ∧ s.previousQ = 9 ∧
        ((s.qLow = 0 ∧ s.qBack = 0) ∨ (s.qLow = 1 ∧ s.qBack = 1)) ∧
        ((s.zLow = 1 ∧ s.zBack = 0) ∨ (s.zLow = 0 ∧ s.zBack = 1))) ∨
      (s.pBack = 1 ∧ s.previousQ = 13 ∧ s.qLow = 1 ∧
        s.zLow = 0 ∧ s.zBack = 0) ∨
      (s.pBack = 1 ∧ s.previousQ = 5 ∧ s.qLow = 0 ∧
        s.zLow = 1 ∧ s.zBack = 1))) := Iff.rfl

example (s : PrefixCut)
    (hI : PrefixInvariant s) (hLow : s.yLow = 0) (hBack : s.yBack = 1)  :    Y01Shape s := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore.invariant_y01_shape s hI hLow hBack

example (s t : PrefixCut) (p q z y : Nat)  :
    Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore.HighExitFamilies s t p q z y ↔
    ((1 ≤ p ∧ p ≤ 8 ∧ 12 ≤ y ∧ y ≤ 14 ∧
    s.pBack = 0 ∧ s.yLow = 0 ∧ s.yBack = 1 ∧ t.yLow = 1 ∧
    q = 2 * p + t.pBack) ∧
  ((s.previousQ = 0 ∧ s.qLow = 0 ∧ s.qBack = 0 ∧
      s.zLow = 1 ∧ s.zBack = 0 ∧ t.qLow = 0 ∧ t.zLow = 0 ∧
      q = z ∧ 5 ≤ z ∧ z ≤ 6 ∧ y = 2 * z + 1 + t.zBack) ∨
    (s.previousQ = 0 ∧ s.qLow = 0 ∧ s.qBack = 1 ∧
      s.zLow = 1 ∧ s.zBack = 0 ∧ t.qLow = 1 ∧ t.zLow = 0 ∧
      q = z + 9 ∧ 5 ≤ z ∧ z ≤ 6 ∧ y = 2 * z + 1 + t.zBack) ∨
    (s.previousQ = 4 ∧ s.qLow = 0 ∧ s.qBack = 0 ∧
      s.zLow = 0 ∧ s.zBack = 0 ∧ t.qLow = 0 ∧ t.zLow = 0 ∧
      z = q + 4 ∧ 6 ≤ z ∧ z ≤ 7 ∧ y = 2 * z + t.zBack) ∨
    (s.previousQ = 4 ∧ s.qLow = 0 ∧ s.qBack = 1 ∧
      s.zLow = 0 ∧ s.zBack = 0 ∧ t.qLow = 1 ∧ t.zLow = 0 ∧
      q = z + 5 ∧ 6 ≤ z ∧ z ≤ 7 ∧ y = 2 * z + t.zBack) ∨
    (s.previousQ = 18 ∧ s.qLow = 1 ∧ s.qBack = 0 ∧
      s.zLow = 0 ∧ s.zBack = 1 ∧ t.qLow = 0 ∧ t.zLow = 1 ∧
      z = q + 9 ∧ 16 ≤ z ∧ z ≤ 17 ∧ y + 20 = 2 * z + t.zBack) ∨
    (s.previousQ = 18 ∧ s.qLow = 1 ∧ s.qBack = 1 ∧
      s.zLow = 0 ∧ s.zBack = 1 ∧ t.qLow = 1 ∧ t.zLow = 1 ∧
      z = q ∧ 16 ≤ z ∧ z ≤ 17 ∧ y + 20 = 2 * z + t.zBack))) := Iff.rfl

example (s t : PrefixCut) (p q z y : Nat)
    (hEdge : UpperEdge s t p q z y) (hI : PrefixInvariant s)
    (hLow : s.yLow = 0) (hBack : s.yBack = 1)
    (hLower : 12 ≤ y) (hUpper : y ≤ 14) (hSafe : PrefixSafe t)  :    HighExitFamilies s t p q z y := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore.upper_high_exit_families s t p q z y hEdge hI hLow hBack hLower hUpper hSafe

example (p q z previousQ : Nat)  :
    Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore.Y14CoefficientRows p q z previousQ ↔
    ((p = 3 ∧ q = 6 ∧ z = 6 ∧ previousQ = 0) ∨
  (p = 7 ∧ q = 15 ∧ z = 6 ∧ previousQ = 0) ∨
  (p = 1 ∧ q = 3 ∧ z = 7 ∧ previousQ = 4) ∨
  (p = 6 ∧ q = 12 ∧ z = 7 ∧ previousQ = 4) ∨
  (p = 4 ∧ q = 8 ∧ z = 17 ∧ previousQ = 18) ∨
  (p = 8 ∧ q = 17 ∧ z = 17 ∧ previousQ = 18)) := Iff.rfl

example (s t : PrefixCut) (p q z : Nat)
    (hBound : PrefixBounded t) (h : HighExitFamilies s t p q z 14)  :    Y14CoefficientRows p q z s.previousQ := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore.families_at_fourteen s t p q z hBound h

example (S P : Nat → Nat) (K r : Nat)
    (h : LowImagePorts S P K r) (hPositive : 1 ≤ P r) (hSmall : P r ≤ 8)  :    carry S (r + 1) = backCarry S K r ∧
      ((S r ≤ 4 ∧ carry S (r + 1) = 0 ∧ backCarry S K r = 0 ∧
          P r = 2 * S r + carry S r + backCarry S K (r + 1)) ∨
        (10 ≤ S r ∧ S r ≤ 14 ∧ carry S (r + 1) = 1 ∧ backCarry S K r = 1 ∧
          P r + 20 = 2 * S r + carry S r + backCarry S K (r + 1))) := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore.matched_source_image S P K r h hPositive hSmall

example (S P : Nat → Nat) (K r : Nat)
    (h : LowImagePorts S P K r)  :    (P r = 3 → S r = 1 ∨ S r = 11) ∧
    (P r = 7 → S r = 3 ∨ S r = 13) ∧
    (P r = 1 → S r = 0 ∨ S r = 10) ∧
    (P r = 6 → S r = 2 ∨ S r = 3 ∨ S r = 12 ∨ S r = 13) ∧
    (P r = 4 → S r = 1 ∨ S r = 2 ∨ S r = 11 ∨ S r = 12) ∧
    (P r = 8 → S r = 3 ∨ S r = 4 ∨ S r = 13 ∨ S r = 14) := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore.y14_source_values S P K r h

example
    (P Q Z Y A : Nat → Nat) (K m r : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m) (hr3 : 3 ≤ r) (hrm : r < m)
    (hBack : backCarry P K r = 0)  :    backCarry P K (r - 1) = 0 ∧ Q (r - 1) = 2 * P (r - 1) := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore.zero_back_predecessor P Q Z Y A K m r hRows hFirst hr3 hrm hBack

example
    (S P : Nat → Nat) (K r : Nat)
    (hS : Admissible K S) (hNG : carry S K = 0)
    (hSP : ∀ i, i < K → nextColumns S K i = P i)
    (hReset : carry S 4 = 0) (hr5 : 5 ≤ r) (hrK : r < K)
    (hPrevious : P (r - 1) = 9) (hPositive : 1 ≤ P r)
    (hSmall : P r ≤ 8)  :    ∃ i, 4 ≤ i ∧ i ≤ r ∧ 10 ≤ S i := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore.nine_predecessor_low_image_requires_source_high S P K r hS hNG hSP hReset hr5 hrK hPrevious hPositive hSmall

example (s t : PrefixCut) (p q z y : Nat)
    (h : HighExitFamilies s t p q z y)  :    s.previousQ = 0 ∨ s.previousQ = 4 ∨ s.previousQ = 18 := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore.families_previous s t p q z y h

example (s t : PrefixCut) (p q z y : Nat)
    (h : HighExitFamilies s t p q z y) (hLarge : 16 ≤ z)  :    s.previousQ = 18 ∧ s.zLow = 0 ∧ s.zBack = 1 := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore.families_large_z s t p q z y h hLarge

example
    (P Q Z Y A : Nat → Nat) (K m r : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hInitial : PrefixInitial P Q Z Y K 3)
    (hExit : FirstYHighAfter Y (K + 1) 3 r) (hrm : r < m)
    (hFamily : HighExitFamilies (samePrefixCut P Q Z Y K r)
      (samePrefixCut P Q Z Y K (r + 1)) (P r) (Q r) (Z r) (Y r))
    (hLarge : 16 ≤ Z r)  :    5 ≤ r := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore.first_exit_large_z_after_four P Q Z Y A K m r hRows hFirst hInitial hExit hrm hFamily hLarge

example (p q z previousQ : Nat)
    (h : Y14CoefficientRows p q z previousQ) (hEven : q % 2 = 0)  :    (p = 3 ∧ q = 6 ∧ z = 6 ∧ previousQ = 0) ∨
      (p = 6 ∧ q = 12 ∧ z = 7 ∧ previousQ = 4) ∨
      (p = 4 ∧ q = 8 ∧ z = 17 ∧ previousQ = 18) := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore.y14_even_rows p q z previousQ h hEven

example (S P Q Z Y A : Nat → Nat) (K m j r : Nat)  :
    Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore.ClassifiedExit S P Q Z Y A K m j r ↔
    (r ≤ j ∧ r < m ∧ FirstYHighAfter Y (K + 1) 3 r ∧
  PreHighColumn P Q Z Y A K r ∧
  UpperEdge (samePrefixCut P Q Z Y K r)
    (samePrefixCut P Q Z Y K (r + 1)) (P r) (Q r) (Z r) (Y r) ∧
  HighExitFamilies (samePrefixCut P Q Z Y K r)
    (samePrefixCut P Q Z Y K (r + 1)) (P r) (Q r) (Z r) (Y r) ∧
  LowImagePorts S P K r ∧
  carry S (r + 1) = backCarry S K r ∧
  (S r ≤ 4 ∨ (10 ≤ S r ∧ S r ≤ 14)) ∧
  ((Q (r - 1) = 0 ∧ P (r - 1) = 0) ∨
    (Q (r - 1) = 4 ∧ P (r - 1) = 2) ∨
    (Q (r - 1) = 18 ∧ P (r - 1) = 9)) ∧
  (r < j → Y r = 14 ∧ backCarry Y (K + 1) (r + 1) = 1) ∧
  (r = j →
    (Y j = 12 ∧ (A j = 4 ∨ A j = 5)) ∨
    (Y j = 13 ∧ (A j = 6 ∨ A j = 7)) ∨
    (Y j = 14 ∧ A j = 8 ∧ backCarry Y (K + 1) (j + 1) = 0)) ∧
  (Y r = 14 → Y14CoefficientRows (P r) (Q r) (Z r) (Q (r - 1))) ∧
  (r + 2 < j →
    (P r = 3 ∧ Q r = 6 ∧ Z r = 6 ∧ Q (r - 1) = 0) ∨
    (P r = 6 ∧ Q r = 12 ∧ Z r = 7 ∧ Q (r - 1) = 4) ∨
    (P r = 4 ∧ Q r = 8 ∧ Z r = 17 ∧ Q (r - 1) = 18)) ∧
  (16 ≤ Z r → ∃ i, 4 ≤ i ∧ i ≤ r ∧ 10 ≤ S i)) := Iff.rfl

example
    (S P Q Z Y A : Nat → Nat) (K m j : Nat)
    (hS : Admissible K S) (hSNG : carry S K = 0)
    (hSP : ∀ i, i < K → nextColumns S K i = P i)
    (hReset : carry S 4 = 0)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hInitial : PrefixInitial P Q Z Y K 3)
    (hj : 3 ≤ j) (hBand : ∀ i, 3 ≤ i → i < j → A i = 9)
    (hAjLower : 4 ≤ A j) (hAjUpper : A j ≤ 8) (hBad : j < m)  :    ∃ r, ClassifiedExit S P Q Z Y A K m j r := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore.first_y_high_source_classification S P Q Z Y A K m j hS hSNG hSP hReset hRows hFirst hInitial hj hBand hAjLower hAjUpper hBad

example (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat)  :
    Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationActual.SameRetainedYExitClassification t L W U V R M e g b x z y ↔
    (∀ (w : Nat → Nat) (K : Nat) (v : Nat → Nat) (J m j k : Nat),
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
          (columnSum z R) (columnSum y M) (columnSum x V) K m j r) := Iff.rfl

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
    (hp : RetainedIncomingPorts U V R M b x z y)  :    ((((OriginalEarlierHigh t L W U V R M e g b x z y ∧
      SameRetainedZeroThirdExclusion t L W U V R M e g b x z y) ∧
      SameRetainedZeroThirdAncestry t R z) ∧
      SameRetainedZeroThirdFirstReset t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdSourceResidual t L W U V R M e g b x z y) ∧
    SameRetainedYExitClassification t L W U V R M e g b x z y := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationActual.same_supplied_y_exit_classification t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore.UpperEdge
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore.same_upper_edge
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore.Y01Shape
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore.invariant_y01_shape
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore.HighExitFamilies
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore.upper_high_exit_families
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore.Y14CoefficientRows
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore.families_at_fourteen
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore.matched_source_image
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore.y14_source_values
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore.zero_back_predecessor
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore.nine_predecessor_low_image_requires_source_high
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore.families_previous
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore.families_large_z
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore.first_exit_large_z_after_four
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore.y14_even_rows
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore.ClassifiedExit
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore.first_y_high_source_classification
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationActual.SameRetainedYExitClassification
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationActual.same_supplied_y_exit_classification

end YExitClassificationCombinedFull
