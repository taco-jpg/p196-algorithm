import P196.Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceCore
import P196.Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourZeroThirdAncestryCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceResidualCore
open Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSmallZSourceCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceCore
open Direct196Nongrowth.KFourUnitFourGenuinePrefixCore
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
open Direct196Nongrowth.KFourUnitFourZeroThirdAncestryActual
open Direct196Nongrowth.KFourUnitFourZeroThirdFirstResetCore
open Direct196Nongrowth.KFourUnitFourZeroThirdFirstResetActual
open Direct196Nongrowth.KFourUnitFourZeroThirdOrderReductionCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceResidualActual
open Direct196Nongrowth.KFourUnitFourZeroThirdBandExitCore
open Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationActual
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionActual
open Direct196Nongrowth.KFourUnitFourZeroThirdSmallZSourceActual
open Direct196Nongrowth.KFourUnitFourZeroThirdSmallZPulseCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSmallZPulseActual
open Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual

set_option autoImplicit false
set_option Elab.async false

-- Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceCore.SmallZeroInnerPredecessorRows; all 5 explicit inputs
example
    (p s low nextCarry back : Nat) :
    Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceCore.SmallZeroInnerPredecessorRows p s low nextCarry back ↔
    ((p = 0 ∧ s = 0 ∧ low = 0 ∧ nextCarry = 0 ∧ back = 0) ∨
  (p = 2 ∧ s = 1 ∧ low = 0 ∧ nextCarry = 0 ∧ back = 0) ∨
  (p = 0 ∧ s = 10 ∧ low = 0 ∧ nextCarry = 1 ∧ back = 1) ∨
  (p = 2 ∧ s = 11 ∧ low = 0 ∧ nextCarry = 1 ∧ back = 1)) := by
  exact Iff.rfl

-- Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceCore.low_image_small_even_inner_zero; all 7 explicit inputs
example
    (S P : Nat → Nat) (K i : Nat)
    (h : LowImagePorts S P K i)
    (hInner : backCarry S K (i + 1) = 0)
    (hSmall : P i = 0 ∨ P i = 2) :
    carry S i = 0 ∧
      SmallZeroInnerPredecessorRows (P i) (S i) (carry S i)
        (carry S (i + 1)) (backCarry S K i) := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceCore.low_image_small_even_inner_zero S P K i h hInner hSmall

-- Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceCore.SmallZLowSourceRefinement; all 10 explicit inputs
example
    (S P Q Z Y A : Nat → Nat) (K m j r : Nat) :
    Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceCore.SmallZLowSourceRefinement S P Q Z Y A K m j r ↔
    (ClassifiedExit S P Q Z Y A K m j r ∧
  Z r ≤ 7 ∧ S r ≤ 4 ∧
  backCarry S K r = 0 ∧ carry S (r + 1) = 0 ∧
  P r = 2 * S r + carry S r + backCarry S K (r + 1) ∧
  carry S (r - 1) = 0 ∧
  SmallZeroInnerPredecessorRows (P (r - 1)) (S (r - 1))
    (carry S (r - 1)) (carry S r) (backCarry S K (r - 1)) ∧
  r ≠ 4 ∧ (r = 3 ∨ 5 ≤ r) ∧
  (10 ≤ S (r - 1) →
    r = 3 ∨ ∃ q, FirstSourceReignition S P K r q ∧ q < r)) := by
  exact Iff.rfl

-- Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceCore.small_z_low_source_refinement; all 19 explicit inputs
example
    (S P Q Z Y A : Nat → Nat) (K m j r : Nat)
    (hS : Admissible K S) (hNG : carry S K = 0)
    (hSP : ∀ i, i < K → nextColumns S K i = P i)
    (hReset : carry S 4 = 0)
    (hStart : P 3 = 2 * S 3 + 1 + backCarry S K 4)
    (hFirst : FirstHighCut P K 3 m)
    (hClass : ClassifiedExit S P Q Z Y A K m j r)
    (hSmall : Z r ≤ 7) (hLowSource : S r ≤ 4) :
    SmallZLowSourceRefinement S P Q Z Y A K m j r := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceCore.small_z_low_source_refinement S P Q Z Y A K m j r hS hNG hSP hReset hStart hFirst hClass hSmall hLowSource

-- Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceCore.small_z_low_source_ancestral_boundary; all 13 explicit inputs
example
    (S P Q Z Y A v : Nat → Nat) (K m j r : Nat)
    (hRef : SmallZLowSourceRefinement S P Q Z Y A K m j r)
    (hPorts : SixNineZeroPorts S v K) :
    (r = 3 →
      P 2 = 0 ∧ S 2 = 10 ∧ carry S 2 = 0 ∧ carry S 3 = 1 ∧
        backCarry S K 2 = 1) ∧
    (S (r - 1) = 11 →
      5 ≤ r ∧ ∃ q, FirstSourceReignition S P K r q ∧ q < r) := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceCore.small_z_low_source_ancestral_boundary S P Q Z Y A v K m j r hRef hPorts

-- Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceCore.SmallZLowSourcePulseRefinement; full explicit arguments: 10
example
    (S P Q Z Y A : Nat → Nat) (K m j r : Nat) :
    Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceCore.SmallZLowSourcePulseRefinement S P Q Z Y A K m j r ↔
    (SmallZLowSourceRefinement S P Q Z Y A K m j r ∧
  ∀ q, FirstSourceReignition S P K r q → q < r →
    ReignitionRefinement S P Q Z Y A K m j r q ∧
    SourcePulseAlternative S P K r q ∧
    (S (r - 1) = 11 → q + 2 ≤ r)) := by
  exact Iff.rfl

-- Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceCore.small_z_low_source_pulse_refinement; full explicit arguments: 22
example
    (S P Q Z Y A : Nat → Nat) (K m j r : Nat)
    (hS : Admissible K S) (hNG : carry S K = 0)
    (hSP : ∀ i, i < K → nextColumns S K i = P i)
    (hReset : carry S 4 = 0)
    (hStart : P 3 = 2 * S 3 + 1 + backCarry S K 4)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hInitial : PrefixInitial P Q Z Y K 3)
    (hBand : ∀ i, 3 ≤ i → i < j → A i = 9)
    (hClass : ClassifiedExit S P Q Z Y A K m j r)
    (hSmall : Z r ≤ 7) (hLowSource : S r ≤ 4) :
    SmallZLowSourcePulseRefinement S P Q Z Y A K m j r := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceCore.small_z_low_source_pulse_refinement S P Q Z Y A K m j r hS hNG hSP hReset hStart hRows hFirst hInitial hBand hClass hSmall hLowSource

-- Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceCore.small_z_low_three_near_departure; all 15 explicit inputs
example
    (S P Q Z Y A v : Nat → Nat) (K m j : Nat)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hRef : SmallZLowSourceRefinement S P Q Z Y A K m j 3)
    (hPorts : SixNineZeroPorts S v K)
    (hBand : ∀ i, 3 ≤ i → i < j → A i = 9) :
    j = 3 ∨ j = 4 := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceCore.small_z_low_three_near_departure S P Q Z Y A v K m j hRows hFirst hRef hPorts hBand

-- Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceCore.SmallZLowThreeFourRows; all 8 explicit inputs
example
    (S P Q Z Y A : Nat → Nat) (K m : Nat) :
    Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceCore.SmallZLowThreeFourRows S P Q Z Y A K m ↔
    (S 3 = 1 ∧ P 3 = 3 ∧ Q 3 = 6 ∧ Z 3 = 6 ∧ Y 3 = 14 ∧ A 3 = 9 ∧
  carry S 4 = 0 ∧ backCarry S K 4 = 0 ∧ carry S 5 = 0 ∧
  backCarry P K 4 = 0 ∧ carry P 5 = 0 ∧ carry Q 4 = 0 ∧
  carry Z 4 = 0 ∧ backCarry Z (K + 1) 4 = 1 ∧ carry Z 5 = 1 ∧
  carry Y 4 = 1 ∧ backCarry Y (K + 1) 4 = 1 ∧ carry Y 5 = 1 ∧
  ((S 4 = 2 ∧ P 4 = 4 ∧ Q 4 = 9 ∧ Z 4 = 15 ∧ Y 4 = 11 ∧ A 4 = 4 ∧
      backCarry S K 5 = 0 ∧ backCarry P K 5 = 1 ∧
      carry Q 5 = 0 ∧ backCarry Q K 5 = 0 ∧
      backCarry Z (K + 1) 5 = 1 ∧ backCarry Y (K + 1) 5 = 1) ∨
    (S 4 = 4 ∧ P 4 = 9 ∧ Q 4 = 18 ∧ Z 4 = 15 ∧ Y 4 = 11 ∧ A 4 = 4 ∧
      backCarry S K 5 = 1 ∧ backCarry P K 5 = 0 ∧
      carry Q 5 = 1 ∧ backCarry Q K 5 ≤ 1 ∧
      backCarry Z (K + 1) 5 = 1 ∧ backCarry Y (K + 1) 5 = 1 ∧ 6 ≤ m) ∨
    (S 4 = 2 ∧ P 4 = 4 ∧ Q 4 = 9 ∧ Z 4 = 16 ∧ Y 4 = 12 ∧
      A 4 = 5 + backCarry Y (K + 1) 5 ∧
      backCarry S K 5 = 0 ∧ backCarry P K 5 = 1 ∧
      carry Q 5 = 0 ∧ backCarry Q K 5 = 1 ∧
      backCarry Z (K + 1) 5 = 0 ∧ backCarry Y (K + 1) 5 ≤ 1))) := by
  exact Iff.rfl

-- Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceCore.small_z_low_three_last_predecessor; all 19 explicit inputs
example
    (S P Q Z Y A v : Nat → Nat) (K m : Nat)
    (hS : Admissible K S) (hNG : carry S K = 0)
    (hSP : ∀ i, i < K → nextColumns S K i = P i)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hRef : SmallZLowSourceRefinement S P Q Z Y A K m 4 3)
    (hPorts : SixNineZeroPorts S v K)
    (hBad : 4 < m) (hALower : 4 ≤ A 4) (hAUpper : A 4 ≤ 8) :
    SmallZLowThreeFourRows S P Q Z Y A K m := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceCore.small_z_low_three_last_predecessor S P Q Z Y A v K m hS hNG hSP hRows hFirst hRef hPorts hBad hALower hAUpper

-- Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceCore.small_z_low_three_fifth_column; all 14 explicit inputs
example
    (S P Q Z Y A : Nat → Nat) (K m : Nat)
    (hS : Admissible K S) (hNG : carry S K = 0)
    (hSP : ∀ i, i < K → nextColumns S K i = P i)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hFrame : SmallZLowThreeFourRows S P Q Z Y A K m) :
    5 ≤ m ∧
    (m = 5 →
      10 ≤ P 5 ∧ carry P 6 = 1 ∧ backCarry P K 5 = 1 ∧
      Q 5 = 2 * (P 5 - 10) + backCarry P K 6 ∧
      (K = 11 → P 5 % 2 = 0 ∧ backCarry P K 6 = 0)) ∧
    (5 < m →
      (Q 4 = 9 →
        S 5 = 4 ∧ P 5 = 9 ∧ Q 5 = 9 ∧
        carry S 6 = 0 ∧ backCarry S K 6 = 1 ∧
        carry P 6 = 0 ∧ backCarry P K 6 = 1 ∧
        carry Q 6 = 0 ∧ carry Z 6 = 1 ∧ carry Y 6 = 1 ∧
        ((Z 4 = 15 ∧ Z 5 = 18 ∧
            Y 5 = 17 + backCarry Z (K + 1) 6 ∧
            A 5 = 15 + 2 * backCarry Z (K + 1) 6 +
              backCarry Y (K + 1) 6 ∧
            backCarry Q K 6 = 0 ∧
            backCarry Z (K + 1) 6 ≤ 1 ∧ backCarry Y (K + 1) 6 ≤ 1) ∨
          (Z 4 = 16 ∧ Z 5 = 9 ∧ Y 5 = 9 ∧
            backCarry Q K 6 = 1 ∧ backCarry Z (K + 1) 6 = 0 ∧
            backCarry Y (K + 1) 6 = backCarry Y (K + 1) 5 ∧
            ((A 4 = 5 ∧ A 5 = 9) ∨ (A 4 = 6 ∧ A 5 = 0))))) ∧
      (Q 4 = 18 →
        LowImagePorts S P K 5 ∧ carry S 5 = 0 ∧ backCarry S K 5 = 1 ∧
        (S 5 = 9 ∨ (10 ≤ S 5 ∧ S 5 ≤ 14)))) := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceCore.small_z_low_three_fifth_column S P Q Z Y A K m hS hNG hSP hRows hFirst hFrame

-- Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceCore.small_z_low_three_retained_departure_cases; all 26 explicit inputs
example
    (S P Q Z Y A B G E : Nat → Nat) (K m V U : Nat)
    (hS : Admissible K S) (hNG : carry S K = 0)
    (hSP : ∀ i, i < K → nextColumns S K i = P i)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hFrame : SmallZLowThreeFourRows S P Q Z Y A K m)
    (hB : Admissible U B)
    (hBalance : E 4 + 9 = 2 * A 4 + backCarry B U 5)
    (hZero : E 4 = 0 →
      Direct196Nongrowth.KFourUnitFourCoupledExitCore.ZeroNext A B G E V U 4)
    (hOne : E 4 = 1 →
      Direct196Nongrowth.KFourUnitFourSmallCouplingCore.OneFollowing A B G E V U 4)
    (hTwo : E 4 = 2 →
      Direct196Nongrowth.KFourUnitFourSmallCouplingCore.TwoFollowing A B G E V U 4)
    (hThree : E 4 = 3 →
      Direct196Nongrowth.KFourUnitFourSmallCouplingCore.ThreeFollowing A B G E V U 4)
    (hFour : E 4 = 4 →
      Direct196Nongrowth.KFourUnitFourCoupledExitCore.FourLowerNext A B G E V U 4) :
    5 < m →
      (Q 4 = 18 ∧ Z 4 = 15 ∧ A 4 = 4 ∧ E 4 = 0 ∧
        Direct196Nongrowth.KFourUnitFourCoupledExitCore.ZeroNext A B G E V U 4) ∨
      (Q 4 = 9 ∧ Z 4 = 16 ∧ A 4 = 5 ∧ A 5 = 9 ∧ E 4 = 2 ∧
        Direct196Nongrowth.KFourUnitFourSmallCouplingCore.TwoFollowing A B G E V U 4 ∧
        B 5 = 15 ∧
        Direct196Nongrowth.KFourUnitFourSmallCouplingCore.NineIncomingWrap A V 4) ∨
      (Q 4 = 9 ∧ Z 4 = 16 ∧ A 4 = 6 ∧ A 5 = 0 ∧ E 4 = 3 ∧
        Direct196Nongrowth.KFourUnitFourSmallCouplingCore.ThreeFollowing A B G E V U 4 ∧
        B 5 = 6) := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceCore.small_z_low_three_retained_departure_cases S P Q Z Y A B G E K m V U hS hNG hSP hRows hFirst hFrame hB hBalance hZero hOne hTwo hThree hFour

example
    (S P Q Z Y A B G E : Nat → Nat) (K m V U : Nat)
    (hS : Admissible K S) (hNG : carry S K = 0)
    (hSP : ∀ i, i < K → nextColumns S K i = P i)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hFrame : SmallZLowThreeFourRows S P Q Z Y A K m)
    (hB : Admissible U B)
    (hBalance : E 4 + 9 = 2 * A 4 + backCarry B U 5)
    (hOne : E 4 = 1 →
      Direct196Nongrowth.KFourUnitFourSmallCouplingCore.OneFollowing A B G E V U 4)
    (hTwo : E 4 = 2 →
      Direct196Nongrowth.KFourUnitFourSmallCouplingCore.TwoFollowing A B G E V U 4) :
    m = 5 → 12 ≤ K := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceCore.small_z_low_three_first_high_not_centre S P Q Z Y A B G E K m V U hS hNG hSP hRows hFirst hFrame hB hBalance hOne hTwo

example (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) :
    Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.SameRetainedSmallZR3Centre t L W U V R M e g b x z y ↔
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
          (columnSum z R) (columnSum y M) (columnSum x V) K m j r ∧
          (16 ≤ columnSum z R r →
            ∃ q, ReignitionRefinement (columnSum u J) (columnSum v J)
              (columnSum w K) (columnSum z R) (columnSum y M)
              (columnSum x V) K m j r q) ∧
          (columnSum z R r ≤ 7 → 10 ≤ columnSum u J r →
            SmallZPulseRefinement (columnSum u J) (columnSum v J)
              (columnSum w K) (columnSum z R) (columnSum y M)
              (columnSum x V) K m j r) ∧
          (columnSum z R r ≤ 7 → columnSum u J r ≤ 4 →
            SmallZLowSourcePulseRefinement (columnSum u J) (columnSum v J)
              (columnSum w K) (columnSum z R) (columnSum y M)
              (columnSum x V) K m j r ∧
            (r = 3 →
              columnSum v J 2 = 0 ∧ columnSum u J 2 = 10 ∧
              carry (columnSum u J) 2 = 0 ∧ carry (columnSum u J) 3 = 1 ∧
              backCarry (columnSum u J) K 2 = 1) ∧
            (columnSum u J (r - 1) = 11 →
              6 ≤ r ∧ ∃ q,
                FirstSourceReignition (columnSum u J) (columnSum v J) K r q ∧
                q < r ∧ q + 2 ≤ r ∧
                ReignitionRefinement (columnSum u J) (columnSum v J)
                  (columnSum w K) (columnSum z R) (columnSum y M)
                  (columnSum x V) K m j r q ∧
                SourcePulseAlternative (columnSum u J) (columnSum v J) K r q))
          ∧ (columnSum z R r ≤ 7 → columnSum u J r ≤ 4 → r = 3 →
            j = 3 ∨
              (j = 4 ∧
                SmallZLowThreeFourRows (columnSum u J) (columnSum v J)
                  (columnSum w K) (columnSum z R) (columnSum y M)
                  (columnSum x V) K m ∧
                (5 ≤ m ∧
    (m = 5 →
      10 ≤ (columnSum v J) 5 ∧ carry (columnSum v J) 6 = 1 ∧ backCarry (columnSum v J) K 5 = 1 ∧
      (columnSum w K) 5 = 2 * ((columnSum v J) 5 - 10) + backCarry (columnSum v J) K 6 ∧
      (K = 11 → (columnSum v J) 5 % 2 = 0 ∧ backCarry (columnSum v J) K 6 = 0)) ∧
    (5 < m →
      ((columnSum w K) 4 = 9 →
        (columnSum u J) 5 = 4 ∧ (columnSum v J) 5 = 9 ∧ (columnSum w K) 5 = 9 ∧
        carry (columnSum u J) 6 = 0 ∧ backCarry (columnSum u J) K 6 = 1 ∧
        carry (columnSum v J) 6 = 0 ∧ backCarry (columnSum v J) K 6 = 1 ∧
        carry (columnSum w K) 6 = 0 ∧ carry (columnSum z R) 6 = 1 ∧ carry (columnSum y M) 6 = 1 ∧
        (((columnSum z R) 4 = 15 ∧ (columnSum z R) 5 = 18 ∧
            (columnSum y M) 5 = 17 + backCarry (columnSum z R) (K + 1) 6 ∧
            (columnSum x V) 5 = 15 + 2 * backCarry (columnSum z R) (K + 1) 6 +
              backCarry (columnSum y M) (K + 1) 6 ∧
            backCarry (columnSum w K) K 6 = 0 ∧
            backCarry (columnSum z R) (K + 1) 6 ≤ 1 ∧ backCarry (columnSum y M) (K + 1) 6 ≤ 1) ∨
          ((columnSum z R) 4 = 16 ∧ (columnSum z R) 5 = 9 ∧ (columnSum y M) 5 = 9 ∧
            backCarry (columnSum w K) K 6 = 1 ∧ backCarry (columnSum z R) (K + 1) 6 = 0 ∧
            backCarry (columnSum y M) (K + 1) 6 = backCarry (columnSum y M) (K + 1) 5 ∧
            (((columnSum x V) 4 = 5 ∧ (columnSum x V) 5 = 9) ∨ ((columnSum x V) 4 = 6 ∧ (columnSum x V) 5 = 0))))) ∧
      ((columnSum w K) 4 = 18 →
        LowImagePorts (columnSum u J) (columnSum v J) K 5 ∧ carry (columnSum u J) 5 = 0 ∧ backCarry (columnSum u J) K 5 = 1 ∧
        ((columnSum u J) 5 = 9 ∨ (10 ≤ (columnSum u J) 5 ∧ (columnSum u J) 5 ≤ 14))))) ∧
                (5 < m →
      ((columnSum w K) 4 = 18 ∧ (columnSum z R) 4 = 15 ∧ (columnSum x V) 4 = 4 ∧ (columnSum e L) 4 = 0 ∧
        Direct196Nongrowth.KFourUnitFourCoupledExitCore.ZeroNext (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L) V U 4) ∨
      ((columnSum w K) 4 = 9 ∧ (columnSum z R) 4 = 16 ∧ (columnSum x V) 4 = 5 ∧ (columnSum x V) 5 = 9 ∧ (columnSum e L) 4 = 2 ∧
        Direct196Nongrowth.KFourUnitFourSmallCouplingCore.TwoFollowing (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L) V U 4 ∧
        (columnSum b U) 5 = 15 ∧
        Direct196Nongrowth.KFourUnitFourSmallCouplingCore.NineIncomingWrap (columnSum x V) V 4) ∨
      ((columnSum w K) 4 = 9 ∧ (columnSum z R) 4 = 16 ∧ (columnSum x V) 4 = 6 ∧ (columnSum x V) 5 = 0 ∧ (columnSum e L) 4 = 3 ∧
        Direct196Nongrowth.KFourUnitFourSmallCouplingCore.ThreeFollowing (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L) V U 4 ∧
        (columnSum b U) 5 = 6))))
          ∧ (columnSum z R r ≤ 7 → columnSum u J r ≤ 4 →
            r = 3 → j = 4 → m = 5 → 12 ≤ K)) := by
  exact Iff.rfl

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
    (
    ((
    (
    ((((((OriginalEarlierHigh t L W U V R M e g b x z y ∧
      SameRetainedZeroThirdExclusion t L W U V R M e g b x z y) ∧
      SameRetainedZeroThirdAncestry t R z) ∧
      SameRetainedZeroThirdFirstReset t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdSourceResidual t L W U V R M e g b x z y) ∧
    SameRetainedYExitClassification t L W U V R M e g b x z y) ∧
    SameRetainedSourceReignition t L W U V R M e g b x z y) ∧
    SameRetainedSmallZSource t L W U V R M e g b x z y
    ) ∧
    SameRetainedSmallZPulse t L W U V R M e g b x z y
    ) ∧
    SameRetainedSmallZLowPulse t L W U V R M e g b x z y) ∧
    SameRetainedSmallZR3Boundary t L W U V R M e g b x z y 
    ) ∧
    SameRetainedSmallZR3Centre t L W U V R M e g b x z y := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.same_supplied_small_z_low_r3_centre t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp

example
    (S P Q Z Y A B G E : Nat → Nat) (K m V U : Nat)
    (hS : Admissible K S) (hNG : carry S K = 0)
    (hSP : ∀ i, i < K → nextColumns S K i = P i)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hFrame : SmallZLowThreeFourRows S P Q Z Y A K m)
    (hNext : Direct196Nongrowth.KFourUnitFourCoupledExitCore.ZeroNext A B G E V U 4) :
    m = 5 →
      13 ≤ K ∧ S 5 = 6 ∧ P 5 = 13 ∧ Q 5 = 7 ∧ Z 5 = 16 ∧
      Y 5 = 14 ∧ A 5 = 9 ∧
      carry S 6 = 0 ∧ backCarry S K 6 = 1 ∧
      carry P 6 = 1 ∧ backCarry P K 6 = 1 ∧
      carry Q 6 = 0 ∧ backCarry Q K 6 ≤ 1 ∧
      carry Z 6 = 1 ∧ backCarry Z (K + 1) 6 = 1 ∧
      carry Y 6 = 1 ∧ backCarry Y (K + 1) 6 = 0 := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceCore.small_z_low_three_zero_first_high S P Q Z Y A B G E K m V U hS hNG hSP hRows hFirst hFrame hNext

example
    (S P Q Z Y A B G E : Nat → Nat) (K m V U k : Nat)
    (hS : Admissible K S) (hNG : carry S K = 0)
    (hSP : ∀ i, i < K → nextColumns S K i = P i)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m)
    (hFrame : SmallZLowThreeFourRows S P Q Z Y A K m)
    (hC : Direct196Nongrowth.KFourUnitFourCoupledExitCore.CoupledRows A B G E V U)
    (hVK : V = K + 1)
    (hD : Direct196Nongrowth.KFourUnitFourCoupledExitCore.RetainedDeparture A B G E V U 4)
    (hZero : E 4 = 0 →
      Direct196Nongrowth.KFourUnitFourCoupledExitCore.ZeroNext A B G E V U 4)
    (hOne : E 4 = 1 →
      Direct196Nongrowth.KFourUnitFourSmallCouplingCore.OneFollowing A B G E V U 4)
    (hTwo : E 4 = 2 →
      Direct196Nongrowth.KFourUnitFourSmallCouplingCore.TwoFollowing A B G E V U 4)
    (hThree : E 4 = 3 →
      Direct196Nongrowth.KFourUnitFourSmallCouplingCore.ThreeFollowing A B G E V U 4)
    (hFour : E 4 = 4 →
      Direct196Nongrowth.KFourUnitFourCoupledExitCore.FourLowerNext A B G E V U 4)
    (hk : 5 ≤ k) (hkHalf : 2 * k < U + 1) (hHigh : 10 ≤ E k) :
    m = 5 → 13 ≤ K := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceCore.small_z_low_three_first_high_centre_room S P Q Z Y A B G E K m V U k hS hNG hSP hRows hFirst hFrame hC hVK hD hZero hOne hTwo hThree hFour hk hkHalf hHigh

example (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) :
    Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.SameRetainedSmallZR3CentreRoom t L W U V R M e g b x z y ↔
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
          (columnSum z R) (columnSum y M) (columnSum x V) K m j r ∧
          (16 ≤ columnSum z R r →
            ∃ q, ReignitionRefinement (columnSum u J) (columnSum v J)
              (columnSum w K) (columnSum z R) (columnSum y M)
              (columnSum x V) K m j r q) ∧
          (columnSum z R r ≤ 7 → 10 ≤ columnSum u J r →
            SmallZPulseRefinement (columnSum u J) (columnSum v J)
              (columnSum w K) (columnSum z R) (columnSum y M)
              (columnSum x V) K m j r) ∧
          (columnSum z R r ≤ 7 → columnSum u J r ≤ 4 →
            SmallZLowSourcePulseRefinement (columnSum u J) (columnSum v J)
              (columnSum w K) (columnSum z R) (columnSum y M)
              (columnSum x V) K m j r ∧
            (r = 3 →
              columnSum v J 2 = 0 ∧ columnSum u J 2 = 10 ∧
              carry (columnSum u J) 2 = 0 ∧ carry (columnSum u J) 3 = 1 ∧
              backCarry (columnSum u J) K 2 = 1) ∧
            (columnSum u J (r - 1) = 11 →
              6 ≤ r ∧ ∃ q,
                FirstSourceReignition (columnSum u J) (columnSum v J) K r q ∧
                q < r ∧ q + 2 ≤ r ∧
                ReignitionRefinement (columnSum u J) (columnSum v J)
                  (columnSum w K) (columnSum z R) (columnSum y M)
                  (columnSum x V) K m j r q ∧
                SourcePulseAlternative (columnSum u J) (columnSum v J) K r q))
          ∧ (columnSum z R r ≤ 7 → columnSum u J r ≤ 4 → r = 3 →
            j = 3 ∨
              (j = 4 ∧
                SmallZLowThreeFourRows (columnSum u J) (columnSum v J)
                  (columnSum w K) (columnSum z R) (columnSum y M)
                  (columnSum x V) K m ∧
                (5 ≤ m ∧
    (m = 5 →
      10 ≤ (columnSum v J) 5 ∧ carry (columnSum v J) 6 = 1 ∧ backCarry (columnSum v J) K 5 = 1 ∧
      (columnSum w K) 5 = 2 * ((columnSum v J) 5 - 10) + backCarry (columnSum v J) K 6 ∧
      (K = 11 → (columnSum v J) 5 % 2 = 0 ∧ backCarry (columnSum v J) K 6 = 0)) ∧
    (5 < m →
      ((columnSum w K) 4 = 9 →
        (columnSum u J) 5 = 4 ∧ (columnSum v J) 5 = 9 ∧ (columnSum w K) 5 = 9 ∧
        carry (columnSum u J) 6 = 0 ∧ backCarry (columnSum u J) K 6 = 1 ∧
        carry (columnSum v J) 6 = 0 ∧ backCarry (columnSum v J) K 6 = 1 ∧
        carry (columnSum w K) 6 = 0 ∧ carry (columnSum z R) 6 = 1 ∧ carry (columnSum y M) 6 = 1 ∧
        (((columnSum z R) 4 = 15 ∧ (columnSum z R) 5 = 18 ∧
            (columnSum y M) 5 = 17 + backCarry (columnSum z R) (K + 1) 6 ∧
            (columnSum x V) 5 = 15 + 2 * backCarry (columnSum z R) (K + 1) 6 +
              backCarry (columnSum y M) (K + 1) 6 ∧
            backCarry (columnSum w K) K 6 = 0 ∧
            backCarry (columnSum z R) (K + 1) 6 ≤ 1 ∧ backCarry (columnSum y M) (K + 1) 6 ≤ 1) ∨
          ((columnSum z R) 4 = 16 ∧ (columnSum z R) 5 = 9 ∧ (columnSum y M) 5 = 9 ∧
            backCarry (columnSum w K) K 6 = 1 ∧ backCarry (columnSum z R) (K + 1) 6 = 0 ∧
            backCarry (columnSum y M) (K + 1) 6 = backCarry (columnSum y M) (K + 1) 5 ∧
            (((columnSum x V) 4 = 5 ∧ (columnSum x V) 5 = 9) ∨ ((columnSum x V) 4 = 6 ∧ (columnSum x V) 5 = 0))))) ∧
      ((columnSum w K) 4 = 18 →
        LowImagePorts (columnSum u J) (columnSum v J) K 5 ∧ carry (columnSum u J) 5 = 0 ∧ backCarry (columnSum u J) K 5 = 1 ∧
        ((columnSum u J) 5 = 9 ∨ (10 ≤ (columnSum u J) 5 ∧ (columnSum u J) 5 ≤ 14))))) ∧
                (5 < m →
      ((columnSum w K) 4 = 18 ∧ (columnSum z R) 4 = 15 ∧ (columnSum x V) 4 = 4 ∧ (columnSum e L) 4 = 0 ∧
        Direct196Nongrowth.KFourUnitFourCoupledExitCore.ZeroNext (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L) V U 4) ∨
      ((columnSum w K) 4 = 9 ∧ (columnSum z R) 4 = 16 ∧ (columnSum x V) 4 = 5 ∧ (columnSum x V) 5 = 9 ∧ (columnSum e L) 4 = 2 ∧
        Direct196Nongrowth.KFourUnitFourSmallCouplingCore.TwoFollowing (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L) V U 4 ∧
        (columnSum b U) 5 = 15 ∧
        Direct196Nongrowth.KFourUnitFourSmallCouplingCore.NineIncomingWrap (columnSum x V) V 4) ∨
      ((columnSum w K) 4 = 9 ∧ (columnSum z R) 4 = 16 ∧ (columnSum x V) 4 = 6 ∧ (columnSum x V) 5 = 0 ∧ (columnSum e L) 4 = 3 ∧
        Direct196Nongrowth.KFourUnitFourSmallCouplingCore.ThreeFollowing (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L) V U 4 ∧
        (columnSum b U) 5 = 6))))
          ∧ (columnSum z R r ≤ 7 → columnSum u J r ≤ 4 →
            r = 3 → j = 4 → m = 5 → 12 ≤ K)
          ∧ (columnSum z R r ≤ 7 → columnSum u J r ≤ 4 →
            r = 3 → j = 4 → m = 5 →
              13 ≤ K ∧
              (columnSum x V 4 = 4 →
                columnSum e L 4 = 0 ∧ columnSum e L 5 = 0 ∧
                ZeroNext (columnSum x V) (columnSum b U) (columnSum g W)
                  (columnSum e L) V U 4 ∧
                (13 ≤ K ∧ (columnSum u J) 5 = 6 ∧ (columnSum v J) 5 = 13 ∧ (columnSum w K) 5 = 7 ∧ (columnSum z R) 5 = 16 ∧
      (columnSum y M) 5 = 14 ∧ (columnSum x V) 5 = 9 ∧
      carry (columnSum u J) 6 = 0 ∧ backCarry (columnSum u J) K 6 = 1 ∧
      carry (columnSum v J) 6 = 1 ∧ backCarry (columnSum v J) K 6 = 1 ∧
      carry (columnSum w K) 6 = 0 ∧ backCarry (columnSum w K) K 6 ≤ 1 ∧
      carry (columnSum z R) 6 = 1 ∧ backCarry (columnSum z R) (K + 1) 6 = 1 ∧
      carry (columnSum y M) 6 = 1 ∧ backCarry (columnSum y M) (K + 1) 6 = 0)))) := by
  exact Iff.rfl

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
    (
    (
    ((
    (
    ((((((OriginalEarlierHigh t L W U V R M e g b x z y ∧
      SameRetainedZeroThirdExclusion t L W U V R M e g b x z y) ∧
      SameRetainedZeroThirdAncestry t R z) ∧
      SameRetainedZeroThirdFirstReset t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdSourceResidual t L W U V R M e g b x z y) ∧
    SameRetainedYExitClassification t L W U V R M e g b x z y) ∧
    SameRetainedSourceReignition t L W U V R M e g b x z y) ∧
    SameRetainedSmallZSource t L W U V R M e g b x z y
    ) ∧
    SameRetainedSmallZPulse t L W U V R M e g b x z y
    ) ∧
    SameRetainedSmallZLowPulse t L W U V R M e g b x z y) ∧
    SameRetainedSmallZR3Boundary t L W U V R M e g b x z y 
    ) ∧
    SameRetainedSmallZR3Centre t L W U V R M e g b x z y 
    ) ∧
    SameRetainedSmallZR3CentreRoom t L W U V R M e g b x z y := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.same_supplied_small_z_low_r3_centre_room t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceCore.SmallZeroInnerPredecessorRows
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceCore.low_image_small_even_inner_zero
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceCore.SmallZLowSourceRefinement
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceCore.small_z_low_source_refinement
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceCore.small_z_low_source_ancestral_boundary
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceCore.SmallZLowSourcePulseRefinement
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceCore.small_z_low_source_pulse_refinement
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceCore.small_z_low_three_near_departure
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceCore.SmallZLowThreeFourRows
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceCore.small_z_low_three_last_predecessor
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceCore.small_z_low_three_fifth_column
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceCore.small_z_low_three_retained_departure_cases

-- Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.SameRetainedSmallZLowPulse; full explicit arguments: 13
example (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) :
    Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.SameRetainedSmallZLowPulse t L W U V R M e g b x z y ↔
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
          (columnSum z R) (columnSum y M) (columnSum x V) K m j r ∧
          (16 ≤ columnSum z R r →
            ∃ q, ReignitionRefinement (columnSum u J) (columnSum v J)
              (columnSum w K) (columnSum z R) (columnSum y M)
              (columnSum x V) K m j r q) ∧
          (columnSum z R r ≤ 7 → 10 ≤ columnSum u J r →
            SmallZPulseRefinement (columnSum u J) (columnSum v J)
              (columnSum w K) (columnSum z R) (columnSum y M)
              (columnSum x V) K m j r) ∧
          (columnSum z R r ≤ 7 → columnSum u J r ≤ 4 →
            SmallZLowSourcePulseRefinement (columnSum u J) (columnSum v J)
              (columnSum w K) (columnSum z R) (columnSum y M)
              (columnSum x V) K m j r ∧
            (r = 3 →
              columnSum v J 2 = 0 ∧ columnSum u J 2 = 10 ∧
              carry (columnSum u J) 2 = 0 ∧ carry (columnSum u J) 3 = 1 ∧
              backCarry (columnSum u J) K 2 = 1) ∧
            (columnSum u J (r - 1) = 11 →
              6 ≤ r ∧ ∃ q,
                FirstSourceReignition (columnSum u J) (columnSum v J) K r q ∧
                q < r ∧ q + 2 ≤ r ∧
                ReignitionRefinement (columnSum u J) (columnSum v J)
                  (columnSum w K) (columnSum z R) (columnSum y M)
                  (columnSum x V) K m j r q ∧
                SourcePulseAlternative (columnSum u J) (columnSum v J) K r q))) := by
  exact Iff.rfl

-- Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.same_supplied_small_z_low_pulse; full explicit arguments: 29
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
    (
    (
    ((((((OriginalEarlierHigh t L W U V R M e g b x z y ∧
      SameRetainedZeroThirdExclusion t L W U V R M e g b x z y) ∧
      SameRetainedZeroThirdAncestry t R z) ∧
      SameRetainedZeroThirdFirstReset t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdSourceResidual t L W U V R M e g b x z y) ∧
    SameRetainedYExitClassification t L W U V R M e g b x z y) ∧
    SameRetainedSourceReignition t L W U V R M e g b x z y) ∧
    SameRetainedSmallZSource t L W U V R M e g b x z y
    ) ∧
    SameRetainedSmallZPulse t L W U V R M e g b x z y
    ) ∧
    SameRetainedSmallZLowPulse t L W U V R M e g b x z y := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.same_supplied_small_z_low_pulse t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp

-- Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.SameRetainedSmallZR3Boundary; all 13 explicit inputs
example (t L W U V R M : Nat)
    (e g b x z y : Nat → Nat) :
    Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.SameRetainedSmallZR3Boundary t L W U V R M e g b x z y ↔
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
          (columnSum z R) (columnSum y M) (columnSum x V) K m j r ∧
          (16 ≤ columnSum z R r →
            ∃ q, ReignitionRefinement (columnSum u J) (columnSum v J)
              (columnSum w K) (columnSum z R) (columnSum y M)
              (columnSum x V) K m j r q) ∧
          (columnSum z R r ≤ 7 → 10 ≤ columnSum u J r →
            SmallZPulseRefinement (columnSum u J) (columnSum v J)
              (columnSum w K) (columnSum z R) (columnSum y M)
              (columnSum x V) K m j r) ∧
          (columnSum z R r ≤ 7 → columnSum u J r ≤ 4 →
            SmallZLowSourcePulseRefinement (columnSum u J) (columnSum v J)
              (columnSum w K) (columnSum z R) (columnSum y M)
              (columnSum x V) K m j r ∧
            (r = 3 →
              columnSum v J 2 = 0 ∧ columnSum u J 2 = 10 ∧
              carry (columnSum u J) 2 = 0 ∧ carry (columnSum u J) 3 = 1 ∧
              backCarry (columnSum u J) K 2 = 1) ∧
            (columnSum u J (r - 1) = 11 →
              6 ≤ r ∧ ∃ q,
                FirstSourceReignition (columnSum u J) (columnSum v J) K r q ∧
                q < r ∧ q + 2 ≤ r ∧
                ReignitionRefinement (columnSum u J) (columnSum v J)
                  (columnSum w K) (columnSum z R) (columnSum y M)
                  (columnSum x V) K m j r q ∧
                SourcePulseAlternative (columnSum u J) (columnSum v J) K r q))
          ∧ (columnSum z R r ≤ 7 → columnSum u J r ≤ 4 → r = 3 →
            j = 3 ∨
              (j = 4 ∧
                SmallZLowThreeFourRows (columnSum u J) (columnSum v J)
                  (columnSum w K) (columnSum z R) (columnSum y M)
                  (columnSum x V) K m ∧
                (5 ≤ m ∧
    (m = 5 →
      10 ≤ (columnSum v J) 5 ∧ carry (columnSum v J) 6 = 1 ∧ backCarry (columnSum v J) K 5 = 1 ∧
      (columnSum w K) 5 = 2 * ((columnSum v J) 5 - 10) + backCarry (columnSum v J) K 6 ∧
      (K = 11 → (columnSum v J) 5 % 2 = 0 ∧ backCarry (columnSum v J) K 6 = 0)) ∧
    (5 < m →
      ((columnSum w K) 4 = 9 →
        (columnSum u J) 5 = 4 ∧ (columnSum v J) 5 = 9 ∧ (columnSum w K) 5 = 9 ∧
        carry (columnSum u J) 6 = 0 ∧ backCarry (columnSum u J) K 6 = 1 ∧
        carry (columnSum v J) 6 = 0 ∧ backCarry (columnSum v J) K 6 = 1 ∧
        carry (columnSum w K) 6 = 0 ∧ carry (columnSum z R) 6 = 1 ∧ carry (columnSum y M) 6 = 1 ∧
        (((columnSum z R) 4 = 15 ∧ (columnSum z R) 5 = 18 ∧
            (columnSum y M) 5 = 17 + backCarry (columnSum z R) (K + 1) 6 ∧
            (columnSum x V) 5 = 15 + 2 * backCarry (columnSum z R) (K + 1) 6 +
              backCarry (columnSum y M) (K + 1) 6 ∧
            backCarry (columnSum w K) K 6 = 0 ∧
            backCarry (columnSum z R) (K + 1) 6 ≤ 1 ∧ backCarry (columnSum y M) (K + 1) 6 ≤ 1) ∨
          ((columnSum z R) 4 = 16 ∧ (columnSum z R) 5 = 9 ∧ (columnSum y M) 5 = 9 ∧
            backCarry (columnSum w K) K 6 = 1 ∧ backCarry (columnSum z R) (K + 1) 6 = 0 ∧
            backCarry (columnSum y M) (K + 1) 6 = backCarry (columnSum y M) (K + 1) 5 ∧
            (((columnSum x V) 4 = 5 ∧ (columnSum x V) 5 = 9) ∨ ((columnSum x V) 4 = 6 ∧ (columnSum x V) 5 = 0))))) ∧
      ((columnSum w K) 4 = 18 →
        LowImagePorts (columnSum u J) (columnSum v J) K 5 ∧ carry (columnSum u J) 5 = 0 ∧ backCarry (columnSum u J) K 5 = 1 ∧
        ((columnSum u J) 5 = 9 ∨ (10 ≤ (columnSum u J) 5 ∧ (columnSum u J) 5 ≤ 14))))) ∧
                (5 < m →
      ((columnSum w K) 4 = 18 ∧ (columnSum z R) 4 = 15 ∧ (columnSum x V) 4 = 4 ∧ (columnSum e L) 4 = 0 ∧
        Direct196Nongrowth.KFourUnitFourCoupledExitCore.ZeroNext (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L) V U 4) ∨
      ((columnSum w K) 4 = 9 ∧ (columnSum z R) 4 = 16 ∧ (columnSum x V) 4 = 5 ∧ (columnSum x V) 5 = 9 ∧ (columnSum e L) 4 = 2 ∧
        Direct196Nongrowth.KFourUnitFourSmallCouplingCore.TwoFollowing (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L) V U 4 ∧
        (columnSum b U) 5 = 15 ∧
        Direct196Nongrowth.KFourUnitFourSmallCouplingCore.NineIncomingWrap (columnSum x V) V 4) ∨
      ((columnSum w K) 4 = 9 ∧ (columnSum z R) 4 = 16 ∧ (columnSum x V) 4 = 6 ∧ (columnSum x V) 5 = 0 ∧ (columnSum e L) 4 = 3 ∧
        Direct196Nongrowth.KFourUnitFourSmallCouplingCore.ThreeFollowing (columnSum x V) (columnSum b U) (columnSum g W) (columnSum e L) V U 4 ∧
        (columnSum b U) 5 = 6))))) := by
  exact Iff.rfl

-- Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.same_supplied_small_z_low_r3; all 29 explicit inputs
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
    ((
    (
    ((((((OriginalEarlierHigh t L W U V R M e g b x z y ∧
      SameRetainedZeroThirdExclusion t L W U V R M e g b x z y) ∧
      SameRetainedZeroThirdAncestry t R z) ∧
      SameRetainedZeroThirdFirstReset t L W U V R M e g b x z y) ∧
    SameRetainedZeroThirdSourceResidual t L W U V R M e g b x z y) ∧
    SameRetainedYExitClassification t L W U V R M e g b x z y) ∧
    SameRetainedSourceReignition t L W U V R M e g b x z y) ∧
    SameRetainedSmallZSource t L W U V R M e g b x z y
    ) ∧
    SameRetainedSmallZPulse t L W U V R M e g b x z y
    ) ∧
    SameRetainedSmallZLowPulse t L W U V R M e g b x z y) ∧
    SameRetainedSmallZR3Boundary t L W U V R M e g b x z y := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.same_supplied_small_z_low_r3 t L W U V R M d e g b x z y hF hb hwidth hcolumns hmodes hx hz hy hZY hYX hXB h0 h1 h2 hp

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.SameRetainedSmallZLowPulse
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.same_supplied_small_z_low_pulse
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.SameRetainedSmallZR3Boundary
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.same_supplied_small_z_low_r3

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceCore.small_z_low_three_first_high_not_centre
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.SameRetainedSmallZR3Centre
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.same_supplied_small_z_low_r3_centre

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceCore.small_z_low_three_zero_first_high
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceCore.small_z_low_three_first_high_centre_room
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.SameRetainedSmallZR3CentreRoom
#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceActual.same_supplied_small_z_low_r3_centre_room
