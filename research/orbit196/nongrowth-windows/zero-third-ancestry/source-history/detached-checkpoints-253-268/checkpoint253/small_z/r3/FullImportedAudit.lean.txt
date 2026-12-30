import P196.Direct196Nongrowth.KFourUnitFourZeroThirdSmallZLowSourceCore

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
