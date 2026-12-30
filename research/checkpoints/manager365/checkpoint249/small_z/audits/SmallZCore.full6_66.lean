import P196.Direct196Nongrowth.KFourUnitFourZeroThirdSmallZSourceCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourGenuinePrefixCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceResidualCore
open Direct196Nongrowth.KFourUnitFourZeroThirdYExitClassificationCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceReignitionCore

open Direct196Nongrowth.KFourUnitFourZeroThirdSmallZSourceCore

set_option autoImplicit false
set_option Elab.async false

example (s p low nextCarry back : Nat) :
    Direct196Nongrowth.KFourUnitFourZeroThirdSmallZSourceCore.SmallEvenPredecessorRows s p low nextCarry back ↔
      ((p = 0 ∧ s = 9 ∧ low = 1 ∧ nextCarry = 1 ∧ back = 1) ∨
  (p = 2 ∧ s = 0 ∧ low = 1 ∧ nextCarry = 0 ∧ back = 0) ∨
  (p = 2 ∧ s = 10 ∧ low = 1 ∧ nextCarry = 1 ∧ back = 1)) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSmallZSourceCore.SmallEvenPredecessorRows

example
    (S P : Nat → Nat) (K i : Nat)
    (h : LowImagePorts S P K i)
    (hInner : backCarry S K (i + 1) = 1)
    (hSmall : P i = 0 ∨ P i = 2) :
    carry S i = 1 ∧
      SmallEvenPredecessorRows (S i) (P i) (carry S i)
        (carry S (i + 1)) (backCarry S K i) := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSmallZSourceCore.low_image_small_even_inner_one S P K i h hInner hSmall

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSmallZSourceCore.low_image_small_even_inner_one

example
    (S P Q Z Y A : Nat → Nat) (K m j r : Nat)
    (hClass : ClassifiedExit S P Q Z Y A K m j r)
    (hSmall : Z r ≤ 7) : P (r - 1) = 0 ∨ P (r - 1) = 2 := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSmallZSourceCore.small_z_previous_image S P Q Z Y A K m j r hClass hSmall

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSmallZSourceCore.small_z_previous_image

example
    (S P Q Z Y A : Nat → Nat) (K m j r : Nat) :
    Direct196Nongrowth.KFourUnitFourZeroThirdSmallZSourceCore.SmallZHighSourceRefinement S P Q Z Y A K m j r ↔
      (ClassifiedExit S P Q Z Y A K m j r ∧ Z r ≤ 7 ∧ 10 ≤ S r ∧
  carry S (r - 1) = 1 ∧ backCarry S K r = 1 ∧
  SmallEvenPredecessorRows (S (r - 1)) (P (r - 1))
    (carry S (r - 1)) (carry S r) (backCarry S K (r - 1)) ∧
  ∃ q, FirstSourceReignition S P K r q ∧
    ((r = 4 ∧ q = 4) ∨ (6 ≤ r ∧ q + 2 ≤ r))) := by
  exact Iff.rfl

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSmallZSourceCore.SmallZHighSourceRefinement

example
    (S P Q Z Y A : Nat → Nat) (K m j r : Nat)
    (hS : Admissible K S) (hNG : carry S K = 0)
    (hSP : ∀ i, i < K → nextColumns S K i = P i)
    (hReset : carry S 4 = 0) (hThird : S 3 ≤ 4)
    (hFirst : FirstHighCut P K 3 m)
    (hClass : ClassifiedExit S P Q Z Y A K m j r)
    (hSmall : Z r ≤ 7) (hHigh : 10 ≤ S r) :
    SmallZHighSourceRefinement S P Q Z Y A K m j r := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSmallZSourceCore.small_z_high_source_refinement S P Q Z Y A K m j r hS hNG hSP hReset hThird hFirst hClass hSmall hHigh

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSmallZSourceCore.small_z_high_source_refinement

example
    (S P Q Z Y A : Nat → Nat) (K m j r : Nat)
    (hRef : SmallZHighSourceRefinement S P Q Z Y A K m j r)
    (hY14 : Y r = 14) (hr4 : r = 4) :
    S 3 = 0 ∧ P 3 = 2 ∧ Z 4 = 7 ∧
      ((S 4 = 10 ∧ P 4 = 1 ∧ Q 4 = 3 ∧ backCarry S K 5 = 1) ∨
        (S 4 = 13 ∧ P 4 = 6 ∧ Q 4 = 12 ∧ backCarry S K 5 = 0)) := by
  exact Direct196Nongrowth.KFourUnitFourZeroThirdSmallZSourceCore.small_z_high_y14_at_four S P Q Z Y A K m j r hRef hY14 hr4

#print axioms Direct196Nongrowth.KFourUnitFourZeroThirdSmallZSourceCore.small_z_high_y14_at_four
