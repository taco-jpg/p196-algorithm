import P196.Direct196Nongrowth.KFourUnitFourZeroThirdSourceResidualCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceResidualCore

set_option autoImplicit false
set_option Elab.async false

example (S P : Nat → Nat) (K i : Nat) : Prop :=
  LowImagePorts S P K i

example
    (S P : Nat → Nat) (K i : Nat)
    (hS : Admissible K S) (hng : carry S K = 0)
    (hi : i < K) (hmap : nextColumns S K i = P i) (hSmall : P i ≤ 9) :
    LowImagePorts S P K i :=
  nongrowing_low_image_ports S P K i hS hng hi hmap hSmall

example
    (S P : Nat → Nat) (K i : Nat) (h : LowImagePorts S P K i) :
    (carry S (i + 1) ≠ backCarry S K i ↔ S i = 9 ∧ P i = 9) :=
  low_image_mixed_iff S P K i h

example
    (S P Q Z Y A : Nat → Nat) (K m i : Nat)
    (hS : Admissible K S) (hSng : carry S K = 0)
    (hSP : ∀ r, r < K → nextColumns S K r = P r)
    (hRows : FourStepRows P Q Z Y A K)
    (hFirst : FirstHighCut P K 3 m) (hi : i < m) :
    LowImagePorts S P K i ∧
      (carry S (i + 1) ≠ backCarry S K i →
        S i = 9 ∧ P i = 9 ∧
          ((backCarry P K i = 0 ∧ backCarry P K (i + 1) = 0 ∧ Q i = 18) ∨
            (backCarry P K i = 1 ∧ backCarry P K (i + 1) = 1 ∧ Q i = 9))) :=
  pre_minimum_source_image S P Q Z Y A K m i hS hSng hSP hRows hFirst hi

#print axioms LowImagePorts
#print axioms nongrowing_low_image_ports
#print axioms low_image_mixed_iff
#print axioms pre_minimum_source_image
