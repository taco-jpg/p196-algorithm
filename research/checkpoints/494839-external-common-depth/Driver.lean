import P196.OriginalMotifScalarCommonDepth
open DecimalDigits FoldedDecimal DecimalQuantitativeMass
open P196.OriginalMotifScalarBoundaryLift
open P196.OriginalMotifScalarCommonDepth
set_option autoImplicit false
#check (packed_closed_middle_carry :
    ∀ (S L x y d x' y' d' g : Nat),
    0<S → 0<L →
    LegalScalarBoundary S x y d x' y' d' g →
    let q := columnSum (scalarPackedDigits S L x y d) (S+L+S)
    let c := if d=6 then 1 else 0
    (∀ j, S≤j → j≤S+L → carry q j=c) ∧
    (g=1 → output q (S+L)=d'))
#check (common_depth_terminal :
    ∀ (S : Nat) (x y d g : Nat → Nat), 0<S →
    (∀ t, LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t)) →
    let M := grownMiddle g 7
    let W := fun t => S+M t+S
    let e := fun t => scalarPackedDigits S (M t) (x t) (y t) (d t)
    ∀ t, let q := columnSum (e t) (W t)
      let c := if d t=6 then 1 else 0
      carry q S=c ∧ carry q (W t-S)=c ∧
        (g t=1 → output q (W t-S)=d (t+1)))
#print axioms packed_closed_middle_carry
#print axioms common_depth_terminal
