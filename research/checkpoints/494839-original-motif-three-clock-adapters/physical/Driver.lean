import P196.OriginalMotifScalarSpacedThreePhysical
open DecimalDigits FoldedDecimal DecimalQuantitativeMass
open P196.OriginalMotifScalarBoundaryLift
open P196.OriginalMotifScalarSpacedThreeLanguage
open P196.OriginalMotifScalarSpacedThreePhysical
set_option autoImplicit false
example (f : Nat → Nat) (h : ∀ t, t<3 → f t≤1) : mask3 f<8 :=
  mask3_bound f h
example (f : Nat → Nat) (h : ∀ t, t<3 → f t≤1)
    (t : Nat) (ht : t<3) : mask3 f/2^t%2=f t :=
  mask3_decode f h t ht
example (l h : Nat → Nat) (d : Nat)
    (hl : ∀ t, t<3 → l t≤1) (hh : ∀ t, t<3 → h t≤1)
    (hd : d<10) :
    let s := blockPort l h d
    (∀ t, t<3 → (s/10/8)/2^t%2=l t ∧ (s/10%8)/2^t%2=h t) ∧
      s%10=d :=
  blockPort_decode l h d hl hh hd
example : (Nat → Nat → Nat) → (Nat → Nat) → Nat → Nat → Nat :=
  physicalBlockPort
example : (Nat → Nat → Nat) → (Nat → Nat) → Nat → Nat → Nat :=
  physicalSeam
example (S : Nat) (x y d g : Nat → Nat) (hS : 0<S)
    (h : ∀ t, LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t))
    (T i : Nat) (hi : i≤S)
    (hcal : ∀ t, t<3 → g (T+t)=(if t=2 then 1 else 0)) :
    let M := grownMiddle g 7
    let W := fun t => S+M t+S
    let e := fun t => scalarPackedDigits S (M t) (x t) (y t) (d t)
    (physicalSeam e W i T,physicalBlockPort e W i T) ∈
      blockBack (physicalBlockPort e W (i+1) T) (physicalSeam e W i (T+3)) :=
  packed_spaced_three_block S x y d g hS h T i hi hcal
#print axioms P196.OriginalMotifScalarSpacedThreePhysical.mask3_bound
#print axioms P196.OriginalMotifScalarSpacedThreePhysical.mask3_decode
#print axioms P196.OriginalMotifScalarSpacedThreePhysical.blockPort_decode
#print axioms P196.OriginalMotifScalarSpacedThreePhysical.physicalBlockPort
#print axioms P196.OriginalMotifScalarSpacedThreePhysical.physicalSeam
#print axioms P196.OriginalMotifScalarSpacedThreePhysical.packed_spaced_three_block
