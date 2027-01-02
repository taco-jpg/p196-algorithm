import P196.OriginalMotifScalarSpacedFourPhysical
open DecimalDigits FoldedDecimal DecimalQuantitativeMass
open P196.OriginalMotifScalarBoundaryLift
open P196.OriginalMotifScalarSpacedFourLanguage
open P196.OriginalMotifScalarSpacedFourPhysical
set_option autoImplicit false
#check (mask4_bound :
    ∀ (f : Nat → Nat), (∀ t, t<4 → f t≤1) → mask4 f<16)
#check (mask4_decode :
    ∀ (f : Nat → Nat), (∀ t, t<4 → f t≤1) →
      ∀ (t : Nat), t<4 → mask4 f/2^t%2=f t)
#check (blockPort_decode :
    ∀ (l h : Nat → Nat) (d : Nat),
    (∀ t, t<4 → l t≤1) → (∀ t, t<4 → h t≤1) → d<10 →
    let s := blockPort l h d
    (∀ t, t<4 → (s/10/16)/2^t%2=l t ∧ (s/10%16)/2^t%2=h t) ∧
      s%10=d)
#check (physicalBlockPort :
    ∀ (e : Nat → Nat → Nat) (W : Nat → Nat) (i T : Nat), Nat)
#check (physicalSeam :
    ∀ (e : Nat → Nat → Nat) (W : Nat → Nat) (i T : Nat), Nat)
example (S : Nat) (x y d g : Nat → Nat) (hS : 0<S)
    (h : ∀ t, LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t))
    (T i : Nat) (hi : i≤S)
    (hcal : ∀ t, t<4 → g (T+t)=(if t=3 then 1 else 0)) :
    let M := grownMiddle g 7
    let W := fun t => S+M t+S
    let e := fun t => scalarPackedDigits S (M t) (x t) (y t) (d t)
    (physicalSeam e W i T,physicalBlockPort e W i T) ∈
      blockBack (physicalBlockPort e W (i+1) T) (physicalSeam e W i (T+4)) :=
  packed_spaced_four_block S x y d g hS h T i hi hcal
#print axioms mask4_bound
#print axioms mask4_decode
#print axioms blockPort_decode
#print axioms packed_spaced_four_block
