import P196.OriginalMotifScalarFourPhysical
open DecimalDigits
open P196.OriginalMotifScalarBoundaryLift
open P196.OriginalMotifScalarFourPhysical
example (n : Nat → Nat) (e : Nat → Nat → Nat) (W : Nat)
    (hW : 7≤W)
    (hc : ∀ t, t<4 → Canonical (n t) (e t) W)
    (hc4 : Canonical (n 4) (e 4) (W+1))
    (hs : ∀ t, t<4 → n (t+1)=Lychrel196.step (n t))
    (hr : ∀ i, i≤6 → e 4 i=e 0 i ∧ e 4 (W-i)=e 0 (W-1-i)) :
    False := original_four_growth_last_no_outer_return n e W hW hc hc4 hs hr
example (S L L' x y d i : Nat)
    (hL : 7≤L) (hL' : 7≤L') (hi : i≤6) :
    scalarPackedDigits S L' x y d i=scalarPackedDigits S L x y d i ∧
      scalarPackedDigits S L' x y d (S+L'+S-1-i)=
        scalarPackedDigits S L x y d (S+L+S-1-i) :=
  packed_outer_digits_return S L L' x y d i hL hL' hi
#print axioms P196.OriginalMotifScalarFourPhysical.original_four_growth_last_no_outer_return
#print axioms P196.OriginalMotifScalarFourPhysical.packed_outer_digits_return
