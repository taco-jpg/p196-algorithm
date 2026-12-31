import CompactFactorDecimalGrowth
open Agent120.Neutral LatticeBand P8UniversalPump
set_option autoImplicit false
set_option Elab.async false

example (C : List Nat) (q : Nat)
    (hlen : C.length=66) (hC : ∀ v ∈ C, v≤18)
    (hq : 240≤q)
    (hret : wordIter 240 (template 0 q C)=template 0 (q+3) C)
    (n : Nat) :
    (digits 10 (orbit 10 (val 10 (template 0 q C)) n)).length =
      145+40*q+n/2 :=
  Rec0Rotation.CompactFactorDecimalGrowth.returned_core_growth C q hlen hC hq hret n

#print Rec0Rotation.CompactFactorDecimalGrowth.returned_core_growth
#print axioms Rec0Rotation.CompactFactorDecimalGrowth.returned_core_growth
