import P196.Direct196Nongrowth.NongrowingNineOneOneCorridor

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap

open Direct196Nongrowth.NongrowingNineOneOneCorridor

example
    (d u r q : Nat → Nat) (L i : Nat)
    (hd : Admissible L d) (hu : Admissible L u) (hr : Admissible L r)
    (hi : i<L)
    (hDNG : carry d L=0) (hUNG : carry u L=0) (hRNG : carry r L=0)
    (hDU : nextColumns d L i=u i) (hUR : nextColumns u L i=r i)
    (hRQ : nextColumns r L i=q i)
    (hNine : d i=9) (hDLow : carry d i=1) (hULow : carry u i=1)
    (hDBack : backCarry d L i=0)
    (hRLow : carry r i=backCarry u L i) :
    u i=9 ∧ carry d (i+1)=1 ∧ backCarry d L (i+1)=0 ∧
    carry u (i+1)=1 ∧
    ((backCarry u L i=1 ∧ backCarry u L (i+1)=1 ∧ r i=0 ∧
      carry r i=1 ∧ carry r (i+1)=0 ∧ backCarry r L i=0 ∧
      q i=1+backCarry r L (i+1) ∧ (q i=1 ∨ q i=2)) ∨
     (backCarry u L i=0 ∧ backCarry u L (i+1)=0 ∧ r i=9 ∧
      carry r i=0 ∧ carry r (i+1)=0 ∧ backCarry r L i=0 ∧
      backCarry r L (i+1)=0 ∧ q i=18) ∨
     (backCarry u L i=0 ∧ backCarry u L (i+1)=0 ∧ r i=9 ∧
      carry r i=0 ∧ carry r (i+1)=0 ∧ backCarry r L i=1 ∧
      backCarry r L (i+1)=1 ∧ q i=9)) := by
  exact nine_one_one_zero_back_profiles d u r q L i hd hu hr hi hDNG hUNG hRNG hDU hUR hRQ hNine hDLow hULow hDBack hRLow

#print axioms Direct196Nongrowth.NongrowingNineOneOneCorridor.nine_one_one_zero_back_profiles
