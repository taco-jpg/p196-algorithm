import P196.Direct196Overflow.BFiveOddReturnProfile

open Agent107.FoldedTransducer
open Direct196Overflow.AZeroMinimalPrefixCarryProduct
open Direct196Overflow.BFiveMinimalGapParity
open Direct196Overflow.BFiveOddReturnProfile
set_option autoImplicit false
set_option Elab.async false

#check (finite_odd_return_profile : oddReturnCheck=true)

#check (odd_zero_reach_return_profile :
  ∀ (n : Nat) (p : Nat → List State) (xs : Nat → List Nat) (y : Nat → Nat),
    ZeroReach n (p 0) → n%2=1 →
    (y 0=11 ∧ y 1=11) → (y 2=0 ∨ y 2=11) →
    (∀ i, i<3 → (xs i,p (i+1))∈productStep (p i) (y i)) →
    OddReturnProfile (p 2) (y 2) (xs 2))

#print axioms Direct196Overflow.BFiveOddReturnProfile.finite_odd_return_profile
#print axioms Direct196Overflow.BFiveOddReturnProfile.odd_zero_reach_return_profile
