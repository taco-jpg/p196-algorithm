import P196.Direct196Overflow.BFiveEvenReturnUpperCut
open Direct196Overflow.BFiveEvenReturnUpperCut
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroMinimalPrefixCarryProduct
open Direct196Overflow.BFiveMinimalGapParity
set_option autoImplicit false
set_option Elab.async false

example : evenReturnCheck=true := by
  exact finite_even_return_classification

example
    (n : Nat) (p : Nat → List State) (xs : Nat → List Nat) (y : Nat → Nat)
    (hreach : ZeroReach n (p 0)) (heven : n%2=0)
    (hreturn : y 0=11 ∧ y 1=11)
    (hbinary : ∀ i, 2≤i → i<7 → y i=0 ∨ y i=11)
    (hstep : ∀ i, i<7 →
      (xs i,p (i+1))∈productStep (p i) (y i)) :
    ((p 2).getD 3 (initial 0)).high=0 := by
  exact even_zero_reach_return_upper_cut_zero n p xs y hreach heven hreturn hbinary hstep

#print axioms Direct196Overflow.BFiveEvenReturnUpperCut.finite_even_return_classification
#print axioms Direct196Overflow.BFiveEvenReturnUpperCut.even_zero_reach_return_upper_cut_zero
