import P196.Direct196Overflow.BFiveMFourReturnUpperCut
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroMinimalPrefixCarryProduct
open Direct196Overflow.BFiveMFourReturnUpperCut
set_option autoImplicit false
set_option Elab.async false

example : prefixCheck=true ∧ badTailCheck=true ∧ returnPartitionCheck=true := finite_certificates
#print axioms Direct196Overflow.BFiveMFourReturnUpperCut.finite_certificates

example : ∀ (p : Nat → List State) (xs : Nat → List Nat) (y : Nat → Nat),
    p 0=fiveInitial →
    (∀ i, i<8 → y i=returnWord.getD i 0) →
    (∀ i, 8≤i → i<13 → y i=0 ∨ y i=11) →
    (∀ i, i<13 → (xs i,p (i+1))∈productStep (p i) (y i)) →
    ((p 8).getD 3 (initial 0)).high=0 := literal_m4_return_upper_cut_zero
#print axioms Direct196Overflow.BFiveMFourReturnUpperCut.literal_m4_return_upper_cut_zero
