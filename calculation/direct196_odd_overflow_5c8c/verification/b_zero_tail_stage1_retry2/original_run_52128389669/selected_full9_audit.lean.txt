import P196.Direct196Overflow.BSeventeenMFourZeroTail
open Agent107.FoldedTransducer Agent124.CodeCert
open SevenColumn.Certificate
open Direct196Overflow.AZeroMinimalPrefixCarryProduct
open Direct196Overflow.BSeventeenMFourZeroTail
set_option autoImplicit false
set_option Elab.async false

example :
    columnsCheck=true := finite_columns_valid

example :
    initialPrefixesCheck=true := finite_initial_prefixes

example :
    sampleStates 1764=sampleStates 726 := finite_wrap_valid

example :
    ∀ i, i<1764 →
      (sampleInputs i,sampleStates (i+1)) ∈
        productStep (sampleStates i) (streamOutput i) := literal_finite_path

example :
    witnessStates 0=seventeenInitial ∧
    ∀ i, (witnessInputs i,witnessStates (i+1)) ∈
      productStep (witnessStates i) (streamOutput i) := infinite_product_path

example :
    (List.range 8).map streamOutput=[11,11,0,0,0,0,11,11] ∧
    (∀ i, 10≤i → streamOutput i=0) ∧
    (∀ i, streamOutput i=0 ∨ streamOutput i=11) := output_shape

example :
    ∀ i, 726≤i →
      witnessStates (i+1038)=witnessStates i ∧
      witnessInputs (i+1038)=witnessInputs i := eventually_periodic

example :
    ∃ (states : Nat → List State) (inputs : Nat → List Nat),
      states 0=seventeenInitial ∧
      (∀ i, (inputs i,states (i+1)) ∈
        productStep (states i) (streamOutput i)) ∧
      (List.range 17).all (fun j =>
        (lookupC Agent124.FwdW3.fset
          (wordCode [(inputs 0).getD j 0,(inputs 1).getD j 0,
            (inputs 2).getD j 0])).isSome)=true := local_relaxation_has_infinite_extension

example :
    ∀ i r, 0<r → r<17 →
      ((witnessStates (i+1)).getD r (initial 0)).overflow=1 →
      (witnessInputs i).getD r 0=9 →
      ((witnessStates (i+1)).getD r (initial 0)).low=0 →
      ((witnessStates (i+1)).getD r (initial 0)).high=1 →
      ((witnessStates (i+1)).getD (r-1) (initial 0)).high=0 := infinite_growing_nine_boundary_ports

#print axioms Direct196Overflow.BSeventeenMFourZeroTail.finite_columns_valid
#print axioms Direct196Overflow.BSeventeenMFourZeroTail.finite_initial_prefixes
#print axioms Direct196Overflow.BSeventeenMFourZeroTail.finite_wrap_valid
#print axioms Direct196Overflow.BSeventeenMFourZeroTail.literal_finite_path
#print axioms Direct196Overflow.BSeventeenMFourZeroTail.infinite_product_path
#print axioms Direct196Overflow.BSeventeenMFourZeroTail.output_shape
#print axioms Direct196Overflow.BSeventeenMFourZeroTail.eventually_periodic
#print axioms Direct196Overflow.BSeventeenMFourZeroTail.local_relaxation_has_infinite_extension
#print axioms Direct196Overflow.BSeventeenMFourZeroTail.infinite_growing_nine_boundary_ports
