import P196.Direct196Overflow.AZeroMinimalPrefixCarryProduct
open Direct196Overflow
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroFoldedPredecessorExperiment
open Direct196Overflow.AZeroMinimalWidthExperiment
set_option autoImplicit false
set_option Elab.async false
open Direct196Overflow.AZeroMinimalPrefixCarryProduct

#check (seventeen_five_normalization_maps : normalizedWord p17=l17 ∧ normalizedWord l17=k17 ∧
    normalizedWord k17=j17 ∧ normalizedWord j17=i17 ∧
    normalizedWord i17=h17)
#print axioms Direct196Overflow.AZeroMinimalPrefixCarryProduct.seventeen_five_normalization_maps

#check (seventeen_word_and_lower_checks : [p17,l17,k17,j17,i17,h17].map List.length = [48,49,49,49,49,49] ∧
    [p17,l17,k17,j17,i17,h17].map growth = [1,0,0,0,0,1] ∧
    [p17,l17,k17,j17,i17,h17].all finiteFoldedWord = true ∧
    h17 = hWord 17 [16,9,13,14] ∧ lowerCheck 17 h17 = true)
#print axioms Direct196Overflow.AZeroMinimalPrefixCarryProduct.seventeen_word_and_lower_checks

#check (seventeen_original_prefix_gates_through_P : originalPrefixGate 51 1 [h17] i17 = true ∧
    originalPrefixGate 51 2 [h17,i17] j17 = true ∧
    originalPrefixGate 51 3 [h17,i17,j17] k17 = true ∧
    originalPrefixGate 51 4 [h17,i17,j17,k17] l17 = true ∧
    originalPrefixGate 51 5 [h17,i17,j17,k17,l17] p17 = true)
#print axioms Direct196Overflow.AZeroMinimalPrefixCarryProduct.seventeen_original_prefix_gates_through_P

#check (seventeen_first_P_has_empty_R_search : predecessorWords p17 1 = [])
#print axioms Direct196Overflow.AZeroMinimalPrefixCarryProduct.seventeen_first_P_has_empty_R_search
