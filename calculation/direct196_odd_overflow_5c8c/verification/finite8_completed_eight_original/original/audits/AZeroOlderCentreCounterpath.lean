import P196.Direct196Overflow.AZeroOlderCentreCounterpath
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroMinimalWidthExperiment
open Direct196Overflow.AZeroMinimalPrefixCarryProduct
open Direct196Overflow.AZeroTenRowCentreCounterpath
open Direct196Overflow.AZeroOlderCentreCounterpath
set_option autoImplicit false
set_option Elab.async false

example : normalizedWord u18=t18 ∧
      normalizedWord t18=s18 ∧
      normalizedWord s18=r18a ∧
      normalizedWord r18a=p18 :=
  @Direct196Overflow.AZeroOlderCentreCounterpath.four_older_normalization_maps
#print axioms Direct196Overflow.AZeroOlderCentreCounterpath.four_older_normalization_maps

example : normalizedWord u18=t18 ∧
      normalizedWord t18=s18 ∧
      normalizedWord s18=r18a ∧
      normalizedWord r18a=p18 ∧
      normalizedWord p18=l18 ∧
      normalizedWord l18=k18 ∧
      normalizedWord k18=j18 ∧
      normalizedWord j18=i18 ∧
      normalizedWord i18=h18 ∧
      normalizedWord h18=g18 ∧
      normalizedWord g18=f18 ∧
      normalizedWord f18=e18 ∧
      normalizedWord e18=d18 :=
  @Direct196Overflow.AZeroOlderCentreCounterpath.thirteen_complete_normalization_maps
#print axioms Direct196Overflow.AZeroOlderCentreCounterpath.thirteen_complete_normalization_maps

example : olderWords.all finiteFoldedWord=true ∧
      olderWords.map List.length=[35,35,35,35,36,37,37,37,37,37,38,38,39,39] ∧
      olderWords.map growth=[0,0,0,1,1,0,0,0,0,1,0,1,0,1] :=
  @Direct196Overflow.AZeroOlderCentreCounterpath.older_folded_words_widths_and_growths
#print axioms Direct196Overflow.AZeroOlderCentreCounterpath.older_folded_words_widths_and_growths

example : r18a ≠ r18 ∧ normalizedWord r18a=normalizedWord r18 ∧
      (List.range 6).all (fun depth =>
        originalPrefixGate 39 (depth+1) [h18,i18,j18,k18,l18,p18,r18a]
          ([i18,j18,k18,l18,p18,r18a].getD depth []))=true :=
  @Direct196Overflow.AZeroOlderCentreCounterpath.alternate_R_retains_original_upper_gates
#print axioms Direct196Overflow.AZeroOlderCentreCounterpath.alternate_R_retains_original_upper_gates
