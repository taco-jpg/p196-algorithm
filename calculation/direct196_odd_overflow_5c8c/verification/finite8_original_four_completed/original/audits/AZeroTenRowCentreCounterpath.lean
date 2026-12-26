import P196.Direct196Overflow.AZeroTenRowCentreCounterpath
open Direct196Overflow
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroMinimalWidthExperiment
open Direct196Overflow.AZeroMinimalPrefixCarryProduct
set_option autoImplicit false
set_option Elab.async false
open Direct196Overflow.AZeroTenRowCentreCounterpath

#check (ten_complete_normalization_maps : normalizedWord r18=p18 ∧
      normalizedWord p18=l18 ∧
      normalizedWord l18=k18 ∧
      normalizedWord k18=j18 ∧
      normalizedWord j18=i18 ∧
      normalizedWord i18=h18 ∧
      normalizedWord h18=g18 ∧
      normalizedWord g18=f18 ∧
      normalizedWord f18=e18 ∧
      normalizedWord e18=d18)
#print axioms Direct196Overflow.AZeroTenRowCentreCounterpath.ten_complete_normalization_maps

#check (folded_words_widths_and_growths : allWords.all finiteFoldedWord=true ∧
      allWords.map List.length=[35,36,37,37,37,37,37,38,38,39,39] ∧
      allWords.map growth=[1,1,0,0,0,0,1,0,1,0,1])
#print axioms Direct196Overflow.AZeroTenRowCentreCounterpath.folded_words_widths_and_growths

#check (all_six_original_upper_prefix_gates : (List.range 6).all (fun depth =>
      originalPrefixGate 39 (depth+1) [h18,i18,j18,k18,l18,p18,r18]
        ([i18,j18,k18,l18,p18,r18].getD depth []))=true)
#print axioms Direct196Overflow.AZeroTenRowCentreCounterpath.all_six_original_upper_prefix_gates

#check (first_G_is_at_H_centre_and_D_is_binary : h18.take 8=[16,9,9,9,9,9,9,9] ∧
      g18.take 8=[7,7,0,0,0,0,0,0] ∧ f18.getD 0 0=14 ∧
      (g18.take 18).all (fun a => decide (a<10))=true ∧
      g18.getD 18 0=14 ∧ h18.getD 18 0=18 ∧ h18.length=2*18+1 ∧
      d18.all (fun a => a == 0 || a == 11)=true ∧
      (h18.drop 8).take 10=[16,9,9,16,9,9,16,9,13,14])
#print axioms Direct196Overflow.AZeroTenRowCentreCounterpath.first_G_is_at_H_centre_and_D_is_binary
