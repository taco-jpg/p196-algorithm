import P196.Direct196Overflow.AZeroMinimalPrefixCarryProduct

/-!
SOURCE_ONLY_UNCOMPILED.
An explicit eleven-word, ten-normalization-map witness at m=5,k=18.
It refutes the extension from the six minimal tails to every first-G
exact-H-centre configuration using only these upper prefix conditions.
It is NOT an orbit196 history and does not decide P196.
-/
namespace Direct196Overflow.AZeroTenRowCentreCounterpath
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroMinimalWidthExperiment
open Direct196Overflow.AZeroMinimalPrefixCarryProduct
set_option autoImplicit false
set_option Elab.async false

def r18 : List Nat :=
  [9,9,11,0,2,0,1,8,2,5,10,9,8,4,5,3,0,10,0,3,5,4,8,9,10,5,2,8,1,0,2,0,11,9,9]

def p18 : List Nat :=
  [10,9,1,2,2,2,1,9,10,7,6,0,18,12,9,8,3,1,1,3,8,9,12,18,0,6,7,10,9,1,2,2,2,1,9,10]

def l18 : List Nat :=
  [1,0,11,3,4,4,3,11,0,8,13,6,9,12,2,18,11,4,2,4,11,18,2,12,9,6,13,8,0,11,3,4,4,3,11,0,1]

def k18 : List Nat :=
  [2,1,2,7,8,8,7,2,1,17,6,14,9,4,6,17,3,9,4,9,3,17,6,4,9,14,6,17,1,2,7,8,8,7,2,1,2]

def j18 : List Nat :=
  [4,2,4,14,16,16,14,4,3,14,14,8,9,9,13,14,7,18,8,18,7,14,13,9,9,8,14,14,3,4,14,16,16,14,4,2,4]

def i18 : List Nat :=
  [8,4,9,9,14,14,9,9,7,9,9,18,9,9,7,9,16,16,18,16,16,9,7,9,9,18,9,9,7,9,9,14,14,9,9,4,8]

def h18 : List Nat :=
  [16,9,9,9,9,9,9,9,16,9,9,16,9,9,16,9,13,14,18,14,13,9,16,9,9,16,9,9,16,9,9,9,9,9,9,9,16]

def g18 : List Nat :=
  [7,7,0,0,0,0,0,0,7,7,0,7,7,0,7,7,4,9,14,14,9,4,7,7,0,7,7,0,7,7,0,0,0,0,0,0,7,7]

def f18 : List Nat :=
  [14,14,0,0,0,0,0,0,14,14,0,14,14,0,14,14,9,9,9,9,9,9,14,14,0,14,14,0,14,14,0,0,0,0,0,0,14,14]

def e18 : List Nat :=
  [5,10,5,0,0,0,0,0,5,10,5,5,10,5,5,10,5,0,0,0,0,0,5,10,5,5,10,5,5,10,5,0,0,0,0,0,5,10,5]

def d18 : List Nat :=
  [11,0,11,0,0,0,0,0,11,0,11,11,0,11,11,0,11,0,0,0,0,0,11,0,11,11,0,11,11,0,11,0,0,0,0,0,11,0,11]

def allWords : List (List Nat) :=
  [r18,p18,l18,k18,j18,i18,h18,g18,f18,e18,d18]

/-- Closed finite witness assertion; no search completeness is used. -/
theorem ten_complete_normalization_maps
    :
    normalizedWord r18=p18 ∧
      normalizedWord p18=l18 ∧
      normalizedWord l18=k18 ∧
      normalizedWord k18=j18 ∧
      normalizedWord j18=i18 ∧
      normalizedWord i18=h18 ∧
      normalizedWord h18=g18 ∧
      normalizedWord g18=f18 ∧
      normalizedWord f18=e18 ∧
      normalizedWord e18=d18 := by
  decide

/-- Closed finite witness assertion; no search completeness is used. -/
theorem folded_words_widths_and_growths
    :
    allWords.all finiteFoldedWord=true ∧
      allWords.map List.length=[35,36,37,37,37,37,37,38,38,39,39] ∧
      allWords.map growth=[1,1,0,0,0,0,1,0,1,0,1] := by
  decide

/-- Closed finite witness assertion; no search completeness is used. -/
theorem all_six_original_upper_prefix_gates
    :
    (List.range 6).all (fun depth =>
      originalPrefixGate 39 (depth+1) [h18,i18,j18,k18,l18,p18,r18]
        ([i18,j18,k18,l18,p18,r18].getD depth []))=true := by
  decide

/-- Closed finite witness assertion; no search completeness is used. -/
theorem first_G_is_at_H_centre_and_D_is_binary
    :
    h18.take 8=[16,9,9,9,9,9,9,9] ∧
      g18.take 8=[7,7,0,0,0,0,0,0] ∧ f18.getD 0 0=14 ∧
      (g18.take 18).all (fun a => decide (a<10))=true ∧
      g18.getD 18 0=14 ∧ h18.getD 18 0=18 ∧ h18.length=2*18+1 ∧
      d18.all (fun a => a == 0 || a == 11)=true ∧
      (h18.drop 8).take 10=[16,9,9,16,9,9,16,9,13,14] := by
  decide

#print axioms ten_complete_normalization_maps
#print axioms folded_words_widths_and_growths
#print axioms all_six_original_upper_prefix_gates
#print axioms first_G_is_at_H_centre_and_D_is_binary
end Direct196Overflow.AZeroTenRowCentreCounterpath
