import P196.Direct196Overflow.AZeroTenRowCentreCounterpath

/-!
SOURCE_ONLY_UNCOMPILED.
Four new complete normalization maps extend the existing P-to-D witness
to thirteen maps. The alternate R differs from the original r18 and has
the same image P; the old r18 predecessor obstruction remains unchanged.
All original lower words, the first G14 at the H18 centre, m=5,k=18,
and the six correlated upper-prefix gates are retained.
This is a finite physical counterpath, NOT an orbit196 history or a
disproof of P196. The old nine-map tail is reused directly.
-/
namespace Direct196Overflow.AZeroOlderCentreCounterpath
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroMinimalWidthExperiment
open Direct196Overflow.AZeroMinimalPrefixCarryProduct
open Direct196Overflow.AZeroTenRowCentreCounterpath
set_option autoImplicit false
set_option Elab.async false

def u18 : List Nat :=
  [1,2,8,17,1,17,6,15,12,0,1,6,3,5,7,18,14,2,14,18,7,5,3,6,1,0,12,15,6,17,1,17,8,2,1]

def t18 : List Nat :=
  [2,4,17,14,4,14,14,11,5,1,2,12,6,10,15,17,9,6,9,17,15,10,6,12,2,1,5,11,14,14,4,14,17,4,2]

def s18 : List Nat :=
  [4,9,15,9,10,9,10,3,11,2,5,4,14,1,12,15,9,14,9,15,12,1,14,4,5,2,11,3,10,9,10,9,15,9,4]

def r18a : List Nat :=
  [9,9,11,0,2,0,1,8,2,5,10,9,8,4,5,12,0,10,0,12,5,4,8,9,10,5,2,8,1,0,2,0,11,9,9]

def olderWords : List (List Nat) :=
  [u18,t18,s18,r18a,p18,l18,k18,j18,i18,h18,g18,f18,e18,d18]

theorem four_older_normalization_maps
    :
    normalizedWord u18=t18 ∧
      normalizedWord t18=s18 ∧
      normalizedWord s18=r18a ∧
      normalizedWord r18a=p18 := by
  decide

theorem thirteen_complete_normalization_maps
    :
    normalizedWord u18=t18 ∧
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
      normalizedWord e18=d18 := by
  rcases four_older_normalization_maps with ⟨ut,ts,sr,rp⟩
  exact ⟨ut,ts,sr,rp,ten_complete_normalization_maps.2⟩

theorem older_folded_words_widths_and_growths
    :
    olderWords.all finiteFoldedWord=true ∧
      olderWords.map List.length=[35,35,35,35,36,37,37,37,37,37,38,38,39,39] ∧
      olderWords.map growth=[0,0,0,1,1,0,0,0,0,1,0,1,0,1] := by
  decide

theorem alternate_R_retains_original_upper_gates
    :
    r18a ≠ r18 ∧ normalizedWord r18a=normalizedWord r18 ∧
      (List.range 6).all (fun depth =>
        originalPrefixGate 39 (depth+1) [h18,i18,j18,k18,l18,p18,r18a]
          ([i18,j18,k18,l18,p18,r18a].getD depth []))=true := by
  refine ⟨by decide, ?_, by decide⟩
  exact four_older_normalization_maps.2.2.2.trans
    ten_complete_normalization_maps.1.symm

#print axioms four_older_normalization_maps
#print axioms thirteen_complete_normalization_maps
#print axioms older_folded_words_widths_and_growths
#print axioms alternate_R_retains_original_upper_gates
end Direct196Overflow.AZeroOlderCentreCounterpath
