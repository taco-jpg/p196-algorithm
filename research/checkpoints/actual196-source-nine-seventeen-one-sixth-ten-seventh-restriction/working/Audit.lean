import P196.Actual196NongrowthAdjacency.SourceNineSeventeenOneSixthTenSeventhRestriction

set_option autoImplicit false
set_option Elab.async false
open DecimalDigits FoldedDecimal
open Direct196Nongrowth.ThreeEntryElevenReturnInterior

example
    (K W L : Nat) (S P R Q B : Nat → Nat)
    (rows : ReturnRows K W L S P R Q B)
    (event : ReturnInteriorAt K W S P R Q 2)
    (nine : S 2=9) (seventeen : S 3=17) (one : S 4=1)
    (sixthTen : S 6=10) :
    (ReturnRows K W L S P R Q B ∧
    ReturnInteriorAt K W S P R Q 2 ∧
    S 2=9 ∧ S 3=17 ∧ S 4=1 ∧
    P 2=17 ∧ R 2=14 ∧ Q 2=9 ∧
    carry S (K-4)=0 ∧ carry S 4=1 ∧ carry S 5=0 ∧
    P 3=7 ∧ P 4=9 ∧ carry P (W-4)=1 ∧ carry P (W-5)=1 ∧
    R 3=16 ∧ R 4=9 ∧ carry R (W-4)=1 ∧ carry R (W-5)=1 ∧
    Q 3=14 ∧ Q 4=0 ∧
    (S 5=8 ∨ S 5=17) ∧ P 5=9 ∧ R 5=9 ∧ Q 5=0 ∧
    carry P (W-6)=1 ∧ carry R (W-6)=1 ∧
    (S 5=8 → carry S (K-5)=0) ∧
    (S 5=17 → carry S (K-5)=1)) ∧
    P 6=9 ∧ R 6=9 ∧ Q 6=0 ∧
    carry P (W-7)=1 ∧ carry R (W-7)=1 ∧
    ((S 7=8 ∨ S 7=17) ∧ P 7=9 ∧ R 7=9 ∧ Q 7=0 ∧
      carry P (W-8)=1 ∧ carry R (W-8)=1 ∧
      (S 7=8 → carry S (K-7)=0) ∧
      (S 7=17 → carry S (K-7)=1)) :=
  @P196.Actual196NongrowthAdjacency.SourceNineSeventeenOneSixthTenSeventhRestriction.supplied_source_nine_seventeen_one_sixth_ten_seventh K W L S P R Q B rows event nine seventeen one sixthTen

#print axioms P196.Actual196NongrowthAdjacency.SourceNineSeventeenOneSixthTenSeventhRestriction.supplied_source_nine_seventeen_one_sixth_ten_seventh

example
    (K W L : Nat) (S P R Q B : Nat → Nat)
    (rows : ReturnRows K W L S P R Q B)
    (event : ReturnInteriorAt K W S P R Q 2)
    (nine : S 2=9) (seventeen : S 3=17) (one : S 4=1) :
    ReturnRows K W L S P R Q B ∧
    ReturnInteriorAt K W S P R Q 2 ∧
    S 2=9 ∧ S 3=17 ∧ S 4=1 ∧
    P 2=17 ∧ R 2=14 ∧ Q 2=9 ∧
    carry S (K-4)=0 ∧ carry S 4=1 ∧ carry S 5=0 ∧
    P 3=7 ∧ P 4=9 ∧ carry P (W-4)=1 ∧ carry P (W-5)=1 ∧
    R 3=16 ∧ R 4=9 ∧ carry R (W-4)=1 ∧ carry R (W-5)=1 ∧
    Q 3=14 ∧ Q 4=0 ∧
    (S 5=8 ∨ S 5=17) ∧ P 5=9 ∧ R 5=9 ∧ Q 5=0 ∧
    carry P (W-6)=1 ∧ carry R (W-6)=1 ∧
    (S 5=8 → carry S (K-5)=0) ∧
    (S 5=17 → carry S (K-5)=1) :=
  @P196.Actual196NongrowthAdjacency.SourceNineSeventeenOneSixthRestriction.supplied_source_nine_seventeen_one_sixth K W L S P R Q B rows event nine seventeen one

#print axioms P196.Actual196NongrowthAdjacency.SourceNineSeventeenOneSixthRestriction.supplied_source_nine_seventeen_one_sixth

example (q : Nat → Nat) (L : Nat)
    (hq : ∀ i, i < L → q i ≤ 18) :
    ∀ i, i ≤ L → carry q i ≤ 1 :=
  @DecimalDigits.carry_bounded q L hq

#print axioms DecimalDigits.carry_bounded

example (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) :
    carry q (i + 1) = (q i + carry q i) / 10 ∧
    carry q (L - i) = (q i + carry q (L - 1 - i)) / 10 :=
  @FoldedDecimal.folded_carry_transition q L i hi hs

#print axioms FoldedDecimal.folded_carry_transition

example (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j))
    (hc : carry q L = 0) :
    nextColumns q L i =
      (q i + carry q i) % 10 + (q i + carry q (L - 1 - i)) % 10 :=
  @FoldedDecimal.folded_emission_no_overflow q L i hi hs hc

#print axioms FoldedDecimal.folded_emission_no_overflow

namespace OneSixthTenSeventhPrivateAudit

theorem original_scalar_contract
    (s sh shNext p pNext r rNext q : Nat)
    (sBound : s≤18) (sBit : shNext≤1)
    (pBit : pNext≤1) (rBit : rNext≤1)
    (sReverse : sh=(s+shNext)/10)
    (pMap : p=s%10+1+sh)
    (pReverse : 1=(p+pNext)/10)
    (rMap : r=p%10+(p+pNext)%10)
    (rReverse : 1=(r+rNext)/10)
    (qMap : q=(r+1)%10+(r+rNext)%10) :
    (s=8 ∨ s=17) ∧ p=9 ∧ r=9 ∧ q=0 ∧
    pNext=1 ∧ rNext=1 ∧ (s=8 → sh=0) ∧ (s=17 → sh=1) :=
  tenSeventhScalar[sixth_one_join] s sh shNext p pNext r rNext q sBound sBit pBit rBit sReverse pMap pReverse rMap rReverse qMap

#print axioms OneSixthTenSeventhPrivateAudit.original_scalar_contract

theorem original_growing_row_contract (K W : Nat) (S P : Nat → Nat)
    (admissible : Admissible K S) (width : K+1=W)
    (growing : carry S K=1)
    (mapped : ∀ j,j<W → nextColumns S K j=P j)
    (i : Nat) (positive : 0<i) (room : i<K) :
    P i=(S i+carry S i)%10+(S (i-1)+carry S (K-i))%10 :=
  tenSeventhInterior[growing_row] K W S P admissible width growing mapped i positive room

#print axioms OneSixthTenSeventhPrivateAudit.original_growing_row_contract

end OneSixthTenSeventhPrivateAudit
