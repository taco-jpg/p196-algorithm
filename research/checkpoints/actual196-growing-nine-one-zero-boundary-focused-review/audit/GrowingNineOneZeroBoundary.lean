import P196.Actual196NongrowthAdjacency.GrowingNineOneZeroBoundary
import Lean.PrivateName

namespace P196.Actual196NongrowthAdjacency.GrowingNineOneZeroBoundary.FullAudit

open Lychrel196 DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.GrowingNineOneZeroBoundary

private theorem imported_growing_row (K W : Nat) (S P : Nat → Nat)
    (admissible : Admissible K S) (width : K+1=W)
    (growing : carry S K=1)
    (mapped : ∀ j,j<W → nextColumns S K j=P j)
    (i : Nat) (positive : 0<i) (room : i<K) :
    P i=(S i+carry S i)%10+(S (i-1)+carry S (K-i))%10 :=  originalNineOneZero[growing_row] K W S P admissible width growing mapped i positive room

example (K W : Nat) (S P : Nat → Nat)
    (admissible : Admissible K S) (width : K+1=W)
    (growing : carry S K=1)
    (mapped : ∀ j,j<W → nextColumns S K j=P j)
    (i : Nat) (positive : 0<i) (room : i<K) :
    P i=(S i+carry S i)%10+(S (i-1)+carry S (K-i))%10 :=
  @imported_growing_row K W S P admissible width growing mapped i positive room

#check imported_growing_row
#print axioms imported_growing_row

private theorem imported_folded_carry_transition (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) :
    carry q (i + 1) = (q i + carry q i) / 10 ∧
    carry q (L - i) = (q i + carry q (L - 1 - i)) / 10 :=  @FoldedDecimal.folded_carry_transition q L i hi hs

example (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) :
    carry q (i + 1) = (q i + carry q i) / 10 ∧
    carry q (L - i) = (q i + carry q (L - 1 - i)) / 10 :=
  @imported_folded_carry_transition q L i hi hs

#check imported_folded_carry_transition
#print axioms imported_folded_carry_transition

private theorem imported_carry_bounded (q : Nat → Nat) (L : Nat)
    (hq : ∀ i, i < L → q i ≤ 18) :
    ∀ i, i ≤ L → carry q i ≤ 1 :=  @DecimalDigits.carry_bounded q L hq

example (q : Nat → Nat) (L : Nat)
    (hq : ∀ i, i < L → q i ≤ 18) :
    ∀ i, i ≤ L → carry q i ≤ 1 :=
  @imported_carry_bounded q L hq

#check imported_carry_bounded
#print axioms imported_carry_bounded

macro "dualOwn[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.GrowingNineOneZeroBoundary
  let owner := `P196.Actual196NongrowthAdjacency.GrowingNineOneZeroBoundary
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem audit_growing_nine_one_zero_step
    (K W i : Nat) (S P : Nat → Nat)
    (sAd : Admissible K S) (pAd : Admissible W P)
    (width : K+1=W) (growing : carry S K=1)
    (mapped : ∀ j,j<W → nextColumns S K j=P j)
    (_positive : 0<i) (room : i+1<K)
    (sourceNine : S i=9) (targetNine : P i=9)
    (sourceLow : carry S i=1)
    (sourceHigh : carry S (K-i)=0) (targetHigh : carry P (W-i)=0) :
    S (i+1)=9 ∧ P (i+1)=9 ∧ carry S (i+1)=1 ∧
    carry S (K-(i+1))=0 ∧ carry P (W-(i+1))=0 :=  dualOwn[growing_nine_one_zero_step] K W i S P sAd pAd width growing mapped _positive room sourceNine targetNine sourceLow sourceHigh targetHigh

example
    (K W i : Nat) (S P : Nat → Nat)
    (sAd : Admissible K S) (pAd : Admissible W P)
    (width : K+1=W) (growing : carry S K=1)
    (mapped : ∀ j,j<W → nextColumns S K j=P j)
    (_positive : 0<i) (room : i+1<K)
    (sourceNine : S i=9) (targetNine : P i=9)
    (sourceLow : carry S i=1)
    (sourceHigh : carry S (K-i)=0) (targetHigh : carry P (W-i)=0) :
    S (i+1)=9 ∧ P (i+1)=9 ∧ carry S (i+1)=1 ∧
    carry S (K-(i+1))=0 ∧ carry P (W-(i+1))=0 :=
  @audit_growing_nine_one_zero_step K W i S P sAd pAd width growing mapped _positive room sourceNine targetNine sourceLow sourceHigh targetHigh

#check audit_growing_nine_one_zero_step
#print axioms audit_growing_nine_one_zero_step

example
    (K W i : Nat) (S P : Nat → Nat)
    (sAd : Admissible K S) (pAd : Admissible W P)
    (width : K+1=W) (growing : carry S K=1)
    (mapped : ∀ j,j<W → nextColumns S K j=P j)
    (head : S 0≠9) (positive : 0<i) (room : i<K)
    (sourceNine : S i=9) (targetNine : P i=9)
    (sourceLow : carry S i=1)
    (sourceHigh : carry S (K-i)=0) (targetHigh : carry P (W-i)=0) :
    False :=
  @P196.Actual196NongrowthAdjacency.GrowingNineOneZeroBoundary.growing_nine_one_zero_boundary_from_supplied_index K W i S P sAd pAd width growing mapped head positive room sourceNine targetNine sourceLow sourceHigh targetHigh

#check P196.Actual196NongrowthAdjacency.GrowingNineOneZeroBoundary.growing_nine_one_zero_boundary_from_supplied_index
#print axioms P196.Actual196NongrowthAdjacency.GrowingNineOneZeroBoundary.growing_nine_one_zero_boundary_from_supplied_index

end P196.Actual196NongrowthAdjacency.GrowingNineOneZeroBoundary.FullAudit
