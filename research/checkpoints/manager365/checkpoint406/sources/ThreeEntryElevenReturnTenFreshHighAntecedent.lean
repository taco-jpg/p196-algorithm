import P196.Direct196Nongrowth.ThreeEntryElevenReturnTenFreshHighFourth

/-!
SOURCE_ONLY_UNCOMPILED.
The whole high-fourth conclusion is retained. The actual row two steps
earlier is recovered from the original all-clock maps, not selected anew.
Its nongrowing 9 -> 18 -> 9 excursion has an exact three-column profile.
-/
namespace Direct196Nongrowth.ThreeEntryElevenReturnTenFreshHighAntecedent

open Lychrel196 DecimalDigits FoldedDecimal
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.ThreeEntryElevenReturnTenTwoHistory
open Direct196Nongrowth.ThreeEntryElevenReturnTenFreshNineFourth
open Direct196Nongrowth.ThreeEntryElevenReturnTenFreshHighHistory
open Direct196Nongrowth.ThreeEntryElevenReturnTenFreshHighFourth
open Actual196OneGrowthFirstHitSeventeenHighModes

set_option autoImplicit false
set_option Elab.async false

private theorem reflected_step (q : Nat → Nat) (L j : Nat)
    (ha : Admissible L q) (room : j<L) :
    carry q (L-j)=(q j+carry q (L-1-j))/10 := by
  calc
    carry q (L-j)=carry q ((L-1-j)+1) :=
      congrArg (carry q) (by omega)
    _=(q (L-1-j)+carry q (L-1-j))/10 := rfl
    _=(q j+carry q (L-1-j))/10 := by
      rw [←ha.2.2.2.1 j room]

private theorem predecessor_of_eighteen (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (head : nextColumns q L 0=18) :
    carry q L=0 ∧ q 0=9 ∧ carry q 1=0 ∧ carry q (L-1)=0 := by
  have positive := ha.1
  have cap := ha.2.2.1 0 positive
  have endBit := carry_bounded q L ha.2.2.1 L (by omega)
  have start : carry q 0=0 := rfl
  have first : carry q 1=q 0/10 := rfl
  have flat : carry q L=0 := by
    have cases : carry q L=0 ∨ carry q L=1 := by omega
    rcases cases with zero | one
    · exact zero
    · have outer := next_column_overflow_outer q L positive one
      rw [head] at outer
      omega
  have highBit := carry_bounded q L ha.2.2.1 (L-1) (by omega)
  have high := reflected_step q L 0 ha positive
  simp only [Nat.sub_zero] at high
  have cell := next_column_no_overflow q L 0 positive ha.2.2.2.1 flat
  simp only [Nat.sub_zero, Nat.zero_add] at cell
  rw [head,start,flat] at cell
  exact ⟨flat,by omega,by omega,by omega⟩

def TenFreshHighAntecedentAt (a s r W bit : Nat) : Prop :=
  (TenFreshHighHistoryAt a s r W bit ∧
    2+bit≤ActualColumns a 3 ∧ ActualColumns a 3≤13) ∧
  ActualWidth (a-2)=ActualWidth (a-1) ∧
  ActualGrowth (a-2)=0 ∧ ActualHead (a-2)=9 ∧
  6≤ActualWidth a ∧
  ∃ alpha beta : Nat, alpha<2 ∧ beta<2 ∧
    ActualColumns (a-1) 1=8+9*alpha ∧
    ActualColumns (a-1) 2=3+bit+9*beta ∧
    ActualColumns (a-2) 1=4+4*alpha ∧
    carry (ActualColumns (a-2)) 1=0 ∧
    carry (ActualColumns (a-2)) 2=0 ∧
    carry (ActualColumns (a-2)) 3=alpha ∧
    carry (ActualColumns (a-2)) (ActualWidth (a-1)-1)=0 ∧
    carry (ActualColumns (a-2)) (ActualWidth (a-1)-2)=alpha ∧
    ((beta=0 ∧ ActualColumns (a-2) 2=1+bit+10*alpha ∧
      carry (ActualColumns (a-2)) (ActualWidth (a-1)-3)+bit=1) ∨
     (beta=1 ∧ ActualColumns (a-2) 2=6+10*alpha ∧
      carry (ActualColumns (a-2)) (ActualWidth (a-1)-3)=bit))

theorem same_ten_fresh_high_antecedent
    (a s r W bit : Nat) (past : TenTwoPastAt s r W)
    (held : TenFreshNineFourthAt a s r W)
    (bitBound : bit<2) (third : ActualColumns a 2=11+bit) :
    TenFreshHighAntecedentAt a s r W bit := by
  have kept := same_ten_fresh_high_fourth_bounds
    a s r W bit past held bitBound third
  have high := kept.1
  rcases high with
    ⟨whole,actualPast,clock,small,thirdAgain,previousGrowth,growing,noFlat,
      d,e,K,history,current,previous⟩
  have five : 5≤ActualWidth a := held.1.1.2.1
  have actualWidth : ActualWidth a=ActualWidth (a-1)+1 := growing.2.2.1
  have previousWidth : K=ActualWidth (a-1) := previous.2.1
  have four : 4≤K := by omega
  have genuine : carry (columnSum e K) K=1 ∧
      SeventeenHighGrowingSource (columnSum e K) K bit := by
    rcases history.cases with ⟨g,width,data⟩ | ⟨flatWidth,continuation⟩
    · exact ⟨g,data⟩
    · omega
  obtain ⟨alpha,beta,n,alphaBound,betaBound,nBound,
    qZero,qOne,qTwo,cOne,cTwo,cThree,cHighOne,cHighTwo,cHighThree⟩ :=
      genuine.2
  have bZero : ActualColumns (a-1) 0=18 := by
    rw [←previous.2.2.1 0 (by omega)]
    exact qZero
  have bOne : ActualColumns (a-1) 1=8+9*alpha := by
    rw [←previous.2.2.1 1 (by omega)]
    exact qOne
  have bTwo : ActualColumns (a-1) 2=3+bit+9*beta := by
    rw [←previous.2.2.1 2 (by omega)]
    exact qTwo
  let c := a-2
  let Q := ActualColumns c
  let L := ActualWidth c
  have sa : s=a+1 := growing.1.1
  have sr : r=s+4 := held.2.1.2.1.1.1
  have before : c<r := by dsimp [c]; omega
  have following : c+1=a-1 := by dsimp [c]; omega
  have entry := held.2.1.1
  have admissible : Admissible L Q := entry.2.1 c (by omega)
  have map := entry.2.2.1 c before
  have widthMap : ActualWidth (a-1)=nextWidth Q L := by
    simpa only [following] using map.1
  have columnsMap : ∀ j,j<ActualWidth (a-1) →
      nextColumns Q L j=ActualColumns (a-1) j := by
    intro j room
    have mapped := map.2 j (by simpa only [following] using room)
    simpa only [following] using mapped.symm
  have earlier := predecessor_of_eighteen Q L admissible
    ((columnsMap 0 (by omega)).trans bZero)
  have flat := earlier.1
  have widthC : L=K := by
    simp only [nextWidth,flat,ite_true] at widthMap
    omega
  have ad : Admissible K Q := by simpa only [widthC] using admissible
  have flatK : carry Q K=0 := by simpa only [widthC] using flat
  have zeroHead : Q 0=9 := earlier.2.1
  have lowOne : carry Q 1=0 := earlier.2.2.1
  have highOne : carry Q (K-1)=0 := by
    simpa only [widthC] using earlier.2.2.2
  have mapped : ∀ j,j<K → nextColumns Q K j=ActualColumns (a-1) j := by
    intro j room
    have h := columnsMap j (by omega)
    simpa only [widthC] using h
  have indexOne : K-1-1=K-2 := by omega
  have indexTwo : K-1-2=K-3 := by omega
  have lowTwoRec : carry Q 2=(Q 1+carry Q 1)/10 := rfl
  have highTwoRec := reflected_step Q K 1 ad (by omega)
  rw [indexOne,highOne] at highTwoRec
  have highTwoBound := carry_bounded Q K ad.2.2.1 (K-2) (by omega)
  have lowTwo : carry Q 2=0 := by omega
  have cellOne := next_column_no_overflow Q K 1 (by omega) ad.2.2.2.1 flatK
  rw [indexOne,mapped 1 (by omega),bOne,lowOne,lowTwo,highOne] at cellOne
  have firstProfile : Q 1=4+4*alpha ∧ carry Q (K-2)=alpha := by omega
  have lowThreeRec : carry Q 3=(Q 2+carry Q 2)/10 := rfl
  have lowThreeBound := carry_bounded Q K ad.2.2.1 3 (by omega)
  have highThreeRec := reflected_step Q K 2 ad (by omega)
  rw [indexTwo,firstProfile.2] at highThreeRec
  have highThreeBound := carry_bounded Q K ad.2.2.1 (K-3) (by omega)
  have cellTwo := next_column_no_overflow Q K 2 (by omega) ad.2.2.2.1 flatK
  rw [indexTwo,mapped 2 (by omega),bTwo,lowTwo,firstProfile.2] at cellTwo
  have lowThree : carry Q 3=alpha := by omega
  have secondProfile :
      (beta=0 ∧ Q 2=1+bit+10*alpha ∧ carry Q (K-3)+bit=1) ∨
      (beta=1 ∧ Q 2=6+10*alpha ∧ carry Q (K-3)=bit) := by
    have cases : beta=0 ∨ beta=1 := by omega
    rcases cases with betaZero | betaOne
    · exact Or.inl ⟨betaZero,by omega,by omega⟩
    · exact Or.inr ⟨betaOne,by omega,by omega⟩
  have wide : 5≤K := by
    apply Classical.byContradiction
    intro tooSmall
    have fourOnly : K=4 := by omega
    have symmetry := ad.2.2.2.1 1 (by omega)
    rw [fourOnly] at symmetry
    change Q 1=Q 2 at symmetry
    rcases secondProfile with left | right <;> omega
  refine ⟨kept,?_,?_,?_,by omega,alpha,beta,alphaBound,betaBound,
    bOne,bTwo,firstProfile.1,lowOne,lowTwo,lowThree,?_,?_,?_⟩
  · change L=ActualWidth (a-1)
    omega
  · change carry Q L=0
    exact flat
  · change Q 0=9
    exact zeroHead
  · simpa only [previousWidth] using highOne
  · simpa only [previousWidth] using firstProfile.2
  · simpa only [previousWidth] using secondProfile

end Direct196Nongrowth.ThreeEntryElevenReturnTenFreshHighAntecedent
