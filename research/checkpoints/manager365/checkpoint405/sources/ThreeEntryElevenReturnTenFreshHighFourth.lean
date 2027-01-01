import P196.Direct196Nongrowth.ThreeEntryElevenReturnTenFreshHighClock

/-!
SOURCE_ONLY_UNCOMPILED.
The complete supplied high-history conclusion remains first. Its SAME
growing predecessor fixes the delayed third digit. The genuine fourth
emission therefore bounds the actual current fourth coefficient. The
existing residue exclusion removes14. Both high modes remain open.
-/
namespace Direct196Nongrowth.ThreeEntryElevenReturnTenFreshHighFourth

open Lychrel196 DecimalDigits FoldedDecimal
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.ThreeEntryElevenReturnTenTwoHistory
open Direct196Nongrowth.ThreeEntryElevenReturnTenFreshGrowing
open Direct196Nongrowth.ThreeEntryElevenReturnTenFreshNineFourth
open Direct196Nongrowth.ThreeEntryElevenReturnTenFreshHighHistory
open Direct196Nongrowth.ThreeEntryElevenReturnTenFreshHighClock
open Actual196OneGrowthFirstHitSeventeenHighModes

set_option autoImplicit false
set_option Elab.async false

theorem same_ten_fresh_high_fourth_bounds
    (a s r W bit : Nat) (past : TenTwoPastAt s r W)
    (held : TenFreshNineFourthAt a s r W)
    (bitBound : bit<2) (third : ActualColumns a 2=11+bit) :
    TenFreshHighHistoryAt a s r W bit ∧
    2+bit≤ActualColumns a 3 ∧ ActualColumns a 3≤13 := by
  have kept := same_ten_fresh_high_history_intrinsic
    a s r W bit past held bitBound third
  refine ⟨kept,?_⟩
  rcases kept with
    ⟨whole,actualPast,clock,small,thirdAgain,previousGrowth,growing,noFlat,
      d,e,K,history,current,previous⟩
  have five : 5≤ActualWidth a := held.1.1.2.1
  have actualWidth : ActualWidth a=ActualWidth (a-1)+1 := growing.2.2.1
  have previousWidth : K=ActualWidth (a-1) := previous.2.1
  have sourceRoom : 3<K := by omega
  have targetRoom : 3<ActualWidth a := by omega
  have genuine : carry (columnSum e K) K=1 ∧
      SeventeenHighGrowingSource (columnSum e K) K bit := by
    rcases history.cases with ⟨g,width,data⟩ | ⟨flatWidth,continuation⟩
    · exact ⟨g,data⟩
    · omega
  obtain ⟨alpha,beta,n,alphaBound,betaBound,nBound,
    qZero,qOne,qTwo,cOne,cTwo,cThree,cHighOne,cHighTwo,cHighThree⟩ :=
      genuine.2
  have admissible := NormalizationBridge.canonical_admissible
    (orbit 196 (a-1)) e K history.earlier
  have actualFourth :
      nextColumns (columnSum e K) K 3=ActualColumns a 3 :=
    (history.columns 3 targetRoom).trans (current.2.2.1 3 targetRoom)
  have emission := folded_emission_overflow
    (columnSum e K) K 3 sourceRoom genuine.1
  have delay := folded_delay_update
    (columnSum e K) K 2 (by omega) admissible.2.2.2.1
  have index : K-1-2=K-3 := by omega
  change extended (columnSum e K) K (K-3)=
    (columnSum e K 2+carry (columnSum e K) (K-1-2))%10 at delay
  rw [index,qTwo,cHighThree] at delay
  rw [actualFourth,delay] at emission
  have digitBound :
      (columnSum e K 3+carry (columnSum e K) 3)%10<10 :=
    Nat.mod_lt _ (by decide)
  have delayedBounds :
      2+bit≤(3+bit+9*beta+n)%10 ∧
      (3+bit+9*beta+n)%10≤4+bit := by
    have cases : beta=0 ∨ beta=1 := by omega
    rcases cases with rfl | rfl <;> omega
  have rawBounds :
      2+bit≤ActualColumns a 3 ∧ ActualColumns a 3≤13+bit := by omega
  have notFourteen : ActualColumns a 3≠14 := by
    intro fourteen
    have residue := held.2.2.1
    rw [fourteen] at residue
    exact residue (by decide)
  exact ⟨rawBounds.1,by omega⟩

end Direct196Nongrowth.ThreeEntryElevenReturnTenFreshHighFourth
