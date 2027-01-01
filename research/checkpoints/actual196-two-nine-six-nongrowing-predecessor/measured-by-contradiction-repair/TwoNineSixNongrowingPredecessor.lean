import P196.Actual196FourteenSourceEighteenZeroReturnStructure
import P196.Actual196FourteenSourceNineReturnSlice05
import P196.Actual196BSecondNongrowingRootOneLowReturnObstruction
import P196.Actual196TwoFourteenOuterDescent

/-! SOURCE_ONLY_UNCOMPILED.
An actual [2,9,6] row of own width at least four has only a nongrowing
incoming mode. The supplied-row endpoint preserves the original e/K,
clock and full column map. The hypothetical growing source [11,16,9]
uses the original terminal reverse port and the accepted [11,16] cut.
-/
namespace P196.Actual196NongrowthAdjacency.TwoNineSixNongrowingPredecessor
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Actual196TwoFourteenOuterDescent (PreviousColumnRow)
open Actual196FourteenSourceEighteenZeroReturn
  (overflow_uncons actual_width_four_positive)
open Actual196FourteenSourceNineReturnSlice
  (growing_prefix_frame actual_eleven_sixteen_impossible)
open Actual196BSecondNongrowingRootOneGrowingRestriction
  (growing_source_balance)
open Actual196BSecondNongrowingRootOneLowReturnObstruction
  (growing_minus_one_balance)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem two_nine_six_growing_source
    (s : List Nat) (history : OverflowTail [9,6] s 11 1 1) :
    s=[16,9] ∧ OverflowTail [] [] 9 1 0 := by
  obtain ⟨A,a,sA,listA,hA,aBit,outer,second,tailA⟩ := overflow_uncons history
  obtain ⟨B,b,sB,listB,hB,bBit,reverseA,third,tailB⟩ := overflow_uncons tailA
  have balanceA := growing_source_balance 2 7 1 A a b
    (by decide) (by decide) (by decide) hA aBit bBit outer second reverseA
  rw [balanceA.2,balanceA.1] at third
  rw [balanceA.1] at reverseA
  have minusOne := growing_minus_one_balance 7 a B b
    (by decide) aBit hB bBit reverseA third
  have valueA : A=16 := by rw [balanceA.1,minusOne.1]
  have empty : sB=[] := by cases tailB; rfl
  have list : s=[16,9] := by rw [listA,listB,empty,valueA,minusOne.2.2.1]
  rw [balanceA.2,minusOne.2.2.2] at tailB
  rw [empty,minusOne.2.1,minusOne.2.2.1] at tailB
  exact ⟨list,tailB⟩

theorem refine_supplied_two_nine_six_nongrowing
    (t W mode : Nat) (d e : Nat → Nat) (K : Nat)
    (room : 4≤W) (word : wordPrefix (columnSum d W) 3=[2,9,6])
    (previous : PreviousColumnRow t W d e K mode) :
    mode=0 ∧ PreviousColumnRow t W d e K 0 ∧ K=W := by
  have original := previous
  obtain ⟨canE,width,columns,modeE⟩ := previous
  let q := columnSum e K
  have adE : Admissible K q := canonical_admissible _ _ _ canE
  change nextWidth q K=W at width
  change (∀ i, i<W → nextColumns q K i=columnSum d W i) at columns
  change DecimalDigits.carry q K=mode at modeE
  by_cases zero : mode=0
  · have same : PreviousColumnRow t W d e K 0 := by
      simpa only [zero] using original
    have equalWidth : K=W := by simpa [nextWidth,modeE,zero] using width
    exact ⟨zero,same,equalWidth⟩
  · have modeBound := DecimalDigits.carry_bounded q K adE.2.2.1 K (by omega)
    rw [modeE] at modeBound
    have one : mode=1 := by omega
    have growing : DecimalDigits.carry q K=1 := modeE.trans one
    have growingWidth : K+1=W := by simpa [nextWidth,growing] using width
    have image : wordPrefix (nextColumns q K) 3=[2,9,6] := by
      change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2]=_
      rw [columns 0 (by omega),columns 1 (by omega),columns 2 (by omega)]
      change [columnSum d W 0,columnSum d W 1,columnSum d W 2]=[2,9,6] at word
      exact word
    obtain ⟨head,tail⟩ := growing_prefix_frame 2 [9,6] q K adE
      (by change 3≤K; omega) growing image
    change q 0=11 at head
    change OverflowTail [9,6] (segment q 1 2) 11 1 1 at tail
    obtain ⟨tailWord,_terminalReverse⟩ := two_nine_six_growing_source _ tail
    have second : q 1=16 := congrArg (fun xs : List Nat => xs.getD 0 0) tailWord
    have third : q 2=9 := congrArg (fun xs : List Nat => xs.getD 1 0) tailWord
    have sourceRoom : 4≤K := by
      apply Classical.byContradiction
      intro small
      have reflected := adE.2.2.2.1 0 (by omega)
      rw [show K-1-0=2 by omega,head,third] at reflected
      omega
    have forbidden : wordPrefix (columnSum e K) 2=[11,16] := by
      change [q 0,q 1]=[11,16]
      rw [head,second]
    exact False.elim (actual_eleven_sixteen_impossible
      (t-1) K e sourceRoom canE forbidden)

theorem actual_two_nine_six_nongrowing_predecessor
    (t W : Nat) (d : Nat → Nat)
    (room : 4≤W) (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 3=[2,9,6]) :
    ∃ e K, PreviousColumnRow t W d e K 0 ∧ K=W := by
  have positive := actual_width_four_positive t W d room can
  obtain ⟨e,K,canE,width,columns⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t W d positive can
  have supplied : PreviousColumnRow t W d e K
      (DecimalDigits.carry (columnSum e K) K) := ⟨canE,width,columns,rfl⟩
  obtain ⟨_mode,same,equalWidth⟩ :=
    refine_supplied_two_nine_six_nongrowing t W
      (DecimalDigits.carry (columnSum e K) K) d e K room word supplied
  exact ⟨e,K,same,equalWidth⟩

#print axioms refine_supplied_two_nine_six_nongrowing
#print axioms actual_two_nine_six_nongrowing_predecessor
end P196.Actual196NongrowthAdjacency.TwoNineSixNongrowingPredecessor
