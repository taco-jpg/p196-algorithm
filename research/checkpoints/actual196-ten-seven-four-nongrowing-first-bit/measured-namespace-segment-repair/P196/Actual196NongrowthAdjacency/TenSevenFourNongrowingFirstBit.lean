import P196.Actual196NongrowthAdjacency.TenThreeZeroFourThirteenHistory
import P196.Actual196FourteenSourceNineReturnSlice05
import P196.Actual196BSecondNongrowingRootOneLowFourStepMode

/-! SOURCE_ONLY_UNCOMPILED.
The complementary SAME nongrowing ten/seven/four family forces its first
bit to one. The locally valid growing source of [2,11,15+2*b] is retained:
its actual [11,18] prefix is excluded by one earlier original inverse.
-/
namespace P196.Actual196NongrowthAdjacency.TenSevenFourNongrowingFirstBit
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Actual196TwoFourteenOuterDescent
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FourteenSourceNineReturnSlice
  (growing_prefix_frame nongrowing_eighteen_upper_one_impossible)
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneLowFourStepMode
open P196.Actual196NongrowthAdjacency.TenThreeZeroFourThirteenHistory
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem image_three
    (q : Nat → Nat) (K L : Nat) (d : Nat → Nat)
    (room : 3≤L)
    (columns : ∀ i, i<L → nextColumns q K i=columnSum d L i) :
    wordPrefix (nextColumns q K) 3=wordPrefix (columnSum d L) 3 := by
  change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2]=
    [columnSum d L 0,columnSum d L 1,columnSum d L 2]
  rw [columns 0 (by omega),columns 1 (by omega),columns 2 (by omega)]

theorem actual_eleven_eighteen_impossible
    (t L : Nat) (d : Nat → Nat) (room : 4≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 2=[11,18]) : False := by
  have positive := actual_width_four_positive t L d room can
  obtain ⟨e,K,canE,widthE,columnsE⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d positive can
  let q := columnSum e K
  have ad : Admissible K q := canonical_admissible _ _ _ canE
  change nextWidth q K=L at widthE
  have atMost : nextWidth q K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have image : wordPrefix (nextColumns q K) 2=[11,18] := by
    change [nextColumns q K 0,nextColumns q K 1]=[11,18]
    change [columnSum d L 0,columnSum d L 1]=[11,18] at word
    rw [columnsE 0 (by omega),columnsE 1 (by omega)]
    exact word
  have head : nextColumns q K 0=11 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) image
  have zero := forward_head_gt_ten_nongrowing q K ad (by omega)
  have history := nongrowing_prefix q K 2 [11,18] ad (by omega) zero image
  obtain ⟨a,z,s1,list0,bound0,bit0,reverse0,emit0,tail0⟩ :=
    fourThirteenOld[nongrowing_uncons] history
  obtain ⟨_value0,port0,lower0⟩ := nongrowing_inverse_unique 11 a 0 0 z
    (by decide) (by decide) (by decide) bound0 (by decide) bit0 reverse0 emit0
  have zOne : z=1 := port0
  rw [lower0,zOne] at tail0
  obtain ⟨b,r,s2,list1,bound1,bit1,reverse1,emit1,tail1⟩ :=
    fourThirteenOld[nongrowing_uncons] tail0
  exact nongrowing_eighteen_upper_one_impossible b r bound1 bit1 reverse1 emit1

private theorem one_five_high_growing_impossible
    (b : Nat) (s : List Nat)
    (history : OverflowTail [5,17+b] s 10 1 1) : False := by
  obtain ⟨a,p,s1,list1,bound1,bit1,reverse1,emit1,tail1⟩ :=
    fourThirteenOld[overflow_uncons] history
  obtain ⟨next,nextBit,nextReverse⟩ := tail1.outer_carry
  obtain ⟨value1,lower1⟩ := growing_source_balance 1 4 1 a p next
    (by decide) (by decide) (by decide) bound1 bit1 nextBit
    reverse1 emit1 nextReverse
  rw [lower1,value1] at tail1
  obtain ⟨a2,p2,s2,list2,bound2,bit2,reverse2,emit2,tail2⟩ :=
    fourThirteenOld[overflow_uncons] tail1
  have bound := (growing_output_bounds 4 p (17+b) a2 p2
    bit1 bit2 reverse2 emit2).2
  omega

private theorem actual_one_five_high_impossible
    (t L b : Nat) (d : Nat → Nat) (room : 3≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 3=[1,5,17+b]) : False := by
  have four : 4≤L := by
    apply Classical.byContradiction
    intro narrow
    have first : columnSum d L 0=1 :=
      congrArg (fun xs : List Nat => xs.getD 0 0) word
    have last : columnSum d L 2=17+b :=
      congrArg (fun xs : List Nat => xs.getD 2 0) word
    have reflected := DecimalDigits.columnSum_symmetric d L 0 (by omega)
    rw [show L-1-0=2 by omega] at reflected
    omega
  have positive := actual_width_four_positive t L d four can
  have head : columnSum d L 0=1 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) word
  obtain ⟨e,K,canE,widthE,columnsE,oneE⟩ :=
    actual_head_one_growing_predecessor t L d positive (by omega) can head
  let q := columnSum e K
  have ad : Admissible K q := canonical_admissible _ _ _ canE
  change nextWidth q K=L at widthE
  change DecimalDigits.carry q K=1 at oneE
  have width : K+1=L := by simpa [nextWidth,oneE] using widthE
  have image := (image_three q K L d room columnsE).trans word
  have frame := growing_prefix_frame 1 [5,17+b] q K ad
    (by simpa using (show 3≤K by omega)) oneE image
  exact one_five_high_growing_impossible b _ frame.2

private theorem five_three_high_nongrowing_source
    (b : Nat) (bBit : b<2) (s : List Nat)
    (history : NoOverflow [5,3,12+4*b] s 0 0) :
    s=[2,11,15+2*b] := by
  obtain ⟨a0,z0,s1,list0,bound0,bit0,reverse0,emit0,tail0⟩ :=
    fourThirteenOld[nongrowing_uncons] history
  obtain ⟨value0,port0,lower0⟩ := nongrowing_inverse_unique 5 a0 0 0 z0
    (by decide) (by decide) (by decide) bound0 (by decide) bit0 reverse0 emit0
  have a0Value : a0=2 := value0
  have z0Value : z0=1 := port0
  rw [lower0,z0Value] at tail0
  obtain ⟨a1,z1,s2,list1,bound1,bit1,reverse1,emit1,tail1⟩ :=
    fourThirteenOld[nongrowing_uncons] tail0
  obtain ⟨value1,port1,lower1⟩ := nongrowing_inverse_unique 3 a1 0 1 z1
    (by decide) (by decide) (by decide) bound1 (by decide) bit1 reverse1 emit1
  have a1Value : a1=11 := value1
  have z1Value : z1=1 := port1
  rw [lower1,z1Value] at tail1
  obtain ⟨a2,z2,s3,list2,bound2,bit2,reverse2,emit2,tail2⟩ :=
    fourThirteenOld[nongrowing_uncons] tail1
  have value2 := (nongrowing_inverse_unique (12+4*b) a2 1 1 z2
    (by omega) (by omega) (by omega) bound2 (by decide) bit2 reverse2 emit2).1
  have a2Value : a2=15+2*b := by omega
  cases tail2
  rw [list0,list1,list2,a0Value,a1Value,a2Value]

private theorem two_eleven_high_nongrowing_source
    (b : Nat) (bBit : b<2) (s : List Nat)
    (history : NoOverflow [2,11,15+2*b] s 0 0) :
    s=[1,5,17+b] := by
  obtain ⟨a0,z0,s1,list0,bound0,bit0,reverse0,emit0,tail0⟩ :=
    fourThirteenOld[nongrowing_uncons] history
  obtain ⟨value0,port0,lower0⟩ := nongrowing_inverse_unique 2 a0 0 0 z0
    (by decide) (by decide) (by decide) bound0 (by decide) bit0 reverse0 emit0
  have a0Value : a0=1 := value0
  have z0Value : z0=0 := port0
  rw [lower0,z0Value] at tail0
  obtain ⟨a1,z1,s2,list1,bound1,bit1,reverse1,emit1,tail1⟩ :=
    fourThirteenOld[nongrowing_uncons] tail0
  obtain ⟨value1,port1,lower1⟩ := nongrowing_inverse_unique 11 a1 0 0 z1
    (by decide) (by decide) (by decide) bound1 (by decide) bit1 reverse1 emit1
  have a1Value : a1=5 := value1
  have z1Value : z1=1 := port1
  rw [lower1,z1Value] at tail1
  obtain ⟨a2,z2,s3,list2,bound2,bit2,reverse2,emit2,tail2⟩ :=
    fourThirteenOld[nongrowing_uncons] tail1
  have value2 := (nongrowing_inverse_unique (15+2*b) a2 0 1 z2
    (by omega) (by omega) (by omega) bound2 (by decide) bit2 reverse2 emit2).1
  have a2Value : a2=17+b := by omega
  cases tail2
  rw [list0,list1,list2,a0Value,a1Value,a2Value]

private theorem two_eleven_high_growing_source
    (b : Nat) (bBit : b<2) (s : List Nat)
    (history : OverflowTail [11,15+2*b] s 11 1 1) :
    ∃ r, r<2 ∧ s=[18,6+2*b+9*r] := by
  obtain ⟨a,p,s1,list1,bound1,bit1,reverse1,emit1,tail1⟩ :=
    fourThirteenOld[overflow_uncons] history
  obtain ⟨next,nextBit,nextReverse⟩ := tail1.outer_carry
  have emitted := emit1
  have physical := nextReverse
  simp only [SevenColumn.lowDigit] at emitted
  simp only [SevenColumn.carry] at physical
  have pOne : p=1 := by omega
  have aValue : a=18 := by omega
  rw [aValue,pOne] at tail1
  change OverflowTail [15+2*b] s1 18 1 1 at tail1
  obtain ⟨a2,r,s2,list2,bound2,bit2,reverse2,emit2,tail2⟩ :=
    fourThirteenOld[overflow_uncons] tail1
  obtain ⟨last,lastBit,lastReverse⟩ := tail2.outer_carry
  have emitted2 : 9+(6+2*b)=lowDigit a2 1+lowDigit 18 r := by omega
  obtain ⟨value2,_lower2⟩ := growing_source_balance 9 (6+2*b) 1 a2 r last
    (by omega) (by omega) (by decide) bound2 bit2 lastBit
    reverse2 emitted2 lastReverse
  cases tail2
  refine ⟨r,bit2,?_⟩
  rw [list1,list2,aValue,value2]

private theorem actual_two_eleven_high_impossible
    (t L b : Nat) (d : Nat → Nat) (bBit : b<2) (room : 4≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 3=[2,11,15+2*b]) : False := by
  have positive := actual_width_four_positive t L d room can
  obtain ⟨e,K,canE,widthE,columnsE⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d positive can
  let q := columnSum e K
  have ad : Admissible K q := canonical_admissible _ _ _ canE
  change nextWidth q K=L at widthE
  have atMost : nextWidth q K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have image := (image_three q K L d (by omega) columnsE).trans word
  by_cases zero : DecimalDigits.carry q K=0
  · have same : K=L := by simpa [nextWidth,zero] using widthE
    have history := nongrowing_prefix q K 3 [2,11,15+2*b] ad
      (by omega) zero image
    have sourceWord := two_eleven_high_nongrowing_source b bBit _ history
    exact actual_one_five_high_impossible (t-1) K b e (by omega) canE sourceWord
  · have modeBound := DecimalDigits.carry_bounded q K ad.2.2.1 K (by omega)
    have one : DecimalDigits.carry q K=1 := by omega
    have frame := growing_prefix_frame 2 [11,15+2*b] q K ad
      (by simpa using (show 3≤K by omega)) one image
    have head : q 0=11 := frame.1
    obtain ⟨r,rBit,sourceTail⟩ := two_eleven_high_growing_source b bBit _ frame.2
    change segment q 1 2=[18,6+2*b+9*r] at sourceTail
    have sourceWord : wordPrefix q 3=[11,18,6+2*b+9*r] := by
      change q 0::segment q 1 2=[11,18,6+2*b+9*r]
      rw [head,sourceTail]
    have four : 4≤K := by
      apply Classical.byContradiction
      intro narrow
      have first : columnSum e K 0=11 :=
        congrArg (fun xs : List Nat => xs.getD 0 0) sourceWord
      have last : columnSum e K 2=6+2*b+9*r :=
        congrArg (fun xs : List Nat => xs.getD 2 0) sourceWord
      have reflected := DecimalDigits.columnSum_symmetric e K 0 (by omega)
      rw [show K-1-0=2 by omega] at reflected
      omega
    have firstTwo := congrArg (fun xs : List Nat => xs.take 2) sourceWord
    change wordPrefix (columnSum e K) 2=[11,18] at firstTwo
    exact actual_eleven_eighteen_impossible (t-1) K e four canE firstTwo

theorem actual_five_three_high_impossible
    (t L b : Nat) (d : Nat → Nat) (bBit : b<2) (room : 3≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 3=[5,3,12+4*b]) : False := by
  have four : 4≤L := by
    apply Classical.byContradiction
    intro narrow
    have first : columnSum d L 0=5 :=
      congrArg (fun xs : List Nat => xs.getD 0 0) word
    have last : columnSum d L 2=12+4*b :=
      congrArg (fun xs : List Nat => xs.getD 2 0) word
    have reflected := DecimalDigits.columnSum_symmetric d L 0 (by omega)
    rw [show L-1-0=2 by omega] at reflected
    omega
  have positive := actual_width_four_positive t L d four can
  obtain ⟨e,K,canE,widthE,columnsE⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d positive can
  let q := columnSum e K
  have ad : Admissible K q := canonical_admissible _ _ _ canE
  change nextWidth q K=L at widthE
  have atMost : nextWidth q K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have image := (image_three q K L d room columnsE).trans word
  have zero : DecimalDigits.carry q K=0 := by
    apply Classical.byContradiction
    intro nonzero
    have modeBound := DecimalDigits.carry_bounded q K ad.2.2.1 K (by omega)
    have one : DecimalDigits.carry q K=1 := by omega
    have frame := growing_prefix_frame 5 [3,12+4*b] q K ad
      (by simpa using (show 3≤K by omega)) one image
    obtain ⟨a,p,s1,list1,bound1,bit1,reverse1,emit1,tail1⟩ :=
      fourThirteenOld[overflow_uncons] frame.2
    have bound := (growing_output_bounds 5 1 3 a p
      (by decide) bit1 reverse1 emit1).1
    omega
  have same : K=L := by simpa [nextWidth,zero] using widthE
  have history := nongrowing_prefix q K 3 [5,3,12+4*b] ad (by omega) zero image
  have sourceWord := five_three_high_nongrowing_source b bBit _ history
  exact actual_two_eleven_high_impossible (t-1) K b e bBit (by omega) canE sourceWord

private theorem ten_seven_four_nongrowing_source
    (a b : Nat) (aBit : a<2) (bBit : b<2) (s : List Nat)
    (history : NoOverflow [10,7+9*a,4+9*b] s 0 0) :
    s=[5,3+5*a,10*(1-a)+2+4*b] := by
  obtain ⟨v0,z0,s1,list0,bound0,bit0,reverse0,emit0,tail0⟩ :=
    fourThirteenOld[nongrowing_uncons] history
  obtain ⟨value0,port0,lower0⟩ := nongrowing_inverse_unique 10 v0 0 0 z0
    (by decide) (by decide) (by decide) bound0 (by decide) bit0 reverse0 emit0
  have v0Value : v0=5 := value0
  have z0Value : z0=0 := port0
  rw [lower0,z0Value] at tail0
  obtain ⟨v1,z1,s2,list1,bound1,bit1,reverse1,emit1,tail1⟩ :=
    fourThirteenOld[nongrowing_uncons] tail0
  obtain ⟨value1,port1,lower1⟩ := nongrowing_inverse_unique (7+9*a) v1 0 0 z1
    (by omega) (by omega) (by omega) bound1 (by decide) bit1 reverse1 emit1
  have v1Value : v1=3+5*a := by omega
  have z1Value : z1=1-a := by omega
  rw [lower1,z1Value] at tail1
  obtain ⟨v2,z2,s3,list2,bound2,bit2,reverse2,emit2,tail2⟩ :=
    fourThirteenOld[nongrowing_uncons] tail1
  have value2 := (nongrowing_inverse_unique (4+9*b) v2 0 (1-a) z2
    (by omega) (by omega) (by omega) bound2 (by decide) bit2 reverse2 emit2).1
  have v2Value : v2=10*(1-a)+2+4*b := by omega
  cases tail2
  rw [list0,list1,list2,v0Value,v1Value,v2Value]

theorem refine_supplied_ten_seven_four_nongrowing_first_bit
    (t L a b : Nat) (d e : Nat → Nat) (K : Nat)
    (aBit : a<2) (bBit : b<2) (room : 3≤L)
    (word : wordPrefix (columnSum d L) 3=[10,7+9*a,4+9*b])
    (previous : PreviousColumnRow t L d e K 0) :
    PreviousColumnRow t L d e K 0 ∧ K=L ∧ a=1 ∧
      wordPrefix (columnSum e K) 3=[5,8,2+4*b] := by
  have retained := previous
  obtain ⟨canE,widthE,columnsE,zeroE⟩ := previous
  let q := columnSum e K
  have ad : Admissible K q := canonical_admissible _ _ _ canE
  change nextWidth q K=L at widthE
  change DecimalDigits.carry q K=0 at zeroE
  have same : K=L := by simpa [nextWidth,zeroE] using widthE
  have image := (image_three q K L d room columnsE).trans word
  have history := nongrowing_prefix q K 3 [10,7+9*a,4+9*b] ad
    (by omega) zeroE image
  have sourceWord := ten_seven_four_nongrowing_source a b aBit bBit _ history
  have aOne : a=1 := by
    by_cases zero : a=0
    · have fixedWord : wordPrefix q 3=[5,3,12+4*b] := by
        simpa only [zero] using sourceWord
      exact False.elim (actual_five_three_high_impossible
        (t-1) K b e bBit (by omega) canE fixedWord)
    · omega
  refine ⟨retained,same,aOne,?_⟩
  simpa only [aOne] using sourceWord

#print axioms actual_eleven_eighteen_impossible
#print axioms actual_five_three_high_impossible
#print axioms refine_supplied_ten_seven_four_nongrowing_first_bit
end P196.Actual196NongrowthAdjacency.TenSevenFourNongrowingFirstBit
