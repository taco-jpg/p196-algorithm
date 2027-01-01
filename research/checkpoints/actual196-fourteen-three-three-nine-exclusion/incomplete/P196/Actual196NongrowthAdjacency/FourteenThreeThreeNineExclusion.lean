import P196.Actual196NongrowthAdjacency.C01FinalRowLocal
import P196.Actual196NongrowthAdjacency.TenThreeZeroFourThirteenHistory
import P196.Actual196FourteenSourceNineReturnSlice05
import P196.Actual196BSecondNongrowingRootOneLowFourStepMode

/-! SOURCE_ONLY_UNCOMPILED.
Exclude the actual p=0 prefix retained by native215/218. Every actual step
uses the original predecessor at t-1 and its exact width and column map.
The exceptional nine/one/one inverse is the original native111 private
theorem, imported by its exact owner; no scalar inverse is reproved.
-/
namespace P196.Actual196NongrowthAdjacency.FourteenThreeThreeNineExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Actual196TwoFourteenOuterDescent
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FourteenSourceNineReturnSlice (growing_prefix_frame)
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneLowFourStepMode
open P196.Actual196NongrowthAdjacency.TenThreeZeroFourThirteenHistory
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "fourteenThreeNineOld[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.C01FinalRowLocal
  let owner := `P196.Actual196NongrowthAdjacency.C01FinalRowLocal
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

private theorem actual_one_fifteen_impossible
    (t W : Nat) (d : Nat → Nat) (room : 4≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 2=[1,15]) : False := by
  have positive := actual_width_four_positive t W d room can
  have head : columnSum d W 0=1 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) word
  obtain ⟨e,K,canE,widthE,columnsE,oneE⟩ :=
    actual_head_one_growing_predecessor t W d positive (by omega) can head
  let q := columnSum e K
  have ad : Admissible K q := canonical_admissible _ _ _ canE
  change nextWidth q K=W at widthE
  change DecimalDigits.carry q K=1 at oneE
  have growth : K+1=W := by simpa [nextWidth,oneE] using widthE
  have image : wordPrefix (nextColumns q K) 2=[1,15] := by
    change [nextColumns q K 0,nextColumns q K 1]=[1,15]
    change [columnSum d W 0,columnSum d W 1]=[1,15] at word
    rw [columnsE 0 (by omega),columnsE 1 (by omega)]
    exact word
  have frame := growing_prefix_frame 1 [15] q K ad
    (by change 2≤K; omega) oneE image
  obtain ⟨a,z,s,list,bound,bit,reverse,emit,tail⟩ :=
    fourThirteenOld[overflow_uncons] frame.2
  have upper := (growing_output_bounds 1 1 15 a z
    (by decide) bit reverse emit).2
  omega

private theorem three_ten_fifteen_six_growing_impossible
    (s : List Nat) (history : OverflowTail [10,15,6] s 12 1 1) : False := by
  obtain ⟨a,p,s1,list1,bound1,bit1,reverse1,emit1,tail1⟩ :=
    fourThirteenOld[overflow_uncons] history
  obtain ⟨next1,nextBit1,nextReverse1⟩ := tail1.outer_carry
  obtain ⟨value1,lower1⟩ := growing_source_balance 3 7 1 a p next1
    (by decide) (by decide) (by decide) bound1 bit1 nextBit1
    reverse1 emit1 nextReverse1
  rw [lower1,value1] at tail1
  obtain ⟨b,z,s2,list2,bound2,bit2,reverse2,emit2,tail2⟩ :=
    fourThirteenOld[overflow_uncons] tail1
  obtain ⟨next2,nextBit2,nextReverse2⟩ := tail2.outer_carry
  obtain ⟨value2,lower2⟩ := growing_source_balance 7 8 p b z next2
    (by decide) (by decide) bit1 bound2 bit2 nextBit2
    reverse2 emit2 nextReverse2
  rw [lower2,value2] at tail2
  obtain ⟨c,r,s3,list3,bound3,bit3,reverse3,emit3,tail3⟩ :=
    fourThirteenOld[overflow_uncons] tail2
  have lower := (growing_output_bounds 8 z 6 c r
    bit2 bit3 reverse3 emit3).1
  omega

private theorem three_ten_fifteen_six_nongrowing_source
    (s : List Nat) (history : NoOverflow [3,10,15,6] s 0 0) :
    s=[1,15,7,3] := by
  obtain ⟨a0,z0,s1,list0,bound0,bit0,reverse0,emit0,tail0⟩ :=
    fourThirteenOld[nongrowing_uncons] history
  obtain ⟨value0,port0,lower0⟩ := nongrowing_inverse_unique 3 a0 0 0 z0
    (by decide) (by decide) (by decide) bound0 (by decide) bit0 reverse0 emit0
  have a0Value : a0=1 := value0
  have z0Value : z0=1 := port0
  rw [lower0,z0Value] at tail0
  obtain ⟨a1,z1,s2,list1,bound1,bit1,reverse1,emit1,tail1⟩ :=
    fourThirteenOld[nongrowing_uncons] tail0
  obtain ⟨value1,port1,lower1⟩ := nongrowing_inverse_unique 10 a1 0 1 z1
    (by decide) (by decide) (by decide) bound1 (by decide) bit1 reverse1 emit1
  have a1Value : a1=15 := value1
  have z1Value : z1=0 := port1
  rw [lower1,z1Value] at tail1
  obtain ⟨a2,z2,s3,list2,bound2,bit2,reverse2,emit2,tail2⟩ :=
    fourThirteenOld[nongrowing_uncons] tail1
  obtain ⟨value2,port2,lower2⟩ := nongrowing_inverse_unique 15 a2 1 0 z2
    (by decide) (by decide) (by decide) bound2 (by decide) bit2 reverse2 emit2
  have a2Value : a2=7 := value2
  have z2Value : z2=0 := port2
  rw [lower2,z2Value] at tail2
  obtain ⟨a3,z3,s4,list3,bound3,bit3,reverse3,emit3,tail3⟩ :=
    fourThirteenOld[nongrowing_uncons] tail2
  obtain ⟨value3,port3,lower3⟩ := nongrowing_inverse_unique 6 a3 0 0 z3
    (by decide) (by decide) (by decide) bound3 (by decide) bit3 reverse3 emit3
  have a3Value : a3=3 := value3
  cases tail3
  rw [list0,list1,list2,list3,a0Value,a1Value,a2Value,a3Value]

private theorem seven_one_eleven_fourteen_nongrowing_source
    (s : List Nat) (history : NoOverflow [7,1,11,14] s 0 0) :
    s=[3,10,15,6] := by
  obtain ⟨a0,z0,s1,list0,bound0,bit0,reverse0,emit0,tail0⟩ :=
    fourThirteenOld[nongrowing_uncons] history
  obtain ⟨value0,port0,lower0⟩ := nongrowing_inverse_unique 7 a0 0 0 z0
    (by decide) (by decide) (by decide) bound0 (by decide) bit0 reverse0 emit0
  have a0Value : a0=3 := value0
  have z0Value : z0=1 := port0
  rw [lower0,z0Value] at tail0
  obtain ⟨a1,z1,s2,list1,bound1,bit1,reverse1,emit1,tail1⟩ :=
    fourThirteenOld[nongrowing_uncons] tail0
  obtain ⟨value1,port1,lower1⟩ := nongrowing_inverse_unique 1 a1 0 1 z1
    (by decide) (by decide) (by decide) bound1 (by decide) bit1 reverse1 emit1
  have a1Value : a1=10 := value1
  have z1Value : z1=1 := port1
  rw [lower1,z1Value] at tail1
  obtain ⟨a2,z2,s3,list2,bound2,bit2,reverse2,emit2,tail2⟩ :=
    fourThirteenOld[nongrowing_uncons] tail1
  obtain ⟨value2,port2,lower2⟩ := nongrowing_inverse_unique 11 a2 1 1 z2
    (by decide) (by decide) (by decide) bound2 (by decide) bit2 reverse2 emit2
  have a2Value : a2=15 := value2
  have z2Value : z2=0 := port2
  rw [lower2,z2Value] at tail2
  obtain ⟨a3,z3,s4,list3,bound3,bit3,reverse3,emit3,tail3⟩ :=
    fourThirteenOld[nongrowing_uncons] tail2
  obtain ⟨value3,port3,lower3⟩ := nongrowing_inverse_unique 14 a3 1 0 z3
    (by decide) (by decide) (by decide) bound3 (by decide) bit3 reverse3 emit3
  have a3Value : a3=6 := value3
  cases tail3
  rw [list0,list1,list2,list3,a0Value,a1Value,a2Value,a3Value]

private theorem fourteen_three_three_nine_nongrowing_source
    (s : List Nat) (history : NoOverflow [14,3,3,9] s 0 0) :
    s=[7,1,11,14] := by
  obtain ⟨a0,z0,s1,list0,bound0,bit0,reverse0,emit0,tail0⟩ :=
    fourThirteenOld[nongrowing_uncons] history
  obtain ⟨value0,port0,lower0⟩ := nongrowing_inverse_unique 14 a0 0 0 z0
    (by decide) (by decide) (by decide) bound0 (by decide) bit0 reverse0 emit0
  have a0Value : a0=7 := value0
  have z0Value : z0=0 := port0
  rw [lower0,z0Value] at tail0
  obtain ⟨a1,z1,s2,list1,bound1,bit1,reverse1,emit1,tail1⟩ :=
    fourThirteenOld[nongrowing_uncons] tail0
  obtain ⟨value1,port1,lower1⟩ := nongrowing_inverse_unique 3 a1 0 0 z1
    (by decide) (by decide) (by decide) bound1 (by decide) bit1 reverse1 emit1
  have a1Value : a1=1 := value1
  have z1Value : z1=1 := port1
  rw [lower1,z1Value] at tail1
  obtain ⟨a2,z2,s3,list2,bound2,bit2,reverse2,emit2,tail2⟩ :=
    fourThirteenOld[nongrowing_uncons] tail1
  obtain ⟨value2,port2,lower2⟩ := nongrowing_inverse_unique 3 a2 0 1 z2
    (by decide) (by decide) (by decide) bound2 (by decide) bit2 reverse2 emit2
  have a2Value : a2=11 := value2
  have z2Value : z2=1 := port2
  rw [lower2,z2Value] at tail2
  obtain ⟨a3,z3,s4,list3,bound3,bit3,reverse3,emit3,tail3⟩ :=
    fourThirteenOld[nongrowing_uncons] tail2
  obtain ⟨value3,port3,lower3⟩ :=
    fourteenThreeNineOld[nine_one_one_ports] a3 z3 bound3 bit3 reverse3 emit3
  have a3Value : a3=14 := value3
  cases tail3
  rw [list0,list1,list2,list3,a0Value,a1Value,a2Value,a3Value]

theorem actual_three_ten_fifteen_six_impossible
    (t W : Nat) (d : Nat → Nat) (room : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 4=[3,10,15,6]) : False := by
  have positive := actual_width_four_positive t W d (by omega) can
  obtain ⟨e,K,canE,widthE,columnsE⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t W d positive can
  let q := columnSum e K
  have ad : Admissible K q := canonical_admissible _ _ _ canE
  change nextWidth q K=W at widthE
  have atMost : nextWidth q K≤K+1 := by unfold nextWidth; split <;> omega
  have image := (fourThirteenOld[image_four] q K W d (by omega) columnsE).trans word
  by_cases zero : DecimalDigits.carry q K=0
  · have same : K=W := by simpa [nextWidth,zero] using widthE
    have history := nongrowing_prefix q K 4 [3,10,15,6] ad (by omega) zero image
    have sourceWord := three_ten_fifteen_six_nongrowing_source _ history
    have firstTwo := congrArg (fun xs : List Nat => xs.take 2) sourceWord
    change wordPrefix (columnSum e K) 2=[1,15] at firstTwo
    exact actual_one_fifteen_impossible (t-1) K e (by omega) canE firstTwo
  · have bit := DecimalDigits.carry_bounded q K ad.2.2.1 K (Nat.le_refl K)
    have one : DecimalDigits.carry q K=1 := by omega
    have frame := growing_prefix_frame 3 [10,15,6] q K ad
      (by change 4≤K; omega) one image
    exact three_ten_fifteen_six_growing_impossible _ frame.2

theorem actual_seven_one_eleven_fourteen_impossible
    (t W : Nat) (d : Nat → Nat) (room : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 4=[7,1,11,14]) : False := by
  have positive := actual_width_four_positive t W d (by omega) can
  obtain ⟨e,K,canE,widthE,columnsE⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t W d positive can
  let q := columnSum e K
  have ad : Admissible K q := canonical_admissible _ _ _ canE
  change nextWidth q K=W at widthE
  have atMost : nextWidth q K≤K+1 := by unfold nextWidth; split <;> omega
  have image := (fourThirteenOld[image_four] q K W d (by omega) columnsE).trans word
  have zero : DecimalDigits.carry q K=0 := by
    apply Classical.byContradiction
    intro nonzero
    have bit := DecimalDigits.carry_bounded q K ad.2.2.1 K (Nat.le_refl K)
    have one : DecimalDigits.carry q K=1 := by omega
    have frame := growing_prefix_frame 7 [1,11,14] q K ad
      (by change 4≤K; omega) one image
    obtain ⟨a,z,s,list,bound,port,reverse,emit,tail⟩ :=
      fourThirteenOld[overflow_uncons] frame.2
    have lower := (growing_output_bounds 7 1 1 a z
      (by decide) port reverse emit).1
    omega
  have same : K=W := by simpa [nextWidth,zero] using widthE
  have history := nongrowing_prefix q K 4 [7,1,11,14] ad (by omega) zero image
  have sourceWord := seven_one_eleven_fourteen_nongrowing_source _ history
  exact actual_three_ten_fifteen_six_impossible (t-1) K e (by omega) canE sourceWord

theorem actual_fourteen_three_three_nine_impossible
    (t W : Nat) (d : Nat → Nat) (room : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 4=[14,3,3,9]) : False := by
  have positive := actual_width_four_positive t W d (by omega) can
  obtain ⟨e,K,canE,widthE,columnsE⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t W d positive can
  let q := columnSum e K
  have ad : Admissible K q := canonical_admissible _ _ _ canE
  change nextWidth q K=W at widthE
  have image := (fourThirteenOld[image_four] q K W d (by omega) columnsE).trans word
  have head : nextColumns q K 0=14 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) image
  have zero := forward_head_gt_ten_nongrowing q K ad (by omega)
  have same : K=W := by simpa [nextWidth,zero] using widthE
  have history := nongrowing_prefix q K 4 [14,3,3,9] ad (by omega) zero image
  have sourceWord := fourteen_three_three_nine_nongrowing_source _ history
  exact actual_seven_one_eleven_fourteen_impossible (t-1) K e (by omega) canE sourceWord

#print axioms actual_three_ten_fifteen_six_impossible
#print axioms actual_seven_one_eleven_fourteen_impossible
#print axioms actual_fourteen_three_three_nine_impossible
end P196.Actual196NongrowthAdjacency.FourteenThreeThreeNineExclusion
