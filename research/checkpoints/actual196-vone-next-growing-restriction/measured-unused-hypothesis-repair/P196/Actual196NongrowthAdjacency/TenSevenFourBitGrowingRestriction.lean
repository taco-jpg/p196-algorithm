import P196.Actual196NongrowthAdjacency.ElevenEightSixSevenBitsExclusion
import P196.Actual196FourteenSourceNineReturnSlice05

/-! SOURCE_ONLY_UNCOMPILED.
Necessary restrictions on the SAME growing predecessor of the surviving
v=1 source family. The nongrowing alternative is not excluded here.
-/
namespace P196.Actual196NongrowthAdjacency.TenSevenFourBitGrowingRestriction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Actual196TwoFourteenOuterDescent
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196FourteenSourceNineReturnSlice
open P196.Actual196NongrowthAdjacency.TenThreeZeroFourThirteenHistory
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem ten_seven_four_bit_growing_tail
    (a b c w V : Nat) (aBit : a<2) (bBit : b<2) (s : List Nat)
    (history : OverflowTail [7+9*a,4+9*b,6+w+9*c,V] s 9 0 1) :
    a=0 ∧ b=1 ∧ (c=1 → w=0) ∧
      ∃ p rest, p<2 ∧ s=17::(5+9*p)::rest ∧
        OverflowTail [6+w+9*c,V] rest (5+9*p) p p := by
  have _retainedABit := aBit
  obtain ⟨x,r,s1,word1,xBound,rBit,reverse1,emitted1,tail1⟩ :=
    fourThirteenOld[overflow_uncons] history
  have rOne : r=1 := by
    simp only [SevenColumn.carry] at reverse1
    omega
  obtain ⟨next1,next1Bit,nextReverse1⟩ := tail1.outer_carry
  have firstEmission := emitted1
  have firstReverse := nextReverse1
  rw [rOne] at firstEmission firstReverse
  have aZero : a=0 := by
    simp only [SevenColumn.lowDigit] at firstEmission
    omega
  have xValue : x=17 := by
    simp only [SevenColumn.lowDigit,SevenColumn.carry] at firstEmission firstReverse
    omega
  have lower1 : SevenColumn.carry x 0=1 := by
    simp only [xValue,SevenColumn.carry]
  rw [lower1,xValue,rOne] at tail1
  obtain ⟨y,p,rest,word2,yBound,pBit,reverse2,emitted2,tail2⟩ :=
    fourThirteenOld[overflow_uncons] tail1
  have bound2 := (growing_output_bounds 8 1 (4+9*b) y p
    (by decide) pBit reverse2 emitted2).1
  have bOne : b=1 := by omega
  have secondEmission : 8+5=lowDigit y 1+lowDigit 17 p := by
    simpa only [bOne] using emitted2
  obtain ⟨next2,next2Bit,nextReverse2⟩ := tail2.outer_carry
  obtain ⟨yValue,lower2⟩ := growing_source_balance 8 5 1 y p next2
    (by decide) (by decide) (by decide) yBound pBit next2Bit
    reverse2 secondEmission nextReverse2
  rw [lower2,yValue] at tail2
  have retainedTail := tail2
  obtain ⟨z,q,rest3,word3,zBound,qBit,reverse3,emitted3,tail3⟩ :=
    fourThirteenOld[overflow_uncons] tail2
  have bound3 := (growing_output_bounds 5 p (6+w+9*c) z q
    pBit qBit reverse3 emitted3).2
  have cOne : c=1 → w=0 := by
    intro hc
    omega
  refine ⟨aZero,bOne,cOne,p,rest,pBit,?_,retainedTail⟩
  rw [word1,word2,xValue,yValue]

def NextGrowingHistory
    (t L a b c w V : Nat) (d e : Nat → Nat) (K : Nat) : Prop :=
  Canonical (orbit 196 t) d L ∧ 6≤L ∧
  a<2 ∧ b<2 ∧ c<2 ∧ w<2 ∧
  wordPrefix (columnSum d L) 5=[10,7+9*a,4+9*b,6+w+9*c,V] ∧
  PreviousColumnRow t L d e K 1 ∧ K+1=L ∧
  a=0 ∧ b=1 ∧ (c=1 → w=0) ∧ columnSum e K 0=9 ∧
  OverflowTail [7+9*a,4+9*b,6+w+9*c,V]
    (segment (columnSum e K) 1 4) 9 0 1 ∧
  ∃ p rest, p<2 ∧ wordPrefix (columnSum e K) 3=[9,17,5+9*p] ∧
    segment (columnSum e K) 1 4=17::(5+9*p)::rest ∧
    OverflowTail [6+w+9*c,V] rest (5+9*p) p p

theorem refine_supplied_ten_seven_four_growing_history
    (t L a b c w V : Nat) (d e : Nat → Nat) (K : Nat)
    (aBit : a<2) (bBit : b<2) (cBit : c<2) (wBit : w<2)
    (room : 6≤L) (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=[10,7+9*a,4+9*b,6+w+9*c,V])
    (previous : PreviousColumnRow t L d e K 1) :
    NextGrowingHistory t L a b c w V d e K := by
  have retained := previous
  obtain ⟨canE,widthE,columnsE,oneE⟩ := previous
  let q := columnSum e K
  have ad : Admissible K q := canonical_admissible _ _ _ canE
  change nextWidth q K=L at widthE
  change DecimalDigits.carry q K=1 at oneE
  have width : K+1=L := by simpa [nextWidth,oneE] using widthE
  have image := (fourThirteenOld[image_five] q K L d (by omega) columnsE).trans word
  have frame := growing_prefix_frame 10 [7+9*a,4+9*b,6+w+9*c,V]
    q K ad (by simpa using (show 5≤K by omega)) oneE image
  have head : q 0=9 := frame.1
  have tail : OverflowTail [7+9*a,4+9*b,6+w+9*c,V]
      (segment q 1 4) 9 0 1 := frame.2
  obtain ⟨aZero,bOne,cOne,p,rest,pBit,sourceTail,restTail⟩ :=
    ten_seven_four_bit_growing_tail a b c w V aBit bBit _ tail
  have first : q 1=17 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) sourceTail
  have second : q 2=5+9*p :=
    congrArg (fun xs : List Nat => xs.getD 1 0) sourceTail
  have sourcePrefix : wordPrefix q 3=[9,17,5+9*p] := by
    change [q 0,q 1,q 2]=[9,17,5+9*p]
    rw [head,first,second]
  exact ⟨can,room,aBit,bBit,cBit,wBit,word,retained,width,aZero,bOne,cOne,
    head,tail,p,rest,pBit,sourcePrefix,sourceTail,restTail⟩

#print axioms ten_seven_four_bit_growing_tail
#print axioms refine_supplied_ten_seven_four_growing_history
end P196.Actual196NongrowthAdjacency.TenSevenFourBitGrowingRestriction
