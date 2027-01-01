import P196.Actual196NongrowthAdjacency.ElevenEightSixSevenBitsExclusion
import P196.Actual196FourteenSourceNineReturnSlice05

/-! SOURCE_ONLY_UNCOMPILED.
Five-column coupling for the SAME nongrowing / growing predecessors of
the surviving v=1 family. Both original full predecessor relations are
retained. This packet alone does not assert that either mode exists.
-/
namespace P196.Actual196NongrowthAdjacency.TenSixteenThirteenNongrowingGrowingHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Actual196TwoFourteenOuterDescent
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FourteenSourceNineReturnSlice
open P196.Actual196NongrowthAdjacency.TenThreeZeroFourThirteenHistory
open P196.Actual196NongrowthAdjacency.ElevenEightSixSevenBitsExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem ten_sixteen_thirteen_nongrowing_source
    (w c u z : Nat) (wBit : w<2) (cBit : c<2)
    (uBit : u<2) (zBit : z<2) (s : List Nat)
    (history : NoOverflow
      [10,16,13,6+w+9*c,1+w+u+9*z] s 0 0) :
    s=[5,8,6,10+(6+w+9*c)/2,
      10*((6+w+9*c)%2)+(w+u+9*z)/2] := by
  obtain ⟨a0,r0,s1,list0,bound0,bit0,reverse0,emit0,tail0⟩ :=
    fourThirteenOld[nongrowing_uncons] history
  obtain ⟨value0,port0,lower0⟩ := nongrowing_inverse_unique 10 a0 0 0 r0
    (by decide) (by decide) (by decide) bound0 (by decide) bit0 reverse0 emit0
  have a0Value : a0=5 := value0
  have r0Value : r0=0 := port0
  rw [lower0,r0Value] at tail0
  obtain ⟨a1,r1,s2,list1,bound1,bit1,reverse1,emit1,tail1⟩ :=
    fourThirteenOld[nongrowing_uncons] tail0
  obtain ⟨value1,port1,lower1⟩ := nongrowing_inverse_unique 16 a1 0 0 r1
    (by decide) (by decide) (by decide) bound1 (by decide) bit1 reverse1 emit1
  have a1Value : a1=8 := value1
  have r1Value : r1=0 := port1
  rw [lower1,r1Value] at tail1
  obtain ⟨a2,r2,s3,list2,bound2,bit2,reverse2,emit2,tail2⟩ :=
    fourThirteenOld[nongrowing_uncons] tail1
  obtain ⟨value2,port2,lower2⟩ := nongrowing_inverse_unique 13 a2 0 0 r2
    (by decide) (by decide) (by decide) bound2 (by decide) bit2 reverse2 emit2
  have a2Value : a2=6 := value2
  have r2Value : r2=1 := port2
  rw [lower2,r2Value] at tail2
  obtain ⟨a3,r3,s4,list3,bound3,bit3,reverse3,emit3,tail3⟩ :=
    fourThirteenOld[nongrowing_uncons] tail2
  obtain ⟨value3,port3,lower3⟩ :=
    nongrowing_inverse_unique (6+w+9*c) a3 0 1 r3
      (by omega) (by omega) (by omega)
      bound3 (by decide) bit3 reverse3 emit3
  have a3Value : a3=10+(6+w+9*c)/2 := value3
  have r3Value : r3=(6+w+9*c)%2 := port3
  rw [lower3,r3Value] at tail3
  obtain ⟨a4,r4,s5,list4,bound4,bit4,reverse4,emit4,tail4⟩ :=
    fourThirteenOld[nongrowing_uncons] tail3
  have value4 := (nongrowing_inverse_unique (1+w+u+9*z)
    a4 1 ((6+w+9*c)%2) r4
      (by omega) (by omega) (by omega)
      bound4 (by decide) bit4 reverse4 emit4).1
  have a4Value : a4=10*((6+w+9*c)%2)+(w+u+9*z)/2 := by omega
  cases tail4
  rw [list0,list1,list2,list3,list4,
    a0Value,a1Value,a2Value,a3Value,a4Value]

theorem five_eight_six_growing_fifth_restriction
    (w c u z : Nat) (wBit : w<2) (cBit : c<2)
    (uBit : u<2) (zBit : z<2) (order : u≤w)
    (s : List Nat)
    (history : OverflowTail
      [8,6,10+(6+w+9*c)/2,
        10*((6+w+9*c)%2)+(w+u+9*z)/2] s 14 1 1) :
    c=0 ∧ w=0 ∧ u=0 ∧
      ∃ p, p<2 ∧ s=[3+9*p,3,9,10+4*z] := by
  have _retainedCB := cBit
  have _retainedUB := uBit
  obtain ⟨a,p,s1,list1,bound1,bit1,reverse1,emit1,tail1⟩ :=
    fourThirteenOld[overflow_uncons] history
  obtain ⟨next1,nextBit1,nextReverse1⟩ := tail1.outer_carry
  obtain ⟨value1,lower1⟩ := growing_source_balance 5 3 1 a p next1
    (by decide) (by decide) (by decide) bound1 bit1 nextBit1
    reverse1 emit1 nextReverse1
  rw [lower1,value1] at tail1
  obtain ⟨a2,q,s2,list2,bound2,bit2,reverse2,emit2,tail2⟩ :=
    fourThirteenOld[overflow_uncons] tail1
  obtain ⟨next2,nextBit2,nextReverse2⟩ := tail2.outer_carry
  obtain ⟨value2,lower2⟩ := growing_source_balance 3 3 p a2 q next2
    (by decide) (by decide) bit1 bound2 bit2 nextBit2
    reverse2 emit2 nextReverse2
  rw [lower2,value2] at tail2
  obtain ⟨a3,r,s3,list3,bound3,bit3,reverse3,emit3,tail3⟩ :=
    fourThirteenOld[overflow_uncons] tail2
  have upper := (growing_output_bounds 3 q
    (10+(6+w+9*c)/2) a3 r bit2 bit3 reverse3 emit3).2
  have cZero : c=0 := by omega
  have thirdValue : 10+(6+w+9*c)/2=13 := by omega
  rw [thirdValue] at emit3
  obtain ⟨qZero,rOne,a3Nine,_lower3⟩ :=
    growingSevenTailOld[growing_top_output_ports] 3 q a3 r
      (by decide) (by decide) bit2 bound3 bit3 reverse3 emit3
  rw [qZero,a3Nine,rOne] at tail3
  change OverflowTail
    [10*((6+w+9*c)%2)+(w+u+9*z)/2] s3 9 0 1 at tail3
  obtain ⟨last,lastPort,s4,list4,lastBound,lastBit,
      lastReverse,lastEmit,tail4⟩ :=
    fourThirteenOld[overflow_uncons] tail3
  have lastPortOne : lastPort=1 := by
    simp only [SevenColumn.carry] at lastReverse
    omega
  have emitted := lastEmit
  rw [lastPortOne] at emitted
  change 10*((6+w+9*c)%2)+(w+u+9*z)/2=last%10 at emitted
  have digitBound : last%10<10 := Nat.mod_lt last (by decide)
  have parity : (6+w+9*c)%2=w := by omega
  have wZero : w=0 := by omega
  have uZero : u=0 := by omega
  have fifthValue :
      10*((6+w+9*c)%2)+(w+u+9*z)/2=4*z := by omega
  rw [fifthValue] at emitted
  obtain ⟨next,lastNextBit,lastNextReverse⟩ := tail4.outer_carry
  have physicalReverse := lastNextReverse
  rw [lastPortOne] at physicalReverse
  have lastValue : last=10+4*z := by
    simp only [SevenColumn.carry] at physicalReverse
    omega
  cases tail4
  refine ⟨cZero,wZero,uZero,p,bit1,?_⟩
  rw [list1,list2,list3,list4,value1,value2,qZero,a3Nine,lastValue]

def NongrowingGrowingHistory
    (t L w c u z : Nat) (d e f : Nat → Nat) (K J : Nat) : Prop :=
  PreviousColumnRow t L d e K 0 ∧
  PreviousColumnRow (t-1) K e f J 1 ∧
  Canonical (orbit 196 t) d L ∧ 6≤L ∧
  w<2 ∧ c<2 ∧ u<2 ∧ z<2 ∧ u≤w ∧
  wordPrefix (columnSum d L) 5=
    [10,16,13,6+w+9*c,1+w+u+9*z] ∧
  K=L ∧ J+1=K ∧ c=0 ∧ w=0 ∧ u=0 ∧
  wordPrefix (columnSum e K) 5=[5,8,6,13,4*z] ∧
  NoOverflow [10,16,13,6+w+9*c,1+w+u+9*z]
    (wordPrefix (columnSum e K) 5) 0 0 ∧
  ∃ p, p<2 ∧
    wordPrefix (columnSum f J) 5=[14,3+9*p,3,9,10+4*z] ∧
    OverflowTail [8,6,13,4*z]
      (segment (columnSum f J) 1 4) 14 1 1

theorem refine_supplied_ten_sixteen_thirteen_nongrowing_growing_history
    (t L w c u z : Nat) (d e f : Nat → Nat) (K J : Nat)
    (wBit : w<2) (cBit : c<2) (uBit : u<2) (zBit : z<2)
    (order : u≤w) (room : 6≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=
      [10,16,13,6+w+9*c,1+w+u+9*z])
    (previous : PreviousColumnRow t L d e K 0)
    (earlier : PreviousColumnRow (t-1) K e f J 1) :
    NongrowingGrowingHistory t L w c u z d e f K J := by
  have retained := previous
  have retainedEarlier := earlier
  obtain ⟨canE,widthE,columnsE,zeroE⟩ := previous
  obtain ⟨canF,widthF,columnsF,oneF⟩ := earlier
  let q := columnSum e K
  let r := columnSum f J
  have adE : Admissible K q := canonical_admissible _ _ _ canE
  have adF : Admissible J r := canonical_admissible _ _ _ canF
  change nextWidth q K=L at widthE
  change DecimalDigits.carry q K=0 at zeroE
  change nextWidth r J=K at widthF
  change DecimalDigits.carry r J=1 at oneF
  have same : K=L := by simpa [nextWidth,zeroE] using widthE
  have growth : J+1=K := by simpa [nextWidth,oneF] using widthF
  have imageE := (fourThirteenOld[image_five]
    q K L d (by omega) columnsE).trans word
  have history := nongrowing_prefix q K 5
    [10,16,13,6+w+9*c,1+w+u+9*z] adE (by omega) zeroE imageE
  have sourceWord := ten_sixteen_thirteen_nongrowing_source
    w c u z wBit cBit uBit zBit _ history
  have imageF := (fourThirteenOld[image_five]
    r J K e (by omega) columnsF).trans sourceWord
  have frame := fourThirteenOld[growing_five_frame]
    5 8 6 (10+(6+w+9*c)/2)
      (10*((6+w+9*c)%2)+(w+u+9*z)/2)
      (by decide) (by decide) r J adF (by omega) oneF imageF
  have fullTail := frame.2
  obtain ⟨cZero,wZero,uZero,p,pBit,tailWord⟩ :=
    five_eight_six_growing_fifth_restriction
      w c u z wBit cBit uBit zBit order _ fullTail
  have fourth : 10+(6+w+9*c)/2=13 := by omega
  have fifth : 10*((6+w+9*c)%2)+(w+u+9*z)/2=4*z := by omega
  have wordE : wordPrefix q 5=[5,8,6,13,4*z] := by
    rw [fourth,fifth] at sourceWord
    exact sourceWord
  have wordF : wordPrefix r 5=[14,3+9*p,3,9,10+4*z] := by
    change r 0 :: segment r 1 4=[14,3+9*p,3,9,10+4*z]
    rw [frame.1,tailWord]
  have tailF : OverflowTail [8,6,13,4*z]
      (segment r 1 4) 14 1 1 := by
    rw [fourth,fifth] at fullTail
    exact fullTail
  exact ⟨retained,retainedEarlier,can,room,wBit,cBit,uBit,zBit,order,
    word,same,growth,cZero,wZero,uZero,wordE,history,p,pBit,wordF,tailF⟩

#print axioms ten_sixteen_thirteen_nongrowing_source
#print axioms five_eight_six_growing_fifth_restriction
#print axioms refine_supplied_ten_sixteen_thirteen_nongrowing_growing_history
end P196.Actual196NongrowthAdjacency.TenSixteenThirteenNongrowingGrowingHistory
