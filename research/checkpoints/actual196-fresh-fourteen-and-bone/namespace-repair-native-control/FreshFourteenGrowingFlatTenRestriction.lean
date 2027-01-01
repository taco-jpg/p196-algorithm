import P196.Actual196NongrowthAdjacency.FourteenTwelveSmallThirdExclusion
import P196.Actual196FourteenSourceNineReturnSlice05

/- Source-only research checkpoint. Original actual rows and maps are retained. -/
namespace P196.Actual196NongrowthAdjacency.FreshFourteenGrowingFlatTenRestriction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Actual196TwoFourteenOuterDescent
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FourteenSourceNineReturnSlice
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open P196.Actual196NongrowthAdjacency.TenThreeZeroFourThirteenHistory
open P196.Actual196NongrowthAdjacency.FourteenTwelveSmallThirdExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def GrowingFlatTenHistory
    (t K J L x y : Nat) (d e f : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d K ∧
  Canonical (orbit 196 (t+1)) e J ∧
  Canonical (orbit 196 (t+2)) f L ∧
  PreviousColumnRow (t+1) J e d K 1 ∧
  PreviousColumnRow (t+2) L f e J 0 ∧
  5≤L ∧ wordPrefix (columnSum f L) 3=[10,x,y] ∧
  (x=7 ∨ x=16) ∧ (y=1 ∨ y=2 ∨ y=10 ∨ y=11)

def FreshFourteenRestriction
    (t K J L x y : Nat) (d e f : Nat → Nat) : Prop :=
  GrowingFlatTenHistory t K J L x y d e f ∧
  K+1=J ∧ J=L ∧ 5≤K ∧ 6≤L ∧ x=16 ∧ (y=10 ∨ y=11) ∧
  ∃ r n z, r<2 ∧ n<2 ∧ z<2 ∧
    wordPrefix (columnSum d K) 3=[14,3,2+9*r] ∧
    wordPrefix (columnSum e J) 3=[5,8,5] ∧
    NoOverflow [10,16,y] [5,8,5] 0 0 ∧
    OverflowTail [8,5] [3,2+9*r] 14 1 1 ∧
    SevenColumn.carry 3 r=0 ∧
    SevenColumn.carry (2+9*r) n=r ∧
    SevenColumn.carry (2+9*r) 0=r ∧
    y=10+z ∧ SevenColumn.carry 5 z=0

theorem refine_supplied_fresh_fourteen_growing_flat_ten
    (t K J L x y : Nat) (d e f : Nat → Nat)
    (history : GrowingFlatTenHistory t K J L x y d e f) :
    FreshFourteenRestriction t K J L x y d e f := by
  have retained := history
  obtain ⟨canD,canE,_canF,previousG,previousF,room,word,xCases,yCases⟩ := history
  let q := columnSum d K
  let p := columnSum e J
  have adD : Admissible K q := canonical_admissible _ _ _ canD
  have adE : Admissible J p := canonical_admissible _ _ _ canE
  have widthG := previousG.2.1
  have widthF := previousF.2.1
  have grow := previousG.2.2.2
  have flat := previousF.2.2.2
  change nextWidth q K=J at widthG
  change nextWidth p J=L at widthF
  change DecimalDigits.carry q K=1 at grow
  change DecimalDigits.carry p J=0 at flat
  have width : K+1=J := by simpa [nextWidth,grow] using widthG
  have same : J=L := by simpa [nextWidth,flat] using widthF
  have baseRoom : 4≤K := by omega
  have imageF : wordPrefix (nextColumns p J) 3=[10,x,y] :=
    (Actual196FourteenSourceEighteenZeroReturn.image_three p J L f (by omega) previousF.2.2.1).trans word
  have flatTrace := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix p J 3 [10,x,y]
    adE (by omega) flat imageF
  obtain ⟨a0,z0,s1,list0,bound0,bit0,reverse0,emit0,tail0⟩ :=
    fourThirteenOld[nongrowing_uncons] flatTrace
  obtain ⟨value0,port0,lower0⟩ :=
    nongrowing_inverse_unique 10 a0 0 0 z0
      (by decide) (by decide) (by decide) bound0 (by decide) bit0 reverse0 emit0
  have firstFive : a0=5 := value0
  have firstPort : z0=0 := port0
  rw [lower0,firstPort] at tail0
  obtain ⟨a1,z1,s2,list1,bound1,bit1,reverse1,emit1,tail1⟩ :=
    fourThirteenOld[nongrowing_uncons] tail0
  obtain ⟨value1,port1,lower1⟩ :=
    nongrowing_inverse_unique x a1 0 0 z1
      (by omega) (by omega) (by omega) bound1 (by decide) bit1 reverse1 emit1
  rw [lower1] at tail1
  obtain ⟨a2,z2,s3,list2,bound2,bit2,reverse2,emit2,tail2⟩ :=
    fourThirteenOld[nongrowing_uncons] tail1
  have empty : s3=[] := by cases tail2; rfl
  have middleWord : wordPrefix p 3=[5,a1,a2] := by
    rw [list0,list1,list2,empty,firstFive]
  have imageG : wordPrefix (nextColumns q K) 3=[5,a1,a2] :=
    (Actual196FourteenSourceEighteenZeroReturn.image_three q K J e (by omega) previousG.2.2.1).trans middleWord
  have frame := growing_prefix_frame 5 [a1,a2] q K adD
    (by change 3≤K; omega) grow imageG
  have head : q 0=14 := frame.1
  have growingTrace : OverflowTail [a1,a2] (segment q 1 2) 14 1 1 := frame.2
  obtain ⟨g1,p1,sG1,gList1,gBound1,pBit,gReverse1,gEmit1,gTail1⟩ :=
    fourThirteenOld[overflow_uncons] growingTrace
  have headDigit : lowDigit 14 p1=4+p1 := by
    simp only [SevenColumn.lowDigit]
    omega
  have middleLower : 4≤a1 := by
    rw [headDigit] at gEmit1
    omega
  have xSixteen : x=16 := by omega
  have firstEight : a1=8 := by omega
  have secondPort : z1=0 := by omega
  obtain ⟨gNext,gNextBit,gNextReverse⟩ := gTail1.outer_carry
  have firstEmission : 5+3=lowDigit g1 1+lowDigit (5+9*1) p1 := by
    simpa only [firstEight] using gEmit1
  obtain ⟨gFirstValue,gFirstLower⟩ :=
    growing_source_balance 5 3 1 g1 p1 gNext
      (by decide) (by decide) (by decide) gBound1 pBit gNextBit
      gReverse1 firstEmission gNextReverse
  rw [gFirstLower,gFirstValue] at gTail1
  obtain ⟨g2,r,sG2,gList2,gBound2,rBit,gReverse2,gEmit2,gTail2⟩ :=
    fourThirteenOld[overflow_uncons] gTail1
  obtain ⟨n,nBit,gNext2⟩ := gTail2.outer_carry
  have previousDigit : 2≤lowDigit (3+9*p1) r := by
    rcases (show p1=0 ∨ p1=1 by omega) with zero | one
    · simp only [zero,Nat.mul_zero,Nat.add_zero,SevenColumn.lowDigit]
      omega
    · simp only [one,Nat.mul_one,SevenColumn.lowDigit]
      omega
  have thirdLower : 2≤a2 := by omega
  have reverseLast : SevenColumn.carry a2 z2=0 := by
    simpa only [secondPort] using reverse2
  obtain ⟨value2,port2,_lower2⟩ :=
    nongrowing_inverse_unique y a2 0 0 z2
      (by omega) (by omega) (by omega) bound2 (by decide) bit2 reverseLast emit2
  have secondFive : a2=5 := by omega
  have finalY : y=10 ∨ y=11 := by omega
  have secondEmission : 3+2=lowDigit g2 p1+lowDigit (3+9*p1) r := by
    simpa only [secondFive] using gEmit2
  obtain ⟨gSecondValue,gSecondLower⟩ :=
    growing_source_balance 3 2 p1 g2 r n
      (by decide) (by decide) pBit gBound2 rBit nBit
      gReverse2 secondEmission gNext2
  have emptyG : sG2=[] := by cases gTail2; rfl
  have sourceTail : segment q 1 2=[3+9*p1,2+9*r] := by
    rw [gList1,gList2,emptyG,gFirstValue,gSecondValue]
  have sourceWord : wordPrefix q 3=[14,3+9*p1,2+9*r] := by
    change q 0 :: segment q 1 2=[14,3+9*p1,2+9*r]
    rw [head,sourceTail]
  have sourceSecond : q 1=3+9*p1 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) sourceWord
  have sourceThird : q 2=2+9*r :=
    congrArg (fun xs : List Nat => xs.getD 2 0) sourceWord
  have wide : 5≤K := by
    by_cases four : K=4
    · have symmetry := adD.2.2.2.1 1 (by omega)
      rw [four] at symmetry
      change q 1=q 2 at symmetry
      rw [sourceSecond,sourceThird] at symmetry
      omega
    · omega
  have pZero : p1=0 := by
    by_cases zero : p1=0
    · exact zero
    · have one : p1=1 := by omega
      have badWord : wordPrefix (columnSum d K) 3=[14,12,2+9*r] := by
        simpa only [one] using sourceWord
      exact False.elim (actual_fourteen_twelve_small_third_impossible
        t K (2+9*r) d wide (by omega) canD badWord)
  have finalSource : wordPrefix (columnSum d K) 3=[14,3,2+9*r] := by
    simpa only [pZero,Nat.mul_zero,Nat.add_zero] using sourceWord
  have finalMiddle : wordPrefix p 3=[5,8,5] := by
    simpa only [firstEight,secondFive] using middleWord
  have finalFlat : NoOverflow [10,16,y] [5,8,5] 0 0 := by
    simpa only [xSixteen,finalMiddle] using flatTrace
  have finalGrowing : OverflowTail [8,5] [3,2+9*r] 14 1 1 := by
    simpa only [firstEight,secondFive,sourceTail,pZero,Nat.mul_zero,Nat.add_zero]
      using growingTrace
  have lastPrevious : SevenColumn.carry 3 r=0 := by
    simpa only [pZero,Nat.mul_zero,Nat.add_zero] using gReverse2
  have lastFollowing : SevenColumn.carry (2+9*r) n=r := by
    simpa only [gSecondValue] using gNext2
  have lastLower : SevenColumn.carry (2+9*r) 0=r := by
    simpa only [gSecondValue,pZero] using gSecondLower
  have finalEmission : y=10+z2 := by omega
  have finalReverse : SevenColumn.carry 5 z2=0 := by
    simpa only [secondFive] using reverseLast
  exact ⟨retained,width,same,wide,by omega,xSixteen,finalY,
    r,n,z2,rBit,nBit,bit2,finalSource,finalMiddle,finalFlat,finalGrowing,
    lastPrevious,lastFollowing,lastLower,finalEmission,finalReverse⟩

#print axioms refine_supplied_fresh_fourteen_growing_flat_ten
end P196.Actual196NongrowthAdjacency.FreshFourteenGrowingFlatTenRestriction
