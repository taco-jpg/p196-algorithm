import P196.Actual196NongrowthAdjacency.OneFourThirteenSmallFourthExclusion
import P196.Actual196NongrowthAdjacency.TwoNineSixNongrowingPredecessor
import P196.Actual196TwoFourteenOuterOneZeroTenThreeSixteenHistory

/-! SOURCE_ONLY_UNCOMPILED.
The actual five-column row [9,17,5,9,11] follows three SAME nongrowing
predecessors to the small-fourth terminal exclusion. Both genuine
neutral-nine alternatives are retained through the original CP159 ports.
-/
namespace P196.Actual196NongrowthAdjacency.NineSeventeenFiveNineElevenExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Actual196TwoFourteenOuterDescent
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196TwoFourteenOuterOneZero (nine_low_one_high_zero_sources)
open P196.Actual196NongrowthAdjacency.TenThreeZeroFourThirteenHistory
open P196.Actual196NongrowthAdjacency.ElevenEightSixSevenBitsExclusion
open P196.Actual196NongrowthAdjacency.OneFourThirteenSmallFourthExclusion
open P196.Actual196NongrowthAdjacency.TwoNineSixNongrowingPredecessor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem first_growing_impossible
    (s : List Nat) (history : OverflowTail [17,5,9,11] s 18 1 1) : False := by
  obtain ⟨a,p,s1,word1,aBound,pBit,reverse1,emitted1,tail1⟩ :=
    fourThirteenOld[overflow_uncons] history
  obtain ⟨next,nextBit,nextReverse⟩ := tail1.outer_carry
  obtain ⟨aValue,lower⟩ := growing_source_balance 9 8 1 a p next
    (by decide) (by decide) (by decide) aBound pBit nextBit
    reverse1 emitted1 nextReverse
  rw [lower,aValue] at tail1
  obtain ⟨b,q,s2,word2,bBound,qBit,reverse2,emitted2,tail2⟩ :=
    fourThirteenOld[overflow_uncons] tail1
  have bound := (growing_output_bounds 8 p 5 b q pBit qBit reverse2 emitted2).1
  omega

private theorem first_nongrowing_source
    (s : List Nat) (history : NoOverflow [9,17,5,9,11] s 0 0) :
    ∃ j, j<2 ∧ s=[4,18,12,4+5*j,5] := by
  obtain ⟨a0,z0,s1,list0,bound0,bit0,reverse0,emit0,tail0⟩ :=
    fourThirteenOld[nongrowing_uncons] history
  obtain ⟨value0,port0,lower0⟩ := nine_zero_ports a0 z0 bound0 bit0 reverse0 emit0
  rw [lower0,port0] at tail0
  obtain ⟨a1,z1,s2,list1,bound1,bit1,reverse1,emit1,tail1⟩ :=
    fourThirteenOld[nongrowing_uncons] tail0
  obtain ⟨value1,port1,lower1⟩ := nongrowing_inverse_unique 17 a1 0 1 z1
    (by decide) (by decide) (by decide) bound1 (by decide) bit1 reverse1 emit1
  have a1Value : a1=18 := value1
  have z1Value : z1=1 := port1
  rw [lower1,z1Value] at tail1
  obtain ⟨a2,z2,s3,list2,bound2,bit2,reverse2,emit2,tail2⟩ :=
    fourThirteenOld[nongrowing_uncons] tail1
  obtain ⟨value2,port2,lower2⟩ := nongrowing_inverse_unique 5 a2 1 1 z2
    (by decide) (by decide) (by decide) bound2 (by decide) bit2 reverse2 emit2
  have a2Value : a2=12 := value2
  have z2Value : z2=0 := port2
  rw [lower2,z2Value] at tail2
  obtain ⟨a3,z3,s4,list3,bound3,bit3,reverse3,emit3,tail3⟩ :=
    fourThirteenOld[nongrowing_uncons] tail2
  obtain ⟨j,jBit,a3Value,z3Value,lower3⟩ :=
    nine_low_one_high_zero_sources a3 z3 bit3 reverse3 emit3
  rw [lower3,z3Value] at tail3
  obtain ⟨a4,z4,s5,list4,bound4,bit4,reverse4,emit4,tail4⟩ :=
    fourThirteenOld[nongrowing_uncons] tail3
  have value4 := (nongrowing_inverse_unique 11 a4 j 0 z4
    (by decide) (by decide) (by decide) bound4 jBit bit4 reverse4 emit4).1
  have a4Value : a4=5 := by omega
  cases tail4
  refine ⟨j,jBit,?_⟩
  rw [list0,list1,list2,list3,list4,value0,a1Value,a2Value,a3Value,a4Value]

private theorem second_growing_impossible
    (j : Nat) (s : List Nat)
    (history : OverflowTail [18,12,4+5*j,5] s 13 1 1) : False := by
  obtain ⟨a,p,s1,list,aBound,pBit,reverse,emit,tail⟩ :=
    fourThirteenOld[overflow_uncons] history
  have bound := (growing_output_bounds 4 1 18 a p
    (by decide) pBit reverse emit).2
  omega

private theorem second_nongrowing_source
    (j : Nat) (jBit : j<2) (s : List Nat)
    (history : NoOverflow [4,18,12,4+5*j,5] s 0 0) :
    s=[2,9,6,2+2*j,2+10*j] := by
  obtain ⟨a0,z0,s1,list0,bound0,bit0,reverse0,emit0,tail0⟩ :=
    fourThirteenOld[nongrowing_uncons] history
  obtain ⟨value0,port0,lower0⟩ := nongrowing_inverse_unique 4 a0 0 0 z0
    (by decide) (by decide) (by decide) bound0 (by decide) bit0 reverse0 emit0
  have a0Value : a0=2 := value0
  have z0Value : z0=0 := port0
  rw [lower0,z0Value] at tail0
  obtain ⟨a1,z1,s2,list1,bound1,bit1,reverse1,emit1,tail1⟩ :=
    fourThirteenOld[nongrowing_uncons] tail0
  obtain ⟨value1,port1,lower1⟩ :=
    growingSevenZeroOld[eighteen_zero_ports] a1 z1 bound1 bit1 reverse1 emit1
  rw [lower1,port1] at tail1
  obtain ⟨a2,z2,s3,list2,bound2,bit2,reverse2,emit2,tail2⟩ :=
    fourThirteenOld[nongrowing_uncons] tail1
  obtain ⟨value2,port2,lower2⟩ := nongrowing_inverse_unique 12 a2 0 0 z2
    (by decide) (by decide) (by decide) bound2 (by decide) bit2 reverse2 emit2
  have a2Value : a2=6 := value2
  have z2Value : z2=0 := port2
  rw [lower2,z2Value] at tail2
  obtain ⟨a3,z3,s4,list3,bound3,bit3,reverse3,emit3,tail3⟩ :=
    fourThirteenOld[nongrowing_uncons] tail2
  have fourth : a3=2+2*j ∧ z3=j ∧ SevenColumn.carry a3 0=0 := by
    by_cases zero : j=0
    · have emitted : 4=lowDigit a3 0+lowDigit a3 z3 := by simpa only [zero] using emit3
      obtain ⟨value,port,lower⟩ := nongrowing_inverse_unique 4 a3 0 0 z3
        (by decide) (by decide) (by decide) bound3 (by decide) bit3 reverse3 emitted
      simpa only [zero] using (show a3=2 ∧ z3=0 ∧ SevenColumn.carry a3 0=0 from
        ⟨value,port,lower⟩)
    · have one : j=1 := by omega
      have emitted : 9=lowDigit a3 0+lowDigit a3 z3 := by simpa only [one] using emit3
      have original := nine_zero_ports a3 z3 bound3 bit3 reverse3 emitted
      simpa only [one] using original
  obtain ⟨value3,port3,lower3⟩ := fourth
  rw [lower3,port3] at tail3
  obtain ⟨a4,z4,s5,list4,bound4,bit4,reverse4,emit4,tail4⟩ :=
    fourThirteenOld[nongrowing_uncons] tail3
  have value4 := (nongrowing_inverse_unique 5 a4 0 j z4
    (by decide) (by decide) (by decide) bound4 (by decide) bit4 reverse4 emit4).1
  have a4Value : a4=2+10*j := by omega
  cases tail4
  rw [list0,list1,list2,list3,list4,a0Value,value1,a2Value,value3,a4Value]

private theorem third_nongrowing_source
    (j : Nat) (jBit : j<2) (s : List Nat)
    (history : NoOverflow [2,9,6,2+2*j,2+10*j] s 0 0) :
    s=[1,4,13,j,11+5*j] := by
  obtain ⟨a0,z0,s1,list0,bound0,bit0,reverse0,emit0,tail0⟩ :=
    fourThirteenOld[nongrowing_uncons] history
  obtain ⟨value0,port0,lower0⟩ := nongrowing_inverse_unique 2 a0 0 0 z0
    (by decide) (by decide) (by decide) bound0 (by decide) bit0 reverse0 emit0
  have a0Value : a0=1 := value0
  have z0Value : z0=0 := port0
  rw [lower0,z0Value] at tail0
  obtain ⟨a1,z1,s2,list1,bound1,bit1,reverse1,emit1,tail1⟩ :=
    fourThirteenOld[nongrowing_uncons] tail0
  obtain ⟨value1,port1,lower1⟩ := nine_zero_ports a1 z1 bound1 bit1 reverse1 emit1
  rw [lower1,port1] at tail1
  obtain ⟨a2,z2,s3,list2,bound2,bit2,reverse2,emit2,tail2⟩ :=
    fourThirteenOld[nongrowing_uncons] tail1
  obtain ⟨value2,port2,lower2⟩ := nongrowing_inverse_unique 6 a2 0 1 z2
    (by decide) (by decide) (by decide) bound2 (by decide) bit2 reverse2 emit2
  have a2Value : a2=13 := value2
  have z2Value : z2=0 := port2
  rw [lower2,z2Value] at tail2
  obtain ⟨a3,z3,s4,list3,bound3,bit3,reverse3,emit3,tail3⟩ :=
    fourThirteenOld[nongrowing_uncons] tail2
  obtain ⟨value3,port3,lower3⟩ := nongrowing_inverse_unique (2+2*j) a3 1 0 z3
    (by omega) (by omega) (by omega) bound3 (by decide) bit3 reverse3 emit3
  have a3Value : a3=j := by omega
  have z3Value : z3=1 := by omega
  rw [lower3,z3Value] at tail3
  obtain ⟨a4,z4,s5,list4,bound4,bit4,reverse4,emit4,tail4⟩ :=
    fourThirteenOld[nongrowing_uncons] tail3
  have value4 := (nongrowing_inverse_unique (2+10*j) a4 0 1 z4
    (by omega) (by omega) (by omega) bound4 (by decide) bit4 reverse4 emit4).1
  have a4Value : a4=11+5*j := by omega
  cases tail4
  rw [list0,list1,list2,list3,list4,a0Value,value1,a2Value,a3Value,a4Value]

theorem actual_nine_seventeen_five_nine_eleven_impossible
    (t L : Nat) (d : Nat → Nat) (room : 5≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=[9,17,5,9,11]) : False := by
  have six : 6≤L := by
    apply Classical.byContradiction
    intro narrow
    have first : columnSum d L 0=9 :=
      congrArg (fun xs : List Nat => xs.getD 0 0) word
    have last : columnSum d L 4=11 :=
      congrArg (fun xs : List Nat => xs.getD 4 0) word
    have reflected := DecimalDigits.columnSum_symmetric d L 0 (by omega)
    rw [show L-1-0=4 by omega] at reflected
    omega
  have positive := actual_width_four_positive t L d (by omega) can
  obtain ⟨e,K,canE,widthE,columnsE⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d positive can
  let qE := columnSum e K
  have adE : Admissible K qE := canonical_admissible _ _ _ canE
  change nextWidth qE K=L at widthE
  have imageE := (fourThirteenOld[image_five] qE K L d room columnsE).trans word
  have zeroE : DecimalDigits.carry qE K=0 := by
    apply Classical.byContradiction
    intro nonzero
    have modeBound := DecimalDigits.carry_bounded qE K adE.2.2.1 K (by omega)
    have one : DecimalDigits.carry qE K=1 := by omega
    have width : K+1=L := by simpa [nextWidth,one] using widthE
    have frame := fourThirteenOld[growing_five_frame]
      9 17 5 9 11 (by decide) (by decide) qE K adE (by omega) one imageE
    exact first_growing_impossible _ frame.2
  have sameE : K=L := by simpa [nextWidth,zeroE] using widthE
  have noE := fourThirteenOld[nongrowing_five]
    qE K [9,17,5,9,11] adE (by omega) zeroE imageE
  obtain ⟨j,jBit,wordE⟩ := first_nongrowing_source _ noE
  have positiveE := actual_width_four_positive (t-1) K e (by omega) canE
  obtain ⟨f,H,canF,widthF,columnsF⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns (t-1) K e positiveE canE
  let qF := columnSum f H
  have adF : Admissible H qF := canonical_admissible _ _ _ canF
  change nextWidth qF H=K at widthF
  have imageF := (fourThirteenOld[image_five] qF H K e (by omega) columnsF).trans wordE
  have zeroF : DecimalDigits.carry qF H=0 := by
    apply Classical.byContradiction
    intro nonzero
    have modeBound := DecimalDigits.carry_bounded qF H adF.2.2.1 H (by omega)
    have one : DecimalDigits.carry qF H=1 := by omega
    have width : H+1=K := by simpa [nextWidth,one] using widthF
    have frame := fourThirteenOld[growing_five_frame]
      4 18 12 (4+5*j) 5 (by decide) (by decide) qF H adF (by omega) one imageF
    exact second_growing_impossible j _ frame.2
  have sameF : H=K := by simpa [nextWidth,zeroF] using widthF
  have noF := fourThirteenOld[nongrowing_five]
    qF H [4,18,12,4+5*j,5] adF (by omega) zeroF imageF
  have wordF := second_nongrowing_source j jBit _ noF
  have firstF := congrArg (fun xs : List Nat => xs.take 3) wordF
  change wordPrefix (columnSum f H) 3=[2,9,6] at firstF
  obtain ⟨g,N,previousG,sameG⟩ :=
    actual_two_nine_six_nongrowing_predecessor ((t-1)-1) H f
      (by omega) canF firstF
  obtain ⟨canG,widthG,columnsG,zeroG⟩ := previousG
  let qG := columnSum g N
  have adG : Admissible N qG := canonical_admissible _ _ _ canG
  have imageG := (fourThirteenOld[image_five] qG N H f (by omega) columnsG).trans wordF
  have noG := fourThirteenOld[nongrowing_five]
    qG N [2,9,6,2+2*j,2+10*j] adG (by omega) zeroG imageG
  have wordG := third_nongrowing_source j jBit _ noG
  exact actual_one_four_thirteen_small_fourth_impossible
    (((t-1)-1)-1) N j g jBit (by omega) canG wordG

#print axioms actual_nine_seventeen_five_nine_eleven_impossible
end P196.Actual196NongrowthAdjacency.NineSeventeenFiveNineElevenExclusion
