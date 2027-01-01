import Lean.PrivateName
import P196.Actual196NongrowthAdjacency.TenFiveFifteenSixthHistory
import P196.Actual196NongrowthAdjacency.C01FinalRowLocal

/-! SOURCE_ONLY_UNCOMPILED.
New fifth-column exclusion for the retained actual [10,5,15,9,2] branch.
Native102 mode, Native106 growing prefix, Native111 nine ports, and
the accepted Band mode theorems are reused without reproving them. -/
namespace P196.Actual196NongrowthAdjacency.TenFiveFifteenNineTwoExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Agent124.FastPred Actual196TwoFourteenOuterDescent
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open P196.Actual196NongrowthAdjacency.TenFiveFifteenNongrowingMode
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "selectedInverse[" n:ident "]" : term => do
  let supplier := `P196.Actual196BSecondNongrowingRootOneNongrowingUniqueness
  let declaration := `Actual196BSecondNongrowingRootOneNongrowingUniqueness ++ n.getId
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier declaration)).raw⟩
macro "selectedPorts[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.C01FinalRowLocal
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (supplier ++ n.getId))).raw⟩
macro "selectedLocal[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.TenFiveFifteenSixthLocal
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (supplier ++ n.getId))).raw⟩
macro "selectedHistory[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.TenFiveFifteenSixthHistory
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (supplier ++ n.getId))).raw⟩
macro "selectedBand[" n:ident "]" : term => do
  let supplier := `P196.Actual196BandP1TerminalHistories
  let declaration := `Actual196BandP1TerminalHistories ++ n.getId
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier declaration)).raw⟩
macro "selectedGap[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.ZeroGapASecondActual
  let declaration := `Direct196Overflow.ZeroGapASecondActual ++ n.getId
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier declaration)).raw⟩

private theorem ten_five_fifteen_nine_two_nongrowing_source
    (s : List Nat) (no : NoOverflow [10,5,15,9,2] s 0 0) :
    s=[5,2,17,14,0] := by
  obtain ⟨A1,z1,s1,list1,hA1,hz1,reverse1,emission1,tail1⟩ :=
    selectedInverse[nongrowing_uncons] no
  obtain ⟨value1,upper1,lower1⟩ := nongrowing_inverse_unique
    10 A1 0 0 z1 (by decide) (by decide) (by decide)
    hA1 (by decide) hz1 reverse1 emission1
  change A1=5 at value1
  change z1=0 at upper1
  change SevenColumn.carry A1 0=0 at lower1
  rw [lower1,upper1] at tail1
  obtain ⟨A2,z2,s2,list2,hA2,hz2,reverse2,emission2,tail2⟩ :=
    selectedInverse[nongrowing_uncons] tail1
  obtain ⟨value2,upper2,lower2⟩ := nongrowing_inverse_unique
    5 A2 0 0 z2 (by decide) (by decide) (by decide)
    hA2 (by decide) hz2 reverse2 emission2
  change A2=2 at value2
  change z2=1 at upper2
  change SevenColumn.carry A2 0=0 at lower2
  rw [lower2,upper2] at tail2
  obtain ⟨A3,z3,s3,list3,hA3,hz3,reverse3,emission3,tail3⟩ :=
    selectedInverse[nongrowing_uncons] tail2
  obtain ⟨value3,upper3,lower3⟩ := nongrowing_inverse_unique
    15 A3 0 1 z3 (by decide) (by decide) (by decide)
    hA3 (by decide) hz3 reverse3 emission3
  change A3=17 at value3
  change z3=1 at upper3
  change SevenColumn.carry A3 0=1 at lower3
  rw [lower3,upper3] at tail3
  obtain ⟨A4,z4,s4,list4,hA4,hz4,reverse4,emission4,tail4⟩ :=
    selectedInverse[nongrowing_uncons] tail3
  obtain ⟨value4,upper4,lower4⟩ := selectedPorts[nine_one_one_ports]
    A4 z4 hA4 hz4 reverse4 emission4
  rw [lower4,upper4] at tail4
  obtain ⟨A5,z5,s5,list5,hA5,hz5,reverse5,emission5,tail5⟩ :=
    selectedInverse[nongrowing_uncons] tail4
  obtain ⟨value5,_upper5,_lower5⟩ := nongrowing_inverse_unique
    2 A5 1 0 z5 (by decide) (by decide) (by decide)
    hA5 (by decide) hz5 reverse5 emission5
  change A5=0 at value5
  cases tail5
  rw [list1,list2,list3,list4,list5,value1,value2,value3,value4,value5]

private theorem five_two_seventeen_fourteen_zero_nongrowing_source
    (s : List Nat) (no : NoOverflow [5,2,17,14,0] s 0 0) :
    s=[2,11,8,7,0] := by
  obtain ⟨A1,z1,s1,list1,hA1,hz1,reverse1,emission1,tail1⟩ :=
    selectedInverse[nongrowing_uncons] no
  obtain ⟨value1,upper1,lower1⟩ := nongrowing_inverse_unique
    5 A1 0 0 z1 (by decide) (by decide) (by decide)
    hA1 (by decide) hz1 reverse1 emission1
  change A1=2 at value1
  change z1=1 at upper1
  change SevenColumn.carry A1 0=0 at lower1
  rw [lower1,upper1] at tail1
  obtain ⟨A2,z2,s2,list2,hA2,hz2,reverse2,emission2,tail2⟩ :=
    selectedInverse[nongrowing_uncons] tail1
  obtain ⟨value2,upper2,lower2⟩ := nongrowing_inverse_unique
    2 A2 0 1 z2 (by decide) (by decide) (by decide)
    hA2 (by decide) hz2 reverse2 emission2
  change A2=11 at value2
  change z2=0 at upper2
  change SevenColumn.carry A2 0=1 at lower2
  rw [lower2,upper2] at tail2
  obtain ⟨A3,z3,s3,list3,hA3,hz3,reverse3,emission3,tail3⟩ :=
    selectedInverse[nongrowing_uncons] tail2
  obtain ⟨value3,upper3,lower3⟩ := nongrowing_inverse_unique
    17 A3 1 0 z3 (by decide) (by decide) (by decide)
    hA3 (by decide) hz3 reverse3 emission3
  change A3=8 at value3
  change z3=0 at upper3
  change SevenColumn.carry A3 1=0 at lower3
  rw [lower3,upper3] at tail3
  obtain ⟨A4,z4,s4,list4,hA4,hz4,reverse4,emission4,tail4⟩ :=
    selectedInverse[nongrowing_uncons] tail3
  obtain ⟨value4,upper4,lower4⟩ := nongrowing_inverse_unique
    14 A4 0 0 z4 (by decide) (by decide) (by decide)
    hA4 (by decide) hz4 reverse4 emission4
  change A4=7 at value4
  change z4=0 at upper4
  change SevenColumn.carry A4 0=0 at lower4
  rw [lower4,upper4] at tail4
  obtain ⟨A5,z5,s5,list5,hA5,hz5,reverse5,emission5,tail5⟩ :=
    selectedInverse[nongrowing_uncons] tail4
  have value5 : A5=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at reverse5 emission5
    omega
  cases tail5
  rw [list1,list2,list3,list4,list5,value1,value2,value3,value4,value5]

private theorem two_eleven_eight_seven_zero_nongrowing_source
    (s : List Nat) (no : NoOverflow [2,11,8,7,0] s 0 0) :
    s=[1,5,14,3,0] := by
  obtain ⟨A1,z1,s1,list1,hA1,hz1,reverse1,emission1,tail1⟩ :=
    selectedInverse[nongrowing_uncons] no
  obtain ⟨value1,upper1,lower1⟩ := nongrowing_inverse_unique
    2 A1 0 0 z1 (by decide) (by decide) (by decide)
    hA1 (by decide) hz1 reverse1 emission1
  change A1=1 at value1
  change z1=0 at upper1
  change SevenColumn.carry A1 0=0 at lower1
  rw [lower1,upper1] at tail1
  obtain ⟨A2,z2,s2,list2,hA2,hz2,reverse2,emission2,tail2⟩ :=
    selectedInverse[nongrowing_uncons] tail1
  obtain ⟨value2,upper2,lower2⟩ := nongrowing_inverse_unique
    11 A2 0 0 z2 (by decide) (by decide) (by decide)
    hA2 (by decide) hz2 reverse2 emission2
  change A2=5 at value2
  change z2=1 at upper2
  change SevenColumn.carry A2 0=0 at lower2
  rw [lower2,upper2] at tail2
  obtain ⟨A3,z3,s3,list3,hA3,hz3,reverse3,emission3,tail3⟩ :=
    selectedInverse[nongrowing_uncons] tail2
  obtain ⟨value3,upper3,lower3⟩ := nongrowing_inverse_unique
    8 A3 0 1 z3 (by decide) (by decide) (by decide)
    hA3 (by decide) hz3 reverse3 emission3
  change A3=14 at value3
  change z3=0 at upper3
  change SevenColumn.carry A3 0=1 at lower3
  rw [lower3,upper3] at tail3
  obtain ⟨A4,z4,s4,list4,hA4,hz4,reverse4,emission4,tail4⟩ :=
    selectedInverse[nongrowing_uncons] tail3
  obtain ⟨value4,upper4,lower4⟩ := nongrowing_inverse_unique
    7 A4 1 0 z4 (by decide) (by decide) (by decide)
    hA4 (by decide) hz4 reverse4 emission4
  change A4=3 at value4
  change z4=0 at upper4
  change SevenColumn.carry A4 1=0 at lower4
  rw [lower4,upper4] at tail4
  obtain ⟨A5,z5,s5,list5,hA5,hz5,reverse5,emission5,tail5⟩ :=
    selectedInverse[nongrowing_uncons] tail4
  have value5 : A5=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at reverse5 emission5
    omega
  cases tail5
  rw [list1,list2,list3,list4,list5,value1,value2,value3,value4,value5]

private theorem growing_one_five_fourteen_three_zero_dead
    (s : List Nat) (tail : OverflowTail [5,14,3,0] s 10 1 1) : False := by
  obtain ⟨A,a,_s1,_list1,hA,ha,outer,second,tail1⟩ := overflow_uncons tail
  obtain ⟨B,b,s2,_list2,hB,hb,reverseA,third,tail2⟩ := overflow_uncons tail1
  obtain ⟨_valueA,_aZero,valueB,bOne,lowerA⟩ :=
    selectedLocal[growing_five_fourteen_prefix]
      A B a b hA hB ha hb outer second reverseA third
  rw [lowerA,valueB,bOne] at tail2
  change OverflowTail [3,0] s2 9 0 1 at tail2
  obtain ⟨C,c,_s3,_list3,hC,hc,reverseB,fourth,tail3⟩ := overflow_uncons tail2
  obtain ⟨D,d,_s4,_list4,_hD,hd,reverseC,fifth,_tail4⟩ := overflow_uncons tail3
  have cOne : c=1 := by
    simp only [SevenColumn.carry] at reverseB
    omega
  have valueC : C=13 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at reverseC fourth
    omega
  rw [valueC] at fifth
  change 0=lowDigit D 1+lowDigit 13 d at fifth
  have lower : 3≤lowDigit 13 d := by
    simp only [SevenColumn.lowDigit]
    omega
  omega

theorem actual_one_five_fourteen_three_zero_impossible
    (t W : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[1,5,14,3,0]) : False := by
  have wide : 7≤W := by
    apply Nat.le_of_not_lt
    intro small
    have ad := canonical_admissible _ _ _ can
    have second : columnSum d W 1=5 :=
      congrArg (fun xs : List Nat => xs.getD 1 0) word
    have fifth : columnSum d W 4=0 :=
      congrArg (fun xs : List Nat => xs.getD 4 0) word
    have reflection := ad.2.2.2.1 1 (by omega)
    rw [show W-1-1=4 by omega,second,fifth] at reflection
    omega
  have four := congrArg (fun xs : List Nat => xs.take 4) word
  change wordPrefix (columnSum d W) 4=[1,5,14,3] at four
  obtain ⟨e,K,step,sameWidth,head⟩ :=
    selectedHistory[one_five_fourteen_previous] t W 3 d wide can four
  have tail := selectedHistory[step_growing_5_tail]
    t W K 3 0 d e (by omega) (by omega) step head word
  exact growing_one_five_fourteen_three_zero_dead _ tail

theorem actual_two_eleven_eight_seven_zero_impossible
    (t W : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[2,11,8,7,0]) : False := by
  have four := congrArg (fun xs : List Nat => xs.take 4) word
  change wordPrefix (columnSum d W) 4=[2,11,8,7] at four
  obtain ⟨e,K,ce,sameWidth,width,columns,mode,_noFour⟩ :=
    Actual196BandP1TerminalHistories.actual_two_eleven_four_nongrowing_predecessor
      t W 8 7 d (by omega) can four
  subst K
  have image : wordPrefix (nextColumns (columnSum e W) W) 5=[2,11,8,7,0] :=
    (selectedGap[prefix_congr] (nextColumns (columnSum e W) W)
      (columnSum d W) W 5 (by omega) columns).trans word
  have no := nongrowing_prefix (columnSum e W) W 5 [2,11,8,7,0]
    (canonical_admissible _ _ _ ce) (by omega) mode image
  have source := two_eleven_eight_seven_zero_nongrowing_source _ no
  exact actual_one_five_fourteen_three_zero_impossible (t-1) W e room ce source

theorem actual_five_two_seventeen_fourteen_zero_impossible
    (t W : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[5,2,17,14,0]) : False := by
  have positive := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t W d (by omega) can
  obtain ⟨e,K,ce,width,columns⟩ :=
    ZeroGapASecondActual.previous_columns t W d positive can
  have ad := canonical_admissible _ _ _ ce
  have maxWidth : nextWidth (columnSum e K) K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have image : wordPrefix (nextColumns (columnSum e K) K) 5=[5,2,17,14,0] :=
    (selectedGap[prefix_congr] (nextColumns (columnSum e K) K)
      (columnSum d W) W 5 (by omega) columns).trans word
  have four := congrArg (fun xs : List Nat => xs.take 4) image
  change wordPrefix (nextColumns (columnSum e K) K) 4=[5,2,17,14] at four
  have mode := selectedBand[five_two_forward_nongrowing]
    17 14 (columnSum e K) K ad (by omega) four
  have sameWidth : K=W := by
    simpa only [nextWidth,if_pos mode] using width
  subst K
  have no := nongrowing_prefix (columnSum e W) W 5 [5,2,17,14,0]
    ad (by omega) mode image
  have source := five_two_seventeen_fourteen_zero_nongrowing_source _ no
  exact actual_two_eleven_eight_seven_zero_impossible (t-1) W e room ce source

theorem actual_ten_five_fifteen_nine_two_impossible
    (t W : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[10,5,15,9,2]) : False := by
  have three := congrArg (fun xs : List Nat => xs.take 3) word
  change wordPrefix (columnSum d W) 3=[10,5,15] at three
  obtain ⟨e,K,step,sameWidth,_threeSource,_noThree⟩ :=
    actual_ten_five_fifteen_nongrowing_predecessor t W d (by omega) can three
  subst K
  obtain ⟨ce,_width,columns,mode⟩ := step
  have image : wordPrefix (nextColumns (columnSum e W) W) 5=[10,5,15,9,2] :=
    (selectedGap[prefix_congr] (nextColumns (columnSum e W) W)
      (columnSum d W) W 5 (by omega) columns).trans word
  have no := nongrowing_prefix (columnSum e W) W 5 [10,5,15,9,2]
    (canonical_admissible _ _ _ ce) (by omega) mode image
  have source := ten_five_fifteen_nine_two_nongrowing_source _ no
  exact actual_five_two_seventeen_fourteen_zero_impossible (t-1) W e room ce source

#print axioms actual_one_five_fourteen_three_zero_impossible
#print axioms actual_two_eleven_eight_seven_zero_impossible
#print axioms actual_five_two_seventeen_fourteen_zero_impossible
#print axioms actual_ten_five_fifteen_nine_two_impossible
end P196.Actual196NongrowthAdjacency.TenFiveFifteenNineTwoExclusion
