import Lean.PrivateName
import P196.Actual196NongrowthAdjacency.TenFourSevenFifteenThreeEarlierHistory
import P196.Actual196FourteenSourceNineReturnSlice05

/-! SOURCE_ONLY_UNCOMPILED.
The actual six-prefix [1,5,10,10,4,9] is excluded through its SAME growing
predecessor and three actual nongrowing maps. All emitted-nine alternatives
are retained until an exact port contradiction or accepted growing bound.
No inverse/forward evaluator or accepted-proof replay is included. -/
namespace P196.Actual196NongrowthAdjacency.OneFiveTenTenFourNineExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneLowFourStepMode
set_option autoImplicit false
set_option Elab.async false

macro "fourCutParent[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.TenFourSevenFifteenThreeEarlierHistory
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (supplier ++ n.getId))).raw⟩
macro "fourCutBand[" n:ident "]" : term => do
  let supplier := `P196.Actual196BandP1EscapeRestriction
  let ns := `Actual196BandP1EscapeRestriction
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (ns ++ n.getId))).raw⟩
macro "fourCutTerminal[" n:ident "]" : term => do
  let supplier := `P196.Actual196BandP1TerminalHistories
  let ns := `Actual196BandP1TerminalHistories
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (ns ++ n.getId))).raw⟩
macro "fourCutRight[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.TenFourSixteenFifteenNineExclusion
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (supplier ++ n.getId))).raw⟩
macro "fourCutCap[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.OneFiveElevenThirteenFiveExclusion
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (supplier ++ n.getId))).raw⟩


private theorem ten_four_six_four_view
    (p s : List Nat) (no : NoOverflow ([10,4,6,4]++p) s 0 0) :
    ∃ r, s=[5,2,3,2]++r ∧ NoOverflow p r 0 0 := by
  obtain ⟨A0,z0,s1,list0,bound0,bit0,reverse0,image0,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons no
  obtain ⟨value0,upper0,lower0⟩ :=
    nongrowing_inverse_unique 10 A0 0 0 z0
      (by decide) (by decide) (by decide) bound0 (by decide) bit0 reverse0 image0
  change A0=5 at value0
  change z0=0 at upper0
  change SevenColumn.carry A0 0=0 at lower0
  rw [lower0,upper0] at tail1
  obtain ⟨A1,z1,s2,list1,bound1,bit1,reverse1,image1,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  obtain ⟨value1,upper1,lower1⟩ :=
    nongrowing_inverse_unique 4 A1 0 0 z1
      (by decide) (by decide) (by decide) bound1 (by decide) bit1 reverse1 image1
  change A1=2 at value1
  change z1=0 at upper1
  change SevenColumn.carry A1 0=0 at lower1
  rw [lower1,upper1] at tail2
  obtain ⟨A2,z2,s3,list2,bound2,bit2,reverse2,image2,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
  obtain ⟨value2,upper2,lower2⟩ :=
    nongrowing_inverse_unique 6 A2 0 0 z2
      (by decide) (by decide) (by decide) bound2 (by decide) bit2 reverse2 image2
  change A2=3 at value2
  change z2=0 at upper2
  change SevenColumn.carry A2 0=0 at lower2
  rw [lower2,upper2] at tail3
  obtain ⟨A3,z3,s4,list3,bound3,bit3,reverse3,image3,tail4⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail3
  obtain ⟨value3,upper3,lower3⟩ :=
    nongrowing_inverse_unique 4 A3 0 0 z3
      (by decide) (by decide) (by decide) bound3 (by decide) bit3 reverse3 image3
  change A3=2 at value3
  change z3=0 at upper3
  change SevenColumn.carry A3 0=0 at lower3
  rw [lower3,upper3] at tail4
  refine ⟨s4,?_,tail4⟩
  rw [list0,list1,list2,list3,value0,value1,value2,value3] <;> rfl

private theorem ten_four_six_thirteen_view
    (p s : List Nat) (no : NoOverflow ([10,4,6,13]++p) s 0 0) :
    ∃ r, s=[5,2,3,6]++r ∧ NoOverflow p r 0 1 := by
  obtain ⟨A0,z0,s1,list0,bound0,bit0,reverse0,image0,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons no
  obtain ⟨value0,upper0,lower0⟩ :=
    nongrowing_inverse_unique 10 A0 0 0 z0
      (by decide) (by decide) (by decide) bound0 (by decide) bit0 reverse0 image0
  change A0=5 at value0
  change z0=0 at upper0
  change SevenColumn.carry A0 0=0 at lower0
  rw [lower0,upper0] at tail1
  obtain ⟨A1,z1,s2,list1,bound1,bit1,reverse1,image1,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  obtain ⟨value1,upper1,lower1⟩ :=
    nongrowing_inverse_unique 4 A1 0 0 z1
      (by decide) (by decide) (by decide) bound1 (by decide) bit1 reverse1 image1
  change A1=2 at value1
  change z1=0 at upper1
  change SevenColumn.carry A1 0=0 at lower1
  rw [lower1,upper1] at tail2
  obtain ⟨A2,z2,s3,list2,bound2,bit2,reverse2,image2,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
  obtain ⟨value2,upper2,lower2⟩ :=
    nongrowing_inverse_unique 6 A2 0 0 z2
      (by decide) (by decide) (by decide) bound2 (by decide) bit2 reverse2 image2
  change A2=3 at value2
  change z2=0 at upper2
  change SevenColumn.carry A2 0=0 at lower2
  rw [lower2,upper2] at tail3
  obtain ⟨A3,z3,s4,list3,bound3,bit3,reverse3,image3,tail4⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail3
  obtain ⟨value3,upper3,lower3⟩ :=
    nongrowing_inverse_unique 13 A3 0 0 z3
      (by decide) (by decide) (by decide) bound3 (by decide) bit3 reverse3 image3
  change A3=6 at value3
  change z3=1 at upper3
  change SevenColumn.carry A3 0=0 at lower3
  rw [lower3,upper3] at tail4
  refine ⟨s4,?_,tail4⟩
  rw [list0,list1,list2,list3,value0,value1,value2,value3] <;> rfl

private theorem ten_four_fifteen_four_view
    (p s : List Nat) (no : NoOverflow ([10,4,15,4]++p) s 0 0) :
    ∃ r, s=[5,2,7,12]++r ∧ NoOverflow p r 1 0 := by
  obtain ⟨A0,z0,s1,list0,bound0,bit0,reverse0,image0,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons no
  obtain ⟨value0,upper0,lower0⟩ :=
    nongrowing_inverse_unique 10 A0 0 0 z0
      (by decide) (by decide) (by decide) bound0 (by decide) bit0 reverse0 image0
  change A0=5 at value0
  change z0=0 at upper0
  change SevenColumn.carry A0 0=0 at lower0
  rw [lower0,upper0] at tail1
  obtain ⟨A1,z1,s2,list1,bound1,bit1,reverse1,image1,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  obtain ⟨value1,upper1,lower1⟩ :=
    nongrowing_inverse_unique 4 A1 0 0 z1
      (by decide) (by decide) (by decide) bound1 (by decide) bit1 reverse1 image1
  change A1=2 at value1
  change z1=0 at upper1
  change SevenColumn.carry A1 0=0 at lower1
  rw [lower1,upper1] at tail2
  obtain ⟨A2,z2,s3,list2,bound2,bit2,reverse2,image2,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
  obtain ⟨value2,upper2,lower2⟩ :=
    nongrowing_inverse_unique 15 A2 0 0 z2
      (by decide) (by decide) (by decide) bound2 (by decide) bit2 reverse2 image2
  change A2=7 at value2
  change z2=1 at upper2
  change SevenColumn.carry A2 0=0 at lower2
  rw [lower2,upper2] at tail3
  obtain ⟨A3,z3,s4,list3,bound3,bit3,reverse3,image3,tail4⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail3
  obtain ⟨value3,upper3,lower3⟩ :=
    nongrowing_inverse_unique 4 A3 0 1 z3
      (by decide) (by decide) (by decide) bound3 (by decide) bit3 reverse3 image3
  change A3=12 at value3
  change z3=0 at upper3
  change SevenColumn.carry A3 0=1 at lower3
  rw [lower3,upper3] at tail4
  refine ⟨s4,?_,tail4⟩
  rw [list0,list1,list2,list3,value0,value1,value2,value3] <;> rfl

private theorem ten_four_fifteen_thirteen_view
    (p s : List Nat) (no : NoOverflow ([10,4,15,13]++p) s 0 0) :
    ∃ r, s=[5,2,7,16]++r ∧ NoOverflow p r 1 1 := by
  obtain ⟨A0,z0,s1,list0,bound0,bit0,reverse0,image0,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons no
  obtain ⟨value0,upper0,lower0⟩ :=
    nongrowing_inverse_unique 10 A0 0 0 z0
      (by decide) (by decide) (by decide) bound0 (by decide) bit0 reverse0 image0
  change A0=5 at value0
  change z0=0 at upper0
  change SevenColumn.carry A0 0=0 at lower0
  rw [lower0,upper0] at tail1
  obtain ⟨A1,z1,s2,list1,bound1,bit1,reverse1,image1,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  obtain ⟨value1,upper1,lower1⟩ :=
    nongrowing_inverse_unique 4 A1 0 0 z1
      (by decide) (by decide) (by decide) bound1 (by decide) bit1 reverse1 image1
  change A1=2 at value1
  change z1=0 at upper1
  change SevenColumn.carry A1 0=0 at lower1
  rw [lower1,upper1] at tail2
  obtain ⟨A2,z2,s3,list2,bound2,bit2,reverse2,image2,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
  obtain ⟨value2,upper2,lower2⟩ :=
    nongrowing_inverse_unique 15 A2 0 0 z2
      (by decide) (by decide) (by decide) bound2 (by decide) bit2 reverse2 image2
  change A2=7 at value2
  change z2=1 at upper2
  change SevenColumn.carry A2 0=0 at lower2
  rw [lower2,upper2] at tail3
  obtain ⟨A3,z3,s4,list3,bound3,bit3,reverse3,image3,tail4⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail3
  obtain ⟨value3,upper3,lower3⟩ :=
    nongrowing_inverse_unique 13 A3 0 1 z3
      (by decide) (by decide) (by decide) bound3 (by decide) bit3 reverse3 image3
  change A3=16 at value3
  change z3=1 at upper3
  change SevenColumn.carry A3 0=1 at lower3
  rw [lower3,upper3] at tail4
  refine ⟨s4,?_,tail4⟩
  rw [list0,list1,list2,list3,value0,value1,value2,value3] <;> rfl

private theorem five_two_three_two_view
    (p s : List Nat) (no : NoOverflow ([5,2,3,2]++p) s 0 0) :
    ∃ r, s=[2,11,1,1]++r ∧ NoOverflow p r 0 0 := by
  obtain ⟨A0,z0,s1,list0,bound0,bit0,reverse0,image0,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons no
  obtain ⟨value0,upper0,lower0⟩ :=
    nongrowing_inverse_unique 5 A0 0 0 z0
      (by decide) (by decide) (by decide) bound0 (by decide) bit0 reverse0 image0
  change A0=2 at value0
  change z0=1 at upper0
  change SevenColumn.carry A0 0=0 at lower0
  rw [lower0,upper0] at tail1
  obtain ⟨A1,z1,s2,list1,bound1,bit1,reverse1,image1,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  obtain ⟨value1,upper1,lower1⟩ :=
    nongrowing_inverse_unique 2 A1 0 1 z1
      (by decide) (by decide) (by decide) bound1 (by decide) bit1 reverse1 image1
  change A1=11 at value1
  change z1=0 at upper1
  change SevenColumn.carry A1 0=1 at lower1
  rw [lower1,upper1] at tail2
  obtain ⟨A2,z2,s3,list2,bound2,bit2,reverse2,image2,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
  obtain ⟨value2,upper2,lower2⟩ :=
    nongrowing_inverse_unique 3 A2 1 0 z2
      (by decide) (by decide) (by decide) bound2 (by decide) bit2 reverse2 image2
  change A2=1 at value2
  change z2=0 at upper2
  change SevenColumn.carry A2 1=0 at lower2
  rw [lower2,upper2] at tail3
  obtain ⟨A3,z3,s4,list3,bound3,bit3,reverse3,image3,tail4⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail3
  obtain ⟨value3,upper3,lower3⟩ :=
    nongrowing_inverse_unique 2 A3 0 0 z3
      (by decide) (by decide) (by decide) bound3 (by decide) bit3 reverse3 image3
  change A3=1 at value3
  change z3=0 at upper3
  change SevenColumn.carry A3 0=0 at lower3
  rw [lower3,upper3] at tail4
  refine ⟨s4,?_,tail4⟩
  rw [list0,list1,list2,list3,value0,value1,value2,value3] <;> rfl

private theorem five_two_three_six_view
    (p s : List Nat) (no : NoOverflow ([5,2,3,6]++p) s 0 0) :
    ∃ r, s=[2,11,1,3]++r ∧ NoOverflow p r 0 0 := by
  obtain ⟨A0,z0,s1,list0,bound0,bit0,reverse0,image0,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons no
  obtain ⟨value0,upper0,lower0⟩ :=
    nongrowing_inverse_unique 5 A0 0 0 z0
      (by decide) (by decide) (by decide) bound0 (by decide) bit0 reverse0 image0
  change A0=2 at value0
  change z0=1 at upper0
  change SevenColumn.carry A0 0=0 at lower0
  rw [lower0,upper0] at tail1
  obtain ⟨A1,z1,s2,list1,bound1,bit1,reverse1,image1,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  obtain ⟨value1,upper1,lower1⟩ :=
    nongrowing_inverse_unique 2 A1 0 1 z1
      (by decide) (by decide) (by decide) bound1 (by decide) bit1 reverse1 image1
  change A1=11 at value1
  change z1=0 at upper1
  change SevenColumn.carry A1 0=1 at lower1
  rw [lower1,upper1] at tail2
  obtain ⟨A2,z2,s3,list2,bound2,bit2,reverse2,image2,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
  obtain ⟨value2,upper2,lower2⟩ :=
    nongrowing_inverse_unique 3 A2 1 0 z2
      (by decide) (by decide) (by decide) bound2 (by decide) bit2 reverse2 image2
  change A2=1 at value2
  change z2=0 at upper2
  change SevenColumn.carry A2 1=0 at lower2
  rw [lower2,upper2] at tail3
  obtain ⟨A3,z3,s4,list3,bound3,bit3,reverse3,image3,tail4⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail3
  obtain ⟨value3,upper3,lower3⟩ :=
    nongrowing_inverse_unique 6 A3 0 0 z3
      (by decide) (by decide) (by decide) bound3 (by decide) bit3 reverse3 image3
  change A3=3 at value3
  change z3=0 at upper3
  change SevenColumn.carry A3 0=0 at lower3
  rw [lower3,upper3] at tail4
  refine ⟨s4,?_,tail4⟩
  rw [list0,list1,list2,list3,value0,value1,value2,value3] <;> rfl

private theorem five_two_seven_sixteen_view
    (p s : List Nat) (no : NoOverflow ([5,2,7,16]++p) s 0 0) :
    ∃ r, s=[2,11,3,8]++r ∧ NoOverflow p r 0 0 := by
  obtain ⟨A0,z0,s1,list0,bound0,bit0,reverse0,image0,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons no
  obtain ⟨value0,upper0,lower0⟩ :=
    nongrowing_inverse_unique 5 A0 0 0 z0
      (by decide) (by decide) (by decide) bound0 (by decide) bit0 reverse0 image0
  change A0=2 at value0
  change z0=1 at upper0
  change SevenColumn.carry A0 0=0 at lower0
  rw [lower0,upper0] at tail1
  obtain ⟨A1,z1,s2,list1,bound1,bit1,reverse1,image1,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  obtain ⟨value1,upper1,lower1⟩ :=
    nongrowing_inverse_unique 2 A1 0 1 z1
      (by decide) (by decide) (by decide) bound1 (by decide) bit1 reverse1 image1
  change A1=11 at value1
  change z1=0 at upper1
  change SevenColumn.carry A1 0=1 at lower1
  rw [lower1,upper1] at tail2
  obtain ⟨A2,z2,s3,list2,bound2,bit2,reverse2,image2,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
  obtain ⟨value2,upper2,lower2⟩ :=
    nongrowing_inverse_unique 7 A2 1 0 z2
      (by decide) (by decide) (by decide) bound2 (by decide) bit2 reverse2 image2
  change A2=3 at value2
  change z2=0 at upper2
  change SevenColumn.carry A2 1=0 at lower2
  rw [lower2,upper2] at tail3
  obtain ⟨A3,z3,s4,list3,bound3,bit3,reverse3,image3,tail4⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail3
  obtain ⟨value3,upper3,lower3⟩ :=
    nongrowing_inverse_unique 16 A3 0 0 z3
      (by decide) (by decide) (by decide) bound3 (by decide) bit3 reverse3 image3
  change A3=8 at value3
  change z3=0 at upper3
  change SevenColumn.carry A3 0=0 at lower3
  rw [lower3,upper3] at tail4
  refine ⟨s4,?_,tail4⟩
  rw [list0,list1,list2,list3,value0,value1,value2,value3] <;> rfl

private theorem two_eleven_one_one_view
    (p s : List Nat) (no : NoOverflow ([2,11,1,1]++p) s 0 0) :
    ∃ r, s=[1,5,10,10]++r ∧ NoOverflow p r 1 0 := by
  obtain ⟨A0,z0,s1,list0,bound0,bit0,reverse0,image0,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons no
  obtain ⟨value0,upper0,lower0⟩ :=
    nongrowing_inverse_unique 2 A0 0 0 z0
      (by decide) (by decide) (by decide) bound0 (by decide) bit0 reverse0 image0
  change A0=1 at value0
  change z0=0 at upper0
  change SevenColumn.carry A0 0=0 at lower0
  rw [lower0,upper0] at tail1
  obtain ⟨A1,z1,s2,list1,bound1,bit1,reverse1,image1,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  obtain ⟨value1,upper1,lower1⟩ :=
    nongrowing_inverse_unique 11 A1 0 0 z1
      (by decide) (by decide) (by decide) bound1 (by decide) bit1 reverse1 image1
  change A1=5 at value1
  change z1=1 at upper1
  change SevenColumn.carry A1 0=0 at lower1
  rw [lower1,upper1] at tail2
  obtain ⟨A2,z2,s3,list2,bound2,bit2,reverse2,image2,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
  obtain ⟨value2,upper2,lower2⟩ :=
    nongrowing_inverse_unique 1 A2 0 1 z2
      (by decide) (by decide) (by decide) bound2 (by decide) bit2 reverse2 image2
  change A2=10 at value2
  change z2=1 at upper2
  change SevenColumn.carry A2 0=1 at lower2
  rw [lower2,upper2] at tail3
  obtain ⟨A3,z3,s4,list3,bound3,bit3,reverse3,image3,tail4⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail3
  obtain ⟨value3,upper3,lower3⟩ :=
    nongrowing_inverse_unique 1 A3 1 1 z3
      (by decide) (by decide) (by decide) bound3 (by decide) bit3 reverse3 image3
  change A3=10 at value3
  change z3=0 at upper3
  change SevenColumn.carry A3 1=1 at lower3
  rw [lower3,upper3] at tail4
  refine ⟨s4,?_,tail4⟩
  rw [list0,list1,list2,list3,value0,value1,value2,value3] <;> rfl

private theorem two_eleven_one_three_view
    (p s : List Nat) (no : NoOverflow ([2,11,1,3]++p) s 0 0) :
    ∃ r, s=[1,5,10,11]++r ∧ NoOverflow p r 1 0 := by
  obtain ⟨A0,z0,s1,list0,bound0,bit0,reverse0,image0,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons no
  obtain ⟨value0,upper0,lower0⟩ :=
    nongrowing_inverse_unique 2 A0 0 0 z0
      (by decide) (by decide) (by decide) bound0 (by decide) bit0 reverse0 image0
  change A0=1 at value0
  change z0=0 at upper0
  change SevenColumn.carry A0 0=0 at lower0
  rw [lower0,upper0] at tail1
  obtain ⟨A1,z1,s2,list1,bound1,bit1,reverse1,image1,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  obtain ⟨value1,upper1,lower1⟩ :=
    nongrowing_inverse_unique 11 A1 0 0 z1
      (by decide) (by decide) (by decide) bound1 (by decide) bit1 reverse1 image1
  change A1=5 at value1
  change z1=1 at upper1
  change SevenColumn.carry A1 0=0 at lower1
  rw [lower1,upper1] at tail2
  obtain ⟨A2,z2,s3,list2,bound2,bit2,reverse2,image2,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
  obtain ⟨value2,upper2,lower2⟩ :=
    nongrowing_inverse_unique 1 A2 0 1 z2
      (by decide) (by decide) (by decide) bound2 (by decide) bit2 reverse2 image2
  change A2=10 at value2
  change z2=1 at upper2
  change SevenColumn.carry A2 0=1 at lower2
  rw [lower2,upper2] at tail3
  obtain ⟨A3,z3,s4,list3,bound3,bit3,reverse3,image3,tail4⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail3
  obtain ⟨value3,upper3,lower3⟩ :=
    nongrowing_inverse_unique 3 A3 1 1 z3
      (by decide) (by decide) (by decide) bound3 (by decide) bit3 reverse3 image3
  change A3=11 at value3
  change z3=0 at upper3
  change SevenColumn.carry A3 1=1 at lower3
  rw [lower3,upper3] at tail4
  refine ⟨s4,?_,tail4⟩
  rw [list0,list1,list2,list3,value0,value1,value2,value3] <;> rfl

private theorem two_eleven_three_eight_view
    (p s : List Nat) (no : NoOverflow ([2,11,3,8]++p) s 0 0) :
    ∃ r, s=[1,5,11,13]++r ∧ NoOverflow p r 1 1 := by
  obtain ⟨A0,z0,s1,list0,bound0,bit0,reverse0,image0,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons no
  obtain ⟨value0,upper0,lower0⟩ :=
    nongrowing_inverse_unique 2 A0 0 0 z0
      (by decide) (by decide) (by decide) bound0 (by decide) bit0 reverse0 image0
  change A0=1 at value0
  change z0=0 at upper0
  change SevenColumn.carry A0 0=0 at lower0
  rw [lower0,upper0] at tail1
  obtain ⟨A1,z1,s2,list1,bound1,bit1,reverse1,image1,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  obtain ⟨value1,upper1,lower1⟩ :=
    nongrowing_inverse_unique 11 A1 0 0 z1
      (by decide) (by decide) (by decide) bound1 (by decide) bit1 reverse1 image1
  change A1=5 at value1
  change z1=1 at upper1
  change SevenColumn.carry A1 0=0 at lower1
  rw [lower1,upper1] at tail2
  obtain ⟨A2,z2,s3,list2,bound2,bit2,reverse2,image2,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
  obtain ⟨value2,upper2,lower2⟩ :=
    nongrowing_inverse_unique 3 A2 0 1 z2
      (by decide) (by decide) (by decide) bound2 (by decide) bit2 reverse2 image2
  change A2=11 at value2
  change z2=1 at upper2
  change SevenColumn.carry A2 0=1 at lower2
  rw [lower2,upper2] at tail3
  obtain ⟨A3,z3,s4,list3,bound3,bit3,reverse3,image3,tail4⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail3
  obtain ⟨value3,upper3,lower3⟩ :=
    nongrowing_inverse_unique 8 A3 1 1 z3
      (by decide) (by decide) (by decide) bound3 (by decide) bit3 reverse3 image3
  change A3=13 at value3
  change z3=1 at upper3
  change SevenColumn.carry A3 1=1 at lower3
  rw [lower3,upper3] at tail4
  refine ⟨s4,?_,tail4⟩
  rw [list0,list1,list2,list3,value0,value1,value2,value3] <;> rfl


private theorem source_104640
    (s : List Nat) (no : NoOverflow [10,4,6,4,0] s 0 0) : s=[5,2,3,2,0] := by
  obtain ⟨r,whole,tail0⟩ := ten_four_six_four_view [0] s no
  obtain ⟨A0,z0,r1,list0,bound0,bit0,reverse0,image0,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have scalar0 : A0=0 ∧ z0=0 ∧ SevenColumn.carry A0 0=0 := by
    simp only [SevenColumn.carry] at reverse0
    simp only [SevenColumn.lowDigit] at image0
    have value : A0=0 := by omega
    have upper : z0=0 := by omega
    exact ⟨value,upper,by rw [value] <;> decide⟩
  obtain ⟨value0,upper0,lower0⟩ := scalar0
  rw [lower0,upper0] at tail1
  cases tail1
  rw [whole,list0,value0] <;> rfl

private theorem source_52320
    (s : List Nat) (no : NoOverflow [5,2,3,2,0] s 0 0) : s=[2,11,1,1,0] := by
  obtain ⟨r,whole,tail0⟩ := five_two_three_two_view [0] s no
  obtain ⟨A0,z0,r1,list0,bound0,bit0,reverse0,image0,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have scalar0 : A0=0 ∧ z0=0 ∧ SevenColumn.carry A0 0=0 := by
    simp only [SevenColumn.carry] at reverse0
    simp only [SevenColumn.lowDigit] at image0
    have value : A0=0 := by omega
    have upper : z0=0 := by omega
    exact ⟨value,upper,by rw [value] <;> decide⟩
  obtain ⟨value0,upper0,lower0⟩ := scalar0
  rw [lower0,upper0] at tail1
  cases tail1
  rw [whole,list0,value0] <;> rfl

private theorem source_1046130
    (s : List Nat) (no : NoOverflow [10,4,6,13,0] s 0 0) : s=[5,2,3,6,10] := by
  obtain ⟨r,whole,tail0⟩ := ten_four_six_thirteen_view [0] s no
  obtain ⟨A0,z0,r1,list0,bound0,bit0,reverse0,image0,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have scalar0 : A0=10 ∧ z0=0 ∧ SevenColumn.carry A0 0=1 := by
    simp only [SevenColumn.carry] at reverse0
    simp only [SevenColumn.lowDigit] at image0
    have value : A0=10 := by omega
    have upper : z0=0 := by omega
    exact ⟨value,upper,by rw [value] <;> decide⟩
  obtain ⟨value0,upper0,lower0⟩ := scalar0
  rw [lower0,upper0] at tail1
  cases tail1
  rw [whole,list0,value0] <;> rfl

private theorem source_523610
    (s : List Nat) (no : NoOverflow [5,2,3,6,10] s 0 0) : s=[2,11,1,3,5] := by
  obtain ⟨r,whole,tail0⟩ := five_two_three_six_view [10] s no
  obtain ⟨A0,z0,r1,list0,bound0,bit0,reverse0,image0,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  obtain ⟨value0,upper0,lower0⟩ :=
    nongrowing_inverse_unique 10 A0 0 0 z0
      (by decide) (by decide) (by decide) bound0 (by decide) bit0 reverse0 image0
  change A0=5 at value0
  change z0=0 at upper0
  change SevenColumn.carry A0 0=0 at lower0
  rw [lower0,upper0] at tail1
  cases tail1
  rw [whole,list0,value0] <;> rfl

private theorem source_211135
    (s : List Nat) (no : NoOverflow [2,11,1,3,5] s 0 0) : s=[1,5,10,11,2] := by
  obtain ⟨r,whole,tail0⟩ := two_eleven_one_three_view [5] s no
  obtain ⟨A0,z0,r1,list0,bound0,bit0,reverse0,image0,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  obtain ⟨value0,upper0,lower0⟩ :=
    nongrowing_inverse_unique 5 A0 1 0 z0
      (by decide) (by decide) (by decide) bound0 (by decide) bit0 reverse0 image0
  change A0=2 at value0
  change z0=0 at upper0
  change SevenColumn.carry A0 1=0 at lower0
  rw [lower0,upper0] at tail1
  cases tail1
  rw [whole,list0,value0] <;> rfl

private theorem source_104151309
    (s : List Nat) (no : NoOverflow [10,4,15,13,0,9] s 0 0) : s=[5,2,7,16,9,14] := by
  obtain ⟨r,whole,tail0⟩ := ten_four_fifteen_thirteen_view [0,9] s no
  obtain ⟨A0,z0,r1,list0,bound0,bit0,reverse0,image0,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have scalar0 : A0=9 ∧ z0=1 ∧ SevenColumn.carry A0 1=1 := by
    simp only [SevenColumn.carry] at reverse0
    simp only [SevenColumn.lowDigit] at image0
    have value : A0=9 := by omega
    have upper : z0=1 := by omega
    exact ⟨value,upper,by rw [value] <;> decide⟩
  obtain ⟨value0,upper0,lower0⟩ := scalar0
  rw [lower0,upper0] at tail1
  obtain ⟨A1,z1,r2,list1,bound1,bit1,reverse1,image1,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have scalar1 : A1=14 ∧ z1=0 ∧ SevenColumn.carry A1 1=1 := by
    simp only [SevenColumn.carry] at reverse1
    simp only [SevenColumn.lowDigit] at image1
    have value : A1=14 := by omega
    have upper : z1=0 := by omega
    exact ⟨value,upper,by rw [value] <;> decide⟩
  obtain ⟨value1,upper1,lower1⟩ := scalar1
  rw [lower1,upper1] at tail2
  cases tail2
  rw [whole,list0,list1,value0,value1] <;> rfl

private theorem source_1041513018
    (s : List Nat) (no : NoOverflow [10,4,15,13,0,18] s 0 0) : s=[5,2,7,16,9,18] := by
  obtain ⟨r,whole,tail0⟩ := ten_four_fifteen_thirteen_view [0,18] s no
  obtain ⟨A0,z0,r1,list0,bound0,bit0,reverse0,image0,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have scalar0 : A0=9 ∧ z0=1 ∧ SevenColumn.carry A0 1=1 := by
    simp only [SevenColumn.carry] at reverse0
    simp only [SevenColumn.lowDigit] at image0
    have value : A0=9 := by omega
    have upper : z0=1 := by omega
    exact ⟨value,upper,by rw [value] <;> decide⟩
  obtain ⟨value0,upper0,lower0⟩ := scalar0
  rw [lower0,upper0] at tail1
  obtain ⟨A1,z1,r2,list1,bound1,bit1,reverse1,image1,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have scalar1 : A1=18 ∧ z1=1 ∧ SevenColumn.carry A1 1=1 := by
    simp only [SevenColumn.carry] at reverse1
    simp only [SevenColumn.lowDigit] at image1
    have value : A1=18 := by omega
    have upper : z1=1 := by omega
    exact ⟨value,upper,by rw [value] <;> decide⟩
  obtain ⟨value1,upper1,lower1⟩ := scalar1
  rw [lower1,upper1] at tail2
  cases tail2
  rw [whole,list0,list1,value0,value1] <;> rfl

private theorem source_52716914
    (s : List Nat) (no : NoOverflow [5,2,7,16,9,14] s 0 0) : s=[2,11,3,8,4,17] := by
  obtain ⟨r,whole,tail0⟩ := five_two_seven_sixteen_view [9,14] s no
  obtain ⟨A0,z0,r1,list0,bound0,bit0,reverse0,image0,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have scalar0 : A0=4 ∧ z0=1 ∧ SevenColumn.carry A0 0=0 := by
    simp only [SevenColumn.carry] at reverse0
    simp only [SevenColumn.lowDigit] at image0
    have value : A0=4 := by omega
    have upper : z0=1 := by omega
    exact ⟨value,upper,by rw [value] <;> decide⟩
  obtain ⟨value0,upper0,lower0⟩ := scalar0
  rw [lower0,upper0] at tail1
  obtain ⟨A1,z1,r2,list1,bound1,bit1,reverse1,image1,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  obtain ⟨value1,upper1,lower1⟩ :=
    nongrowing_inverse_unique 14 A1 0 1 z1
      (by decide) (by decide) (by decide) bound1 (by decide) bit1 reverse1 image1
  change A1=17 at value1
  change z1=0 at upper1
  change SevenColumn.carry A1 0=1 at lower1
  rw [lower1,upper1] at tail2
  cases tail2
  rw [whole,list0,list1,value0,value1] <;> rfl

private theorem source_21138417
    (s : List Nat) (no : NoOverflow [2,11,3,8,4,17] s 0 0) : s=[1,5,11,13,11,18] := by
  obtain ⟨r,whole,tail0⟩ := two_eleven_three_eight_view [4,17] s no
  obtain ⟨A0,z0,r1,list0,bound0,bit0,reverse0,image0,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  obtain ⟨value0,upper0,lower0⟩ :=
    nongrowing_inverse_unique 4 A0 1 1 z0
      (by decide) (by decide) (by decide) bound0 (by decide) bit0 reverse0 image0
  change A0=11 at value0
  change z0=1 at upper0
  change SevenColumn.carry A0 1=1 at lower0
  rw [lower0,upper0] at tail1
  obtain ⟨A1,z1,r2,list1,bound1,bit1,reverse1,image1,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  obtain ⟨value1,upper1,lower1⟩ :=
    nongrowing_inverse_unique 17 A1 1 1 z1
      (by decide) (by decide) (by decide) bound1 (by decide) bit1 reverse1 image1
  change A1=18 at value1
  change z1=0 at upper1
  change SevenColumn.carry A1 1=1 at lower1
  rw [lower1,upper1] at tail2
  cases tail2
  rw [whole,list0,list1,value0,value1] <;> rfl

private theorem source_1041513918
    (s : List Nat) (no : NoOverflow [10,4,15,13,9,18] s 0 0) : s=[5,2,7,16,14,8] := by
  obtain ⟨r,whole,tail0⟩ := ten_four_fifteen_thirteen_view [9,18] s no
  obtain ⟨A0,z0,r1,list0,bound0,bit0,reverse0,image0,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have scalar0 : A0=14 ∧ z0=0 ∧ SevenColumn.carry A0 1=1 := by
    simp only [SevenColumn.carry] at reverse0
    simp only [SevenColumn.lowDigit] at image0
    have value : A0=14 := by omega
    have upper : z0=0 := by omega
    exact ⟨value,upper,by rw [value] <;> decide⟩
  obtain ⟨value0,upper0,lower0⟩ := scalar0
  rw [lower0,upper0] at tail1
  obtain ⟨A1,z1,r2,list1,bound1,bit1,reverse1,image1,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have scalar1 : A1=8 ∧ z1=1 ∧ SevenColumn.carry A1 1=0 := by
    simp only [SevenColumn.carry] at reverse1
    simp only [SevenColumn.lowDigit] at image1
    have value : A1=8 := by omega
    have upper : z1=1 := by omega
    exact ⟨value,upper,by rw [value] <;> decide⟩
  obtain ⟨value1,upper1,lower1⟩ := scalar1
  rw [lower1,upper1] at tail2
  cases tail2
  rw [whole,list0,list1,value0,value1] <;> rfl

private theorem source_52716148
    (s : List Nat) (no : NoOverflow [5,2,7,16,14,8] s 0 0) : s=[2,11,3,8,7,4] := by
  obtain ⟨r,whole,tail0⟩ := five_two_seven_sixteen_view [14,8] s no
  obtain ⟨A0,z0,r1,list0,bound0,bit0,reverse0,image0,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  obtain ⟨value0,upper0,lower0⟩ :=
    nongrowing_inverse_unique 14 A0 0 0 z0
      (by decide) (by decide) (by decide) bound0 (by decide) bit0 reverse0 image0
  change A0=7 at value0
  change z0=0 at upper0
  change SevenColumn.carry A0 0=0 at lower0
  rw [lower0,upper0] at tail1
  obtain ⟨A1,z1,r2,list1,bound1,bit1,reverse1,image1,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  obtain ⟨value1,upper1,lower1⟩ :=
    nongrowing_inverse_unique 8 A1 0 0 z1
      (by decide) (by decide) (by decide) bound1 (by decide) bit1 reverse1 image1
  change A1=4 at value1
  change z1=0 at upper1
  change SevenColumn.carry A1 0=0 at lower1
  rw [lower1,upper1] at tail2
  cases tail2
  rw [whole,list0,list1,value0,value1] <;> rfl

private theorem source_2113874
    (s : List Nat) (no : NoOverflow [2,11,3,8,7,4] s 0 0) : s=[1,5,11,13,13,1] := by
  obtain ⟨r,whole,tail0⟩ := two_eleven_three_eight_view [7,4] s no
  obtain ⟨A0,z0,r1,list0,bound0,bit0,reverse0,image0,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  obtain ⟨value0,upper0,lower0⟩ :=
    nongrowing_inverse_unique 7 A0 1 1 z0
      (by decide) (by decide) (by decide) bound0 (by decide) bit0 reverse0 image0
  change A0=13 at value0
  change z0=0 at upper0
  change SevenColumn.carry A0 1=1 at lower0
  rw [lower0,upper0] at tail1
  obtain ⟨A1,z1,r2,list1,bound1,bit1,reverse1,image1,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  obtain ⟨value1,upper1,lower1⟩ :=
    nongrowing_inverse_unique 4 A1 1 0 z1
      (by decide) (by decide) (by decide) bound1 (by decide) bit1 reverse1 image1
  change A1=1 at value1
  change z1=1 at upper1
  change SevenColumn.carry A1 1=0 at lower1
  rw [lower1,upper1] at tail2
  cases tail2
  rw [whole,list0,list1,value0,value1] <;> rfl

private theorem source_52361418
    (s : List Nat) (no : NoOverflow [5,2,3,6,14,18] s 0 0) : s=[2,11,1,3,7,9] := by
  obtain ⟨r,whole,tail0⟩ := five_two_three_six_view [14,18] s no
  obtain ⟨A0,z0,r1,list0,bound0,bit0,reverse0,image0,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  obtain ⟨value0,upper0,lower0⟩ :=
    nongrowing_inverse_unique 14 A0 0 0 z0
      (by decide) (by decide) (by decide) bound0 (by decide) bit0 reverse0 image0
  change A0=7 at value0
  change z0=0 at upper0
  change SevenColumn.carry A0 0=0 at lower0
  rw [lower0,upper0] at tail1
  obtain ⟨A1,z1,r2,list1,bound1,bit1,reverse1,image1,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have scalar1 : A1=9 ∧ z1=0 ∧ SevenColumn.carry A1 0=0 := by
    simp only [SevenColumn.carry] at reverse1
    simp only [SevenColumn.lowDigit] at image1
    have value : A1=9 := by omega
    have upper : z1=0 := by omega
    exact ⟨value,upper,by rw [value] <;> decide⟩
  obtain ⟨value1,upper1,lower1⟩ := scalar1
  rw [lower1,upper1] at tail2
  cases tail2
  rw [whole,list0,list1,value0,value1] <;> rfl

private theorem source_2111379
    (s : List Nat) (no : NoOverflow [2,11,1,3,7,9] s 0 0) : s=[1,5,10,11,3,4] := by
  obtain ⟨r,whole,tail0⟩ := two_eleven_one_three_view [7,9] s no
  obtain ⟨A0,z0,r1,list0,bound0,bit0,reverse0,image0,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  obtain ⟨value0,upper0,lower0⟩ :=
    nongrowing_inverse_unique 7 A0 1 0 z0
      (by decide) (by decide) (by decide) bound0 (by decide) bit0 reverse0 image0
  change A0=3 at value0
  change z0=0 at upper0
  change SevenColumn.carry A0 1=0 at lower0
  rw [lower0,upper0] at tail1
  obtain ⟨A1,z1,r2,list1,bound1,bit1,reverse1,image1,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  have scalar1 : A1=4 ∧ z1=1 ∧ SevenColumn.carry A1 0=0 := by
    simp only [SevenColumn.carry] at reverse1
    simp only [SevenColumn.lowDigit] at image1
    have value : A1=4 := by omega
    have upper : z1=1 := by omega
    exact ⟨value,upper,by rw [value] <;> decide⟩
  obtain ⟨value1,upper1,lower1⟩ := scalar1
  rw [lower1,upper1] at tail2
  cases tail2
  rw [whole,list0,list1,value0,value1] <;> rfl


private theorem source_211110_impossible
    (s : List Nat) (no : NoOverflow [2,11,1,1,0] s 0 0) : False := by
  obtain ⟨_r,_whole,tail⟩ := two_eleven_one_one_view [0] s no
  obtain ⟨A,z,_r1,_list,_hA,_hz,reverse,image,_tail⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail
  exact Actual196TwoFourteenOuterOneZero.zero_low_one_high_zero_impossible A z reverse image

private theorem source_1041540_impossible
    (s : List Nat) (no : NoOverflow [10,4,15,4,0] s 0 0) : False := by
  obtain ⟨_r,_whole,tail⟩ := ten_four_fifteen_four_view [0] s no
  obtain ⟨A,z,_r1,_list,_hA,_hz,reverse,image,_tail⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail
  exact Actual196TwoFourteenOuterOneZero.zero_low_one_high_zero_impossible A z reverse image

private theorem source_52716918_impossible
    (s : List Nat) (no : NoOverflow [5,2,7,16,9,18] s 0 0) : False := by
  obtain ⟨_r,_whole,tail0⟩ := five_two_seven_sixteen_view [9,18] s no
  obtain ⟨A,z,_r1,_list,_hA,hz,reverse,image,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  have value : A=4 := by
    simp only [SevenColumn.carry] at reverse
    simp only [SevenColumn.lowDigit] at image
    omega
  have upper : z=1 := by
    simp only [SevenColumn.lowDigit,value] at image
    omega
  have lower : SevenColumn.carry A 0=0 := by rw [value] <;> decide
  rw [lower,upper] at tail1
  obtain ⟨B,u,_r2,_list2,hB,hu,reverseB,imageB,_tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  exact Actual196FourteenSourceNineReturnSlice.nongrowing_eighteen_upper_one_impossible
    B u hB hu reverseB imageB

private theorem source_104613918
    (s : List Nat) (no : NoOverflow [10,4,6,13,9,18] s 0 0) :
    s=[5,2,3,6,14,18] := by
  obtain ⟨r,whole,tail0⟩ := ten_four_six_thirteen_view [9,18] s no
  obtain ⟨A,z,r1,list0,hA,hz,reverse,image,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail0
  rcases fourCutRight[low_zero_high_one_nine] A z hA hz reverse image with nine | fourteen
  · have upper : z=1 := by
      simp only [SevenColumn.carry,nine] at reverse
      omega
    have lower : SevenColumn.carry A 0=0 := by rw [nine] <;> decide
    rw [lower,upper] at tail1
    obtain ⟨B,u,_r2,_list2,hB,hu,reverseB,imageB,_tail2⟩ :=
      Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
    exact False.elim (Actual196FourteenSourceNineReturnSlice.nongrowing_eighteen_upper_one_impossible
      B u hB hu reverseB imageB)
  · have upper : z=1 := by
      simp only [SevenColumn.lowDigit,fourteen] at image
      omega
    have lower : SevenColumn.carry A 0=1 := by rw [fourteen] <;> decide
    rw [lower,upper] at tail1
    obtain ⟨B,u,_r2,list1,hB,hu,reverseB,imageB,tail2⟩ :=
      Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
    have value : B=18 := by
      simp only [SevenColumn.carry] at reverseB
      simp only [SevenColumn.lowDigit] at imageB
      omega
    cases tail2
    rw [whole,list0,list1,fourteen,value] <;> rfl


private theorem ten_four_fifteen_mode
    (T : Nat) (q : Nat → Nat) (K : Nat)
    (ad : Admissible K q) (room : 4≤K)
    (word : wordPrefix (nextColumns q K) 4=[10,4,15,T]) :
    DecimalDigits.carry q K=0 := by
  by_cases zero : DecimalDigits.carry q K=0
  · exact zero
  · have bounded := DecimalDigits.carry_bounded q K ad.2.2.1 K (Nat.le_refl K)
    have one : DecimalDigits.carry q K=1 := by omega
    have tail := (fourCutBand[ten_head_growing_four_frame]
      4 15 T q K ad room one word).2
    exact False.elim (fourCutParent[ten_four_fifteen_growing_impossible] T _ tail)

private theorem ten_four_six_thirteen_dead
    (s : List Nat) (tail : OverflowTail [4,6,13] s 9 0 1) : False := by
  obtain ⟨A,z,_s1,_list1,_hA,hz,outer,second,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail
  obtain ⟨B,u,_s2,_list2,hB,hu,reverseA,third,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail1
  obtain ⟨C,v,_s3,_list3,_hC,hv,reverseB,fourth,_tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail2
  have zOne : z=1 := by simp only [SevenColumn.carry] at outer; omega
  have aFourteen : A=14 := by
    simp only [SevenColumn.carry] at reverseA
    simp only [SevenColumn.lowDigit] at second
    omega
  have lowA : SevenColumn.carry A 0=1 := by rw [aFourteen] <;> decide
  rw [aFourteen,zOne] at reverseA
  rw [lowA,aFourteen] at third
  have first := growing_source_balance 5 1 1 B u v
    (by decide) (by decide) (by decide) hB hu hv reverseA third reverseB
  rw [first.1] at reverseB
  rw [lowA,first.2,first.1] at fourth
  have bounds := growing_output_bounds 1 u 13 C v hu hv reverseB fourth
  omega

private theorem ten_four_six_thirteen_mode
    (q : Nat → Nat) (K : Nat) (ad : Admissible K q) (room : 4≤K)
    (word : wordPrefix (nextColumns q K) 4=[10,4,6,13]) :
    DecimalDigits.carry q K=0 := by
  by_cases zero : DecimalDigits.carry q K=0
  · exact zero
  · have bounded := DecimalDigits.carry_bounded q K ad.2.2.1 K (Nat.le_refl K)
    have one : DecimalDigits.carry q K=1 := by omega
    have tail := (fourCutBand[ten_head_growing_four_frame]
      4 6 13 q K ad room one word).2
    exact False.elim (ten_four_six_thirteen_dead _ tail)

private theorem ten_four_six_four_zero_dead
    (s : List Nat) (tail : OverflowTail [4,6,4,0] s 9 0 1) : False := by
  obtain ⟨A,z,_s1,_list1,_hA,hz,outer,second,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail
  obtain ⟨B,u,_s2,_list2,hB,hu,reverseA,third,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail1
  obtain ⟨C,v,_s3,_list3,hC,hv,reverseB,fourth,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail2
  obtain ⟨D,w,_s4,_list4,_hD,hw,reverseC,fifth,_tail4⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail3
  have zOne : z=1 := by simp only [SevenColumn.carry] at outer; omega
  have aFourteen : A=14 := by
    simp only [SevenColumn.carry] at reverseA
    simp only [SevenColumn.lowDigit] at second
    omega
  have lowA : SevenColumn.carry A 0=1 := by rw [aFourteen] <;> decide
  rw [aFourteen,zOne] at reverseA
  rw [lowA,aFourteen] at third
  have first := growing_source_balance 5 1 1 B u v
    (by decide) (by decide) (by decide) hB hu hv reverseA third reverseB
  rw [first.1] at reverseB
  rw [lowA,first.2,first.1] at fourth
  have next := growing_source_balance 1 3 u C v w
    (by decide) (by decide) hu hC hv hw reverseB fourth reverseC
  rw [next.1] at reverseC
  rw [lowA,first.2,next.2,next.1] at fifth
  have bounds := growing_output_bounds 3 v 0 D w hv hw reverseC fifth
  omega

private theorem ten_four_six_four_zero_mode
    (q : Nat → Nat) (K : Nat) (ad : Admissible K q) (room : 5≤K)
    (word : wordPrefix (nextColumns q K) 5=[10,4,6,4,0]) :
    DecimalDigits.carry q K=0 := by
  by_cases zero : DecimalDigits.carry q K=0
  · exact zero
  · have bounded := DecimalDigits.carry_bounded q K ad.2.2.1 K (Nat.le_refl K)
    have one : DecimalDigits.carry q K=1 := by omega
    have four := congrArg (fun xs : List Nat => xs.take 4) word
    change wordPrefix (nextColumns q K) 4=[10,4,6,4] at four
    have head := (fourCutBand[ten_head_growing_four_frame]
      4 6 4 q K ad (by omega) one four).1
    have tail := actual_overflowTail q K 1 4 ad (by decide) (by omega) one
    rw [Nat.sub_self,show K-1+1=K by omega,one] at tail
    change OverflowTail (segment (nextColumns q K) 1 4) (segment q 1 4)
      (q 0) (SevenColumn.carry (q 0) 0) 1 at tail
    have rest := congrArg List.tail word
    change segment (nextColumns q K) 1 4=[4,6,4,0] at rest
    rw [rest,head] at tail
    exact False.elim (ten_four_six_four_zero_dead _ tail)

private theorem one_five_ten_eleven_floor
    (V : Nat) (s : List Nat)
    (tail : OverflowTail [5,10,11,V] s 10 1 1) : 4≤V := by
  obtain ⟨A,z,_s1,_list1,hA,hz,outer,second,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail
  obtain ⟨B,u,_s2,_list2,hB,hu,reverseA,third,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail1
  obtain ⟨C,v,_s3,_list3,hC,hv,reverseB,fourth,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail2
  obtain ⟨D,w,_s4,_list4,_hD,hw,reverseC,fifth,_tail4⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail3
  have first := growing_source_balance 1 4 1 A z u
    (by decide) (by decide) (by decide) hA hz hu outer second reverseA
  rw [first.1] at reverseA
  rw [first.2,first.1] at third
  have middle := growing_source_balance 4 6 z B u v
    (by decide) (by decide) hz hB hu hv reverseA third reverseB
  rw [middle.1] at reverseB
  rw [first.2,middle.2,middle.1] at fourth
  have last := growing_source_balance 6 5 u C v w
    (by decide) (by decide) hu hC hv hw reverseB fourth reverseC
  rw [last.1] at reverseC
  rw [first.2,middle.2,last.2,last.1] at fifth
  have bound := (growing_output_bounds 5 v V D w hv hw reverseC fifth).1
  omega

private theorem actual_one_five_ten_eleven_small_impossible
    (t W V : Nat) (d : Nat → Nat) (room : 6≤W) (small : V≤3)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[1,5,10,11,V]) : False := by
  have first := congrArg (fun xs : List Nat => xs.getD 0 0) word
  change columnSum d W 0=1 at first
  have positive := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t W d (by omega) can
  obtain ⟨e,K,ce,width,columns,mode⟩ :=
    actual_head_one_growing_predecessor t W d positive (by omega) can first
  have sameWidth : K+1=W := by simpa [nextWidth,mode] using width
  have image := (fourCutCap[image_five] (columnSum e K) K W d (by omega) columns).trans word
  have tail := (fourCutCap[head_one_five_tail] (columnSum e K) K 5 10 11 V
    (canonical_admissible _ _ _ ce) (by omega) mode image).2
  have bound := one_five_ten_eleven_floor V _ tail
  omega

private theorem head_one_six_tail
    (q : Nat → Nat) (K A B C D E : Nat)
    (ad : Admissible K q) (room : 6≤K)
    (mode : DecimalDigits.carry q K=1)
    (word : wordPrefix (nextColumns q K) 6=[1,A,B,C,D,E]) :
    OverflowTail [A,B,C,D,E] (segment q 1 5) 10 1 1 := by
  have four := congrArg (fun xs : List Nat => xs.take 4) word
  change wordPrefix (nextColumns q K) 4=[1,A,B,C] at four
  have head := (Actual196FourteenSourceEighteenZeroReturn.growing_four_frame
    1 A B C (by decide) (by decide) q K ad (by omega) mode four).1
  have tail := actual_overflowTail q K 1 5 ad (by decide) (by omega) mode
  rw [Nat.sub_self,show K-1+1=K by omega,mode] at tail
  change OverflowTail (segment (nextColumns q K) 1 5) (segment q 1 5)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at tail
  have rest := congrArg List.tail word
  change segment (nextColumns q K) 1 5=[A,B,C,D,E] at rest
  rw [rest,head] at tail
  exact tail

private theorem one_five_eleven_thirteen_sixth_bounds
    (B F : Nat) (hB : 1≤B) (hB8 : B≤8) (s : List Nat)
    (tail : OverflowTail [5,11,13,6+B,F] s 10 1 1) :
    B≤F+1 ∧ F≤B+10 := by
  obtain ⟨A,z,_s1,_list1,hA,hz,outer,second,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail
  obtain ⟨C,u,_s2,_list2,hC,hu,reverseA,third,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail1
  obtain ⟨D,v,_s3,_list3,hD,hv,reverseC,fourth,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail2
  obtain ⟨E,w,_s4,_list4,hE,hw,reverseD,fifth,tail4⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail3
  obtain ⟨G,n,_s5,_list5,_hG,hn,reverseE,sixth,_tail5⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail4
  have first := growing_source_balance 1 4 1 A z u
    (by decide) (by decide) (by decide) hA hz hu outer second reverseA
  rw [first.1] at reverseA
  rw [first.2,first.1] at third
  have middle := growing_source_balance 4 7 z C u v
    (by decide) (by decide) hz hC hu hv reverseA third reverseC
  rw [middle.1] at reverseC
  rw [first.2,middle.2,middle.1] at fourth
  have fourthBalance := growing_source_balance 7 6 u D v w
    (by decide) (by decide) hu hD hv hw reverseC fourth reverseD
  rw [fourthBalance.1] at reverseD
  rw [first.2,middle.2,fourthBalance.2,fourthBalance.1] at fifth
  have fifthBalance := growing_source_balance 6 B v E w n
    hB hB8 hv hE hw hn reverseD fifth reverseE
  rw [fifthBalance.1] at reverseE
  rw [first.2,middle.2,fourthBalance.2,fifthBalance.2,fifthBalance.1] at sixth
  exact growing_output_bounds B w F G n hw hn reverseE sixth

private theorem actual_one_five_eleven_thirteen_sixth_bounds
    (t W B F : Nat) (d : Nat → Nat) (room : 7≤W)
    (hB : 1≤B) (hB8 : B≤8)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[1,5,11,13,6+B,F]) :
    B≤F+1 ∧ F≤B+10 := by
  have head := congrArg (fun xs : List Nat => xs.getD 0 0) word
  change columnSum d W 0=1 at head
  have positive := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t W d (by omega) can
  obtain ⟨e,K,ce,width,columns,mode⟩ :=
    actual_head_one_growing_predecessor t W d positive (by omega) can head
  have sameWidth : K+1=W := by simpa [nextWidth,mode] using width
  have image := (fourCutParent[image_six] (columnSum e K) K W d (by omega) columns).trans word
  have tail := head_one_six_tail (columnSum e K) K 5 11 13 (6+B) F
    (canonical_admissible _ _ _ ce) (by omega) mode image
  exact one_five_eleven_thirteen_sixth_bounds B F hB hB8 _ tail


private theorem actual_104640_impossible
    (t W : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[10,4,6,4,0]) : False := by
  obtain ⟨e,K,stepE,sameK,noE⟩ :=
    fourCutRight[actual_five_previous] t W d [10,4,6,4,0] room can word
      ten_four_six_four_zero_mode
  have sourceE := source_104640 _ noE
  have fourE := congrArg (fun xs : List Nat => xs.take 4) sourceE
  change wordPrefix (columnSum e K) 4=[5,2,3,2] at fourE
  obtain ⟨f,J,cf,sameJ,_widthF,columnsF,modeF,_noFourF⟩ :=
    actual_nongrowing_four_relation (t-1) K 5 2 3 2 e (by omega) stepE.1 fourE
      (fourCutTerminal[five_two_forward_nongrowing] 3 2)
  have imageF := (fourCutCap[image_five] (columnSum f J) J K e (by omega) columnsF).trans sourceE
  have noF := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
    (columnSum f J) J 5 [5,2,3,2,0] (canonical_admissible _ _ _ cf) (by omega) modeF imageF
  have sourceF := source_52320 _ noF
  have fourF := congrArg (fun xs : List Nat => xs.take 4) sourceF
  change wordPrefix (columnSum f J) 4=[2,11,1,1] at fourF
  obtain ⟨g,N,cg,sameN,_widthG,columnsG,modeG,_noFourG⟩ :=
    Actual196BandP1TerminalHistories.actual_two_eleven_four_nongrowing_predecessor
      ((t-1)-1) J 1 1 f (by omega) cf fourF
  have imageG := (fourCutCap[image_five] (columnSum g N) N J f (by omega) columnsG).trans sourceF
  have noG := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
    (columnSum g N) N 5 [2,11,1,1,0] (canonical_admissible _ _ _ cg) (by omega) modeG imageG
  exact source_211110_impossible _ noG

private theorem actual_1046130_impossible
    (t W : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[10,4,6,13,0]) : False := by
  obtain ⟨e,K,stepE,sameK,noE⟩ :=
    fourCutRight[actual_five_previous] t W d [10,4,6,13,0] room can word
      (fun q K ad roomK wordK =>
      ten_four_six_thirteen_mode q K ad (by omega)
        (congrArg (fun xs : List Nat => xs.take 4) wordK))
  have sourceE := source_1046130 _ noE
  have fourE := congrArg (fun xs : List Nat => xs.take 4) sourceE
  change wordPrefix (columnSum e K) 4=[5,2,3,6] at fourE
  obtain ⟨f,J,cf,sameJ,_widthF,columnsF,modeF,_noFourF⟩ :=
    actual_nongrowing_four_relation (t-1) K 5 2 3 6 e (by omega) stepE.1 fourE
      (fourCutTerminal[five_two_forward_nongrowing] 3 6)
  have imageF := (fourCutCap[image_five] (columnSum f J) J K e (by omega) columnsF).trans sourceE
  have noF := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
    (columnSum f J) J 5 [5,2,3,6,10] (canonical_admissible _ _ _ cf) (by omega) modeF imageF
  have sourceF := source_523610 _ noF
  have fourF := congrArg (fun xs : List Nat => xs.take 4) sourceF
  change wordPrefix (columnSum f J) 4=[2,11,1,3] at fourF
  obtain ⟨g,N,cg,sameN,_widthG,columnsG,modeG,_noFourG⟩ :=
    Actual196BandP1TerminalHistories.actual_two_eleven_four_nongrowing_predecessor
      ((t-1)-1) J 1 3 f (by omega) cf fourF
  have imageG := (fourCutCap[image_five] (columnSum g N) N J f (by omega) columnsG).trans sourceF
  have noG := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
    (columnSum g N) N 5 [2,11,1,3,5] (canonical_admissible _ _ _ cg) (by omega) modeG imageG
  have sourceG := source_211135 _ noG
  exact actual_one_five_ten_eleven_small_impossible
    (((t-1)-1)-1) N 2 g (by omega) (by decide) cg sourceG

private theorem actual_1041540_impossible
    (t W : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[10,4,15,4,0]) : False := by
  obtain ⟨e,K,stepE,sameK,noE⟩ :=
    fourCutRight[actual_five_previous] t W d [10,4,15,4,0] room can word
      (fun q K ad roomK wordK =>
      ten_four_fifteen_mode 4 q K ad (by omega)
        (congrArg (fun xs : List Nat => xs.take 4) wordK))
  exact source_1041540_impossible _ noE

private theorem actual_104151309_impossible
    (t W : Nat) (d : Nat → Nat) (room : 7≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[10,4,15,13,0,9]) : False := by
  have four := congrArg (fun xs : List Nat => xs.take 4) word
  change wordPrefix (columnSum d W) 4=[10,4,15,13] at four
  obtain ⟨e,K,ce,sameK,_widthE,columnsE,modeE,_noFourE⟩ :=
    actual_nongrowing_four_relation t W 10 4 15 13 d (by omega) can four
      (ten_four_fifteen_mode 13)
  have imageE := (fourCutParent[image_six] (columnSum e K) K W d (by omega) columnsE).trans word
  have noE := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
    (columnSum e K) K 6 [10,4,15,13,0,9] (canonical_admissible _ _ _ ce) (by omega) modeE imageE
  have sourceE := source_104151309 _ noE
  have fourE := congrArg (fun xs : List Nat => xs.take 4) sourceE
  change wordPrefix (columnSum e K) 4=[5,2,7,16] at fourE
  obtain ⟨f,J,cf,sameJ,_widthF,columnsF,modeF,_noFourF⟩ :=
    actual_nongrowing_four_relation (t-1) K 5 2 7 16 e (by omega) ce fourE
      (fourCutTerminal[five_two_forward_nongrowing] 7 16)
  have imageF := (fourCutParent[image_six] (columnSum f J) J K e (by omega) columnsF).trans sourceE
  have noF := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
    (columnSum f J) J 6 [5,2,7,16,9,14] (canonical_admissible _ _ _ cf) (by omega) modeF imageF
  have sourceF := source_52716914 _ noF
  have fourF := congrArg (fun xs : List Nat => xs.take 4) sourceF
  change wordPrefix (columnSum f J) 4=[2,11,3,8] at fourF
  obtain ⟨g,N,cg,sameN,_widthG,columnsG,modeG,_noFourG⟩ :=
    Actual196BandP1TerminalHistories.actual_two_eleven_four_nongrowing_predecessor
      ((t-1)-1) J 3 8 f (by omega) cf fourF
  have imageG := (fourCutParent[image_six] (columnSum g N) N J f (by omega) columnsG).trans sourceF
  have noG := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
    (columnSum g N) N 6 [2,11,3,8,4,17] (canonical_admissible _ _ _ cg) (by omega) modeG imageG
  have sourceG := source_21138417 _ noG
  have bounds := actual_one_five_eleven_thirteen_sixth_bounds
    (((t-1)-1)-1) N 5 18 g (by omega) (by decide) (by decide) cg sourceG
  omega

private theorem actual_1041513018_impossible
    (t W : Nat) (d : Nat → Nat) (room : 7≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[10,4,15,13,0,18]) : False := by
  have four := congrArg (fun xs : List Nat => xs.take 4) word
  change wordPrefix (columnSum d W) 4=[10,4,15,13] at four
  obtain ⟨e,K,ce,sameK,_widthE,columnsE,modeE,_noFourE⟩ :=
    actual_nongrowing_four_relation t W 10 4 15 13 d (by omega) can four
      (ten_four_fifteen_mode 13)
  have imageE := (fourCutParent[image_six] (columnSum e K) K W d (by omega) columnsE).trans word
  have noE := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
    (columnSum e K) K 6 [10,4,15,13,0,18] (canonical_admissible _ _ _ ce) (by omega) modeE imageE
  have sourceE := source_1041513018 _ noE
  have fourE := congrArg (fun xs : List Nat => xs.take 4) sourceE
  change wordPrefix (columnSum e K) 4=[5,2,7,16] at fourE
  obtain ⟨f,J,cf,sameJ,_widthF,columnsF,modeF,_noFourF⟩ :=
    actual_nongrowing_four_relation (t-1) K 5 2 7 16 e (by omega) ce fourE
      (fourCutTerminal[five_two_forward_nongrowing] 7 16)
  have imageF := (fourCutParent[image_six] (columnSum f J) J K e (by omega) columnsF).trans sourceE
  have noF := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
    (columnSum f J) J 6 [5,2,7,16,9,18] (canonical_admissible _ _ _ cf) (by omega) modeF imageF
  exact source_52716918_impossible _ noF

private theorem actual_1041513918_impossible
    (t W : Nat) (d : Nat → Nat) (room : 7≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[10,4,15,13,9,18]) : False := by
  have four := congrArg (fun xs : List Nat => xs.take 4) word
  change wordPrefix (columnSum d W) 4=[10,4,15,13] at four
  obtain ⟨e,K,ce,sameK,_widthE,columnsE,modeE,_noFourE⟩ :=
    actual_nongrowing_four_relation t W 10 4 15 13 d (by omega) can four
      (ten_four_fifteen_mode 13)
  have imageE := (fourCutParent[image_six] (columnSum e K) K W d (by omega) columnsE).trans word
  have noE := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
    (columnSum e K) K 6 [10,4,15,13,9,18] (canonical_admissible _ _ _ ce) (by omega) modeE imageE
  have sourceE := source_1041513918 _ noE
  have fourE := congrArg (fun xs : List Nat => xs.take 4) sourceE
  change wordPrefix (columnSum e K) 4=[5,2,7,16] at fourE
  obtain ⟨f,J,cf,sameJ,_widthF,columnsF,modeF,_noFourF⟩ :=
    actual_nongrowing_four_relation (t-1) K 5 2 7 16 e (by omega) ce fourE
      (fourCutTerminal[five_two_forward_nongrowing] 7 16)
  have imageF := (fourCutParent[image_six] (columnSum f J) J K e (by omega) columnsF).trans sourceE
  have noF := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
    (columnSum f J) J 6 [5,2,7,16,14,8] (canonical_admissible _ _ _ cf) (by omega) modeF imageF
  have sourceF := source_52716148 _ noF
  have fourF := congrArg (fun xs : List Nat => xs.take 4) sourceF
  change wordPrefix (columnSum f J) 4=[2,11,3,8] at fourF
  obtain ⟨g,N,cg,sameN,_widthG,columnsG,modeG,_noFourG⟩ :=
    Actual196BandP1TerminalHistories.actual_two_eleven_four_nongrowing_predecessor
      ((t-1)-1) J 3 8 f (by omega) cf fourF
  have imageG := (fourCutParent[image_six] (columnSum g N) N J f (by omega) columnsG).trans sourceF
  have noG := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
    (columnSum g N) N 6 [2,11,3,8,7,4] (canonical_admissible _ _ _ cg) (by omega) modeG imageG
  have sourceG := source_2113874 _ noG
  have bounds := actual_one_five_eleven_thirteen_sixth_bounds
    (((t-1)-1)-1) N 7 1 g (by omega) (by decide) (by decide) cg sourceG
  omega

private theorem actual_104613918_impossible
    (t W : Nat) (d : Nat → Nat) (room : 7≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[10,4,6,13,9,18]) : False := by
  have four := congrArg (fun xs : List Nat => xs.take 4) word
  change wordPrefix (columnSum d W) 4=[10,4,6,13] at four
  obtain ⟨e,K,ce,sameK,_widthE,columnsE,modeE,_noFourE⟩ :=
    actual_nongrowing_four_relation t W 10 4 6 13 d (by omega) can four
      (ten_four_six_thirteen_mode)
  have imageE := (fourCutParent[image_six] (columnSum e K) K W d (by omega) columnsE).trans word
  have noE := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
    (columnSum e K) K 6 [10,4,6,13,9,18] (canonical_admissible _ _ _ ce) (by omega) modeE imageE
  have sourceE := source_104613918 _ noE
  have fourE := congrArg (fun xs : List Nat => xs.take 4) sourceE
  change wordPrefix (columnSum e K) 4=[5,2,3,6] at fourE
  obtain ⟨f,J,cf,sameJ,_widthF,columnsF,modeF,_noFourF⟩ :=
    actual_nongrowing_four_relation (t-1) K 5 2 3 6 e (by omega) ce fourE
      (fourCutTerminal[five_two_forward_nongrowing] 3 6)
  have imageF := (fourCutParent[image_six] (columnSum f J) J K e (by omega) columnsF).trans sourceE
  have noF := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
    (columnSum f J) J 6 [5,2,3,6,14,18] (canonical_admissible _ _ _ cf) (by omega) modeF imageF
  have sourceF := source_52361418 _ noF
  have fourF := congrArg (fun xs : List Nat => xs.take 4) sourceF
  change wordPrefix (columnSum f J) 4=[2,11,1,3] at fourF
  obtain ⟨g,N,cg,sameN,_widthG,columnsG,modeG,_noFourG⟩ :=
    Actual196BandP1TerminalHistories.actual_two_eleven_four_nongrowing_predecessor
      ((t-1)-1) J 1 3 f (by omega) cf fourF
  have imageG := (fourCutParent[image_six] (columnSum g N) N J f (by omega) columnsG).trans sourceF
  have noG := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
    (columnSum g N) N 6 [2,11,1,3,7,9] (canonical_admissible _ _ _ cg) (by omega) modeG imageG
  have sourceG := source_2111379 _ noG
  have five := congrArg (fun xs : List Nat => xs.take 5) sourceG
  change wordPrefix (columnSum g N) 5=[1,5,10,11,3] at five
  exact actual_one_five_ten_eleven_small_impossible
    (((t-1)-1)-1) N 3 g (by omega) (by decide) cg five


private theorem high_second_source
    (b c : Nat) (hb : b<2) (hc : c<2) (s : List Nat)
    (no : NoOverflow [10,13,6+9*b,4+9*c] s 0 0) :
    s=[5,6,13+4*b,1+10*b+5*c] := by
  obtain ⟨A0,z0,s1,list0,bound0,bit0,reverse0,image0,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons no
  obtain ⟨value0,upper0,lower0⟩ :=
    nongrowing_inverse_unique 10 A0 0 0 z0
      (by decide) (by decide) (by decide) bound0 (by decide) bit0 reverse0 image0
  change A0=5 at value0
  change z0=0 at upper0
  change SevenColumn.carry A0 0=0 at lower0
  rw [lower0,upper0] at tail1
  obtain ⟨A1,z1,s2,list1,bound1,bit1,reverse1,image1,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail1
  obtain ⟨value1,upper1,lower1⟩ :=
    nongrowing_inverse_unique 13 A1 0 0 z1
      (by decide) (by decide) (by decide) bound1 (by decide) bit1 reverse1 image1
  change A1=6 at value1
  change z1=1 at upper1
  change SevenColumn.carry A1 0=0 at lower1
  rw [lower1,upper1] at tail2
  obtain ⟨A2,z2,s3,list2,bound2,bit2,reverse2,image2,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail2
  obtain ⟨value2,upper2,lower2⟩ :=
    nongrowing_inverse_unique (6+9*b) A2 0 1 z2
      (by omega) (by omega) (by omega) bound2 (by decide) bit2 reverse2 image2
  have entry2 : A2=13+4*b := by omega
  have upper : z2=b := by omega
  change SevenColumn.carry A2 0=1 at lower2
  rw [lower2,upper] at tail3
  obtain ⟨A3,z3,_s4,list3,bound3,bit3,reverse3,image3,tail4⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.nongrowing_uncons tail3
  have value3 := (nongrowing_inverse_unique (4+9*c) A3 1 b z3
    (by omega) (by omega) (by omega) bound3 (by decide) bit3 reverse3 image3).1
  have entry3 : A3=1+10*b+5*c := by omega
  cases tail4
  rw [list0,list1,list2,list3,value0,value1,entry2,entry3]

private theorem actual_high_second_impossible
    (t W b c : Nat) (d : Nat → Nat) (room : 5≤W) (hb : b<2) (hc : c<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 4=[10,13,6+9*b,4+9*c]) : False := by
  obtain ⟨e,K,ce,sameK,_width,_columns,_mode,no⟩ :=
    actual_nongrowing_four_relation t W 10 13 (6+9*b) (4+9*c) d room can word
      (Actual196TwoFourteenOuterOneZero.five_family_ten_large_second_nongrowing
        13 (6+9*b) (4+9*c) (by decide))
  have source := high_second_source b c hb hc _ no
  have casesB : b=0 ∨ b=1 := by omega
  rcases casesB with rfl | rfl
  · have fixed : wordPrefix (columnSum e K) 4=[5,6,13,1+5*c] := by
      simpa only [Nat.mul_zero,Nat.add_zero,Nat.zero_add] using source
    exact Actual196BandP1EscapeRestriction.actual_five_six_thirteen_small_impossible
      (t-1) K (1+5*c) e (by omega) (by omega) ce fixed
  · have fixed : wordPrefix (columnSum e K) 4=[5,6,17,11+5*c] := by
      simpa only [Nat.mul_one,Nat.reduceAdd] using source
    have fourth := (Actual196BandP1EscapeRestriction.actual_five_six_seventeen_history
      (t-1) K (11+5*c) e (by omega) ce fixed).1
    omega


private theorem four_equal_ports
    (D c u v : Nat) (hD : D<19) (hc : c<2) (hu : u<2) (hv : v<2)
    (reverse : SevenColumn.carry D v=u)
    (image : 4=SevenColumn.lowDigit D c+SevenColumn.lowDigit (4+9*c) u) :
    D=9*u ∧ SevenColumn.carry D c=u ∧ u≤c ∧ u≤v := by
  have casesC : c=0 ∨ c=1 := by omega
  have casesU : u=0 ∨ u=1 := by omega
  have casesV : v=0 ∨ v=1 := by omega
  rcases casesC with rfl | rfl <;>
    rcases casesU with rfl | rfl <;>
    rcases casesV with rfl | rfl
  all_goals
    simp only [SevenColumn.carry] at reverse
    simp only [SevenColumn.lowDigit] at image
    refine ⟨?_,?_,?_,?_⟩
    · omega
    · simp only [SevenColumn.carry]
      omega
    · omega
    · omega

private theorem following_nine_ports
    (E u v n : Nat) (_hE : E<19) (hu : u<2) (hv : v<2) (hn : n<2)
    (order : u≤v) (reverse : SevenColumn.carry E n=v)
    (image : 9=SevenColumn.lowDigit E u+SevenColumn.lowDigit (9*u) v) :
    E=9+9*v := by
  have casesU : u=0 ∨ u=1 := by omega
  have casesV : v=0 ∨ v=1 := by omega
  have casesN : n=0 ∨ n=1 := by omega
  rcases casesU with rfl | rfl <;>
    rcases casesV with rfl | rfl <;>
    rcases casesN with rfl | rfl <;>
    simp only [SevenColumn.carry] at reverse <;>
    simp only [SevenColumn.lowDigit] at image <;> omega

private theorem growing_source_family
    (s : List Nat) (tail : OverflowTail [5,10,10,4,9] s 10 1 1) :
    ∃ a b c u v, a<2 ∧ b<2 ∧ c<2 ∧ u<2 ∧ v<2 ∧ u≤c ∧ u≤v ∧
      s=[4+9*a,6+9*b,4+9*c,9*u,9+9*v] := by
  obtain ⟨A,z,s1,list1,hA,hz,outer,second,tail1⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail
  obtain ⟨B,u,s2,list2,hB,hu,reverseA,third,tail2⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail1
  obtain ⟨C,v,s3,list3,hC,hv,reverseB,fourth,tail3⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail2
  obtain ⟨D,w,s4,list4,hD,hw,reverseC,fifth,tail4⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail3
  obtain ⟨E,n,_s5,list5,hE,hn,reverseD,sixth,tail5⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.overflow_uncons tail4
  cases tail5 with
  | nil terminal =>
    obtain ⟨m,hm,reverseE⟩ := terminal
    have first := growing_source_balance 1 4 1 A z u
      (by decide) (by decide) (by decide) hA hz hu outer second reverseA
    rw [first.1] at reverseA
    rw [first.2,first.1] at third
    have middle := growing_source_balance 4 6 z B u v
      (by decide) (by decide) hz hB hu hv reverseA third reverseB
    rw [middle.1] at reverseB
    rw [first.2,middle.2,middle.1] at fourth
    have fourthBalance := growing_source_balance 6 4 u C v w
      (by decide) (by decide) hu hC hv hw reverseB fourth reverseC
    rw [first.2,middle.2,fourthBalance.2,fourthBalance.1] at fifth
    have fifthBalance := four_equal_ports D v w n hD hv hw hn reverseD fifth
    rw [first.2,middle.2,fourthBalance.2,fifthBalance.2.1,fifthBalance.1] at sixth
    have last := following_nine_ports E w n m hE hw hn hm fifthBalance.2.2.2
      reverseE sixth
    refine ⟨z,u,v,w,n,hz,hu,hv,hw,hn,fifthBalance.2.2.1,fifthBalance.2.2.2,?_⟩
    rw [list1,list2,list3,list4,list5,first.1,middle.1,fourthBalance.1,fifthBalance.1,last]



private theorem actual_growing_family_impossible
    (t W a b c u v : Nat) (d : Nat → Nat) (room : 6≤W)
    (ha : a<2) (hb : b<2) (hc : c<2) (hu : u<2) (hv : v<2)
    (orderC : u≤c) (orderV : u≤v)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[10,4+9*a,6+9*b,4+9*c,9*u,9+9*v]) :
    False := by
  have wide : 7≤W := by
    by_cases enough : 7≤W
    · exact enough
    · have widthSix : W=6 := by omega
      have reflection := (canonical_admissible _ _ _ can).2.2.2.1 0 (by omega)
      rw [show W-1-0=5 by omega] at reflection
      have first := congrArg (fun xs : List Nat => xs.getD 0 0) word
      have sixth := congrArg (fun xs : List Nat => xs.getD 5 0) word
      change columnSum d W 0=10 at first
      change columnSum d W 5=9+9*v at sixth
      omega
  have casesA : a=0 ∨ a=1 := by omega
  rcases casesA with rfl | rfl
  · have casesB : b=0 ∨ b=1 := by omega
    have casesC : c=0 ∨ c=1 := by omega
    rcases casesB with rfl | rfl <;> rcases casesC with rfl | rfl
    · have uZero : u=0 := by omega
      rcases uZero with rfl
      have five := congrArg (fun xs : List Nat => xs.take 5) word
      change wordPrefix (columnSum d W) 5=[10,4,6,4,0] at five
      exact actual_104640_impossible t W d (by omega) can five
    · have casesU : u=0 ∨ u=1 := by omega
      rcases casesU with rfl | rfl
      · have five := congrArg (fun xs : List Nat => xs.take 5) word
        change wordPrefix (columnSum d W) 5=[10,4,6,13,0] at five
        exact actual_1046130_impossible t W d (by omega) can five
      · have vOne : v=1 := by omega
        rcases vOne with rfl
        exact actual_104613918_impossible t W d wide can word
    · have uZero : u=0 := by omega
      rcases uZero with rfl
      have five := congrArg (fun xs : List Nat => xs.take 5) word
      change wordPrefix (columnSum d W) 5=[10,4,15,4,0] at five
      exact actual_1041540_impossible t W d (by omega) can five
    · have casesU : u=0 ∨ u=1 := by omega
      rcases casesU with rfl | rfl
      · have casesV : v=0 ∨ v=1 := by omega
        rcases casesV with rfl | rfl
        · exact actual_104151309_impossible t W d wide can word
        · exact actual_1041513018_impossible t W d wide can word
      · have vOne : v=1 := by omega
        rcases vOne with rfl
        exact actual_1041513918_impossible t W d wide can word
  · have four := congrArg (fun xs : List Nat => xs.take 4) word
    change wordPrefix (columnSum d W) 4=[10,13,6+9*b,4+9*c] at four
    exact actual_high_second_impossible t W b c d (by omega) hb hc can four

theorem actual_one_five_ten_ten_four_nine_impossible
    (t W : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[1,5,10,10,4,9]) : False := by
  have wide : 7≤W := by
    by_cases enough : 7≤W
    · exact enough
    · have widthSix : W=6 := by omega
      have reflection := (canonical_admissible _ _ _ can).2.2.2.1 1 (by omega)
      rw [show W-1-1=4 by omega] at reflection
      have second := congrArg (fun xs : List Nat => xs.getD 1 0) word
      have fifth := congrArg (fun xs : List Nat => xs.getD 4 0) word
      change columnSum d W 1=5 at second
      change columnSum d W 4=4 at fifth
      omega
  have first := congrArg (fun xs : List Nat => xs.getD 0 0) word
  change columnSum d W 0=1 at first
  have positive := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t W d (by omega) can
  obtain ⟨e,K,ce,width,columns,mode⟩ :=
    actual_head_one_growing_predecessor t W d positive (by omega) can first
  have sameWidth : K+1=W := by simpa [nextWidth,mode] using width
  have image := (fourCutParent[image_six] (columnSum e K) K W d (by omega) columns).trans word
  have ad := canonical_admissible _ _ _ ce
  have tail := head_one_six_tail (columnSum e K) K 5 10 10 4 9
    ad (by omega) mode image
  obtain ⟨a,b,c,u,v,ha,hb,hc,hu,hv,orderC,orderV,rest⟩ :=
    growing_source_family _ tail
  have four := congrArg (fun xs : List Nat => xs.take 4) image
  change wordPrefix (nextColumns (columnSum e K) K) 4=[1,5,10,10] at four
  have head := (Actual196FourteenSourceEighteenZeroReturn.growing_four_frame
    1 5 10 10 (by decide) (by decide) (columnSum e K) K ad (by omega) mode four).1
  have source : wordPrefix (columnSum e K) 6=[10,4+9*a,6+9*b,4+9*c,9*u,9+9*v] := by
    change columnSum e K 0 :: segment (columnSum e K) 1 5=_
    rw [head,rest]
  exact actual_growing_family_impossible (t-1) K a b c u v e (by omega)
    ha hb hc hu hv orderC orderV ce source

#print axioms actual_one_five_ten_ten_four_nine_impossible
end P196.Actual196NongrowthAdjacency.OneFiveTenTenFourNineExclusion
