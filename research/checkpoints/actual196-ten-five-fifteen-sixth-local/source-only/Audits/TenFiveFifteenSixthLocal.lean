import P196.Actual196NongrowthAdjacency.TenFiveFifteenSixthLocal
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Agent124.FastPred Actual196TwoFourteenOuterDescent
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

example
    (n : Nat) (s : List Nat) (hn : n<2)
    (no : NoOverflow [10,5,15,17,9,7+n] s 0 0) :
    s=[5,2,17,18,4,3+n] ∨ s=[5,2,17,18,9,3] := by
  exact P196.Actual196NongrowthAdjacency.TenFiveFifteenSixthLocal.c01_nongrowing_six_sources n s hn no

#print axioms P196.Actual196NongrowthAdjacency.TenFiveFifteenSixthLocal.c01_nongrowing_six_sources

example
    (n : Nat) (s : List Nat) (hn : n<2)
    (no : NoOverflow [5,2,17,18,4,3+n] s 0 0) :
    s=[2,11,8,9,2,1+n] := by
  exact P196.Actual196NongrowthAdjacency.TenFiveFifteenSixthLocal.first_arm_nongrowing_source n s hn no

#print axioms P196.Actual196NongrowthAdjacency.TenFiveFifteenSixthLocal.first_arm_nongrowing_source

example
    (s : List Nat) (no : NoOverflow [5,2,17,18,9,3] s 0 0) :
    s=[2,11,8,9,4,11] := by
  exact P196.Actual196NongrowthAdjacency.TenFiveFifteenSixthLocal.second_arm_nongrowing_source s no

#print axioms P196.Actual196NongrowthAdjacency.TenFiveFifteenSixthLocal.second_arm_nongrowing_source

example
    (n : Nat) (s : List Nat) (hn : n<2)
    (no : NoOverflow [2,11,8,9,2,1+n] s 0 0) :
    s=[1,5,14,4,1,n] ∨ s=[1,5,14,9,0,10+n] := by
  exact P196.Actual196NongrowthAdjacency.TenFiveFifteenSixthLocal.first_middle_nongrowing_sources n s hn no

#print axioms P196.Actual196NongrowthAdjacency.TenFiveFifteenSixthLocal.first_middle_nongrowing_sources

example
    (s : List Nat) (no : NoOverflow [2,11,8,9,4,11] s 0 0) :
    s=[1,5,14,4,2,5] ∨ s=[1,5,14,9,1,15] := by
  exact P196.Actual196NongrowthAdjacency.TenFiveFifteenSixthLocal.second_middle_nongrowing_sources s no

#print axioms P196.Actual196NongrowthAdjacency.TenFiveFifteenSixthLocal.second_middle_nongrowing_sources

example
    (V : Nat) (s : List Nat) (small : V≤2)
    (tail : OverflowTail [5,14,4,V] s 10 1 1) : False := by
  exact P196.Actual196NongrowthAdjacency.TenFiveFifteenSixthLocal.growing_four_small_fifth_dead V s small tail

#print axioms P196.Actual196NongrowthAdjacency.TenFiveFifteenSixthLocal.growing_four_small_fifth_dead

example
    (s : List Nat) (tail : OverflowTail [5,14,9,1,15] s 10 1 1) : False := by
  exact P196.Actual196NongrowthAdjacency.TenFiveFifteenSixthLocal.growing_nine_one_fifteen_dead s tail

#print axioms P196.Actual196NongrowthAdjacency.TenFiveFifteenSixthLocal.growing_nine_one_fifteen_dead

example
    (n : Nat) (s : List Nat) (_hn : n<2)
    (tail : OverflowTail [5,14,9,0,10+n] s 10 1 1) :
    n=0 ∧ s=[4,9,9,10,18] := by
  exact P196.Actual196NongrowthAdjacency.TenFiveFifteenSixthLocal.growing_nine_zero_sixth_selection n s _hn tail

#print axioms P196.Actual196NongrowthAdjacency.TenFiveFifteenSixthLocal.growing_nine_zero_sixth_selection
