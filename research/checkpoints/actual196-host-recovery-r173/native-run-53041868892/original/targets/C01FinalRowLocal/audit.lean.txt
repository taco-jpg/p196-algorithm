import P196.Actual196NongrowthAdjacency.C01FinalRowLocal

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Agent124.FastPred Actual196TwoFourteenOuterDescent
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
set_option autoImplicit false
set_option Elab.async false

example
    (s : List Nat) (tail : OverflowTail [4,9,9,10,18] s 9 0 1) : False := by
  exact P196.Actual196NongrowthAdjacency.C01FinalRowLocal.final_row_growing_dead s tail

#print axioms P196.Actual196NongrowthAdjacency.C01FinalRowLocal.final_row_growing_dead

example
    (s : List Nat) (no : NoOverflow [10,4,9,9,10,18] s 0 0) :
    s=[5,2,4,9,15,8] ∨ s=[5,2,4,14,14,18] := by
  exact P196.Actual196NongrowthAdjacency.C01FinalRowLocal.final_row_nongrowing_sources s no

#print axioms P196.Actual196NongrowthAdjacency.C01FinalRowLocal.final_row_nongrowing_sources

example
    (s : List Nat) (no : NoOverflow [5,2,4,14,14,18] s 0 0) : False := by
  exact P196.Actual196NongrowthAdjacency.C01FinalRowLocal.second_arm_nongrowing_dead s no

#print axioms P196.Actual196NongrowthAdjacency.C01FinalRowLocal.second_arm_nongrowing_dead

example
    (s : List Nat) (no : NoOverflow [5,2,4,9,15,8] s 0 0) :
    s=[2,11,1,9,17,13] ∨ s=[2,11,1,14,17,3] := by
  exact P196.Actual196NongrowthAdjacency.C01FinalRowLocal.first_arm_nongrowing_sources s no

#print axioms P196.Actual196NongrowthAdjacency.C01FinalRowLocal.first_arm_nongrowing_sources

example
    (s : List Nat) (no : NoOverflow [2,11,1,9,17,13] s 0 0) :
    s=[1,5,10,14,8,6] := by
  exact P196.Actual196NongrowthAdjacency.C01FinalRowLocal.middle_nine_nongrowing_source s no

#print axioms P196.Actual196NongrowthAdjacency.C01FinalRowLocal.middle_nine_nongrowing_source

example
    (s : List Nat) (no : NoOverflow [2,11,1,14,17,3] s 0 0) :
    s=[1,5,10,16,18,1] := by
  exact P196.Actual196NongrowthAdjacency.C01FinalRowLocal.middle_fourteen_nongrowing_source s no

#print axioms P196.Actual196NongrowthAdjacency.C01FinalRowLocal.middle_fourteen_nongrowing_source

example
    (s : List Nat) (tail : OverflowTail [5,10,16,18,1] s 10 1 1) : False := by
  exact P196.Actual196NongrowthAdjacency.C01FinalRowLocal.middle_fourteen_growing_dead s tail

#print axioms P196.Actual196NongrowthAdjacency.C01FinalRowLocal.middle_fourteen_growing_dead

example
    (s : List Nat) (tail : OverflowTail [5,10,14,8,6] s 10 1 1) :
    (∃ a b c r, a<2 ∧ b<2 ∧ c<2 ∧ r<2 ∧
      s=[4+9*a,6+9*b,8+9*c,0,6+9*r]) ∨
    (∃ a b, a<2 ∧ b<2 ∧ s=[4+9*a,6+9*b,17,9,15]) := by
  exact P196.Actual196NongrowthAdjacency.C01FinalRowLocal.middle_nine_growing_sources s tail

#print axioms P196.Actual196NongrowthAdjacency.C01FinalRowLocal.middle_nine_growing_sources
