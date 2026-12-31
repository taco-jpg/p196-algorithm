import P196.Actual196NongrowthAdjacency.H59994LowerTwoStepHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection OverflowCarryNormalization
open Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.H59994LowerSixthSelection
set_option autoImplicit false
set_option Elab.async false

example
    (Z : Nat) (allowed : Z=10 ∨ Z=11 ∨ Z=15 ∨ Z=16) :
    prefixPredecessors [5,3,0,10,9,Z]=[[2,11,9,14,14,(Z-1)/2]] :=
  P196.Actual196NongrowthAdjacency.H59994LowerTwoStepHistory.lower_first_source_predecessors Z allowed
#print axioms P196.Actual196NongrowthAdjacency.H59994LowerTwoStepHistory.lower_first_source_predecessors

example
    (Z : Nat) (allowed : Z=5 ∨ Z=6) :
    prefixPredecessors [5,3,0,15,4,Z]=[[2,11,9,17,1,Z+7]] :=
  P196.Actual196NongrowthAdjacency.H59994LowerTwoStepHistory.lower_second_four_source_predecessors Z allowed
#print axioms P196.Actual196NongrowthAdjacency.H59994LowerTwoStepHistory.lower_second_four_source_predecessors

example
    (Z : Nat) (allowed : Z=5 ∨ Z=6) :
    prefixPredecessors [5,3,0,15,9,Z]=
      [[2,11,9,17,4,Z/2],[2,11,9,17,9,2]] :=
  P196.Actual196NongrowthAdjacency.H59994LowerTwoStepHistory.lower_second_nine_source_predecessors Z allowed
#print axioms P196.Actual196NongrowthAdjacency.H59994LowerTwoStepHistory.lower_second_nine_source_predecessors

example
    (t W : Nat) (d : Nat → Nat) (Y n : Nat)
    (room : 7≤W) (can : Canonical (orbit 196 t) d W)
    (lo : 2≤Y) (hi : Y≤4) (hn : n<2)
    (word : wordPrefix (columnSum d W) 6=[10,6,1,1,0,Y+9*n]) :
    ∃ e f : Nat → Nat,
      PreviousColumnRow t W d e W 0 ∧
      wordPrefix (columnSum e W) 6=[5,3,0,10,9,9+(Y+9*n+1)/2] ∧
      PreviousColumnRow (t-1) W e f W 0 ∧
      wordPrefix (columnSum f W) 6=[2,11,9,14,14,(9+(Y+9*n+1)/2-1)/2] ∧
      2≤t :=
  P196.Actual196NongrowthAdjacency.H59994LowerTwoStepHistory.actual_lower_first_two_steps t W d Y n room can lo hi hn word
#print axioms P196.Actual196NongrowthAdjacency.H59994LowerTwoStepHistory.actual_lower_first_two_steps

example :
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [2,11,9])=some 0 ∧
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [1,5,9])=some 0 ∧
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [1,5,14])=some 0 :=
  P196.Actual196NongrowthAdjacency.H59994LowerTwoStepHistory.remaining_lower_heads_invariant
#print axioms P196.Actual196NongrowthAdjacency.H59994LowerTwoStepHistory.remaining_lower_heads_invariant
