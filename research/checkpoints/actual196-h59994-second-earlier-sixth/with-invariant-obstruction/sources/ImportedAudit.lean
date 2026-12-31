import P196.Actual196NongrowthAdjacency.H59994SecondEarlierSixthRows
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection OverflowCarryNormalization
open Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.H59994SecondEarlierSixthRows
set_option autoImplicit false
set_option Elab.async false

example
    (Y : Nat) (lo : 2≤Y) (hi : Y≤4) :
    prefixPredecessors [1,7,7,2,1,Y] = secondEarlierRows Y := by
  exact P196.Actual196NongrowthAdjacency.H59994SecondEarlierSixthRows.selected_second_earlier_predecessors Y lo hi

#print axioms P196.Actual196NongrowthAdjacency.H59994SecondEarlierSixthRows.selected_second_earlier_predecessors

example
    (t W : Nat) (d e : Nat → Nat) (K mode Y : Nat)
    (history : PreviousColumnRow t W d e K mode)
    (sourceRoom : 6≤K) (targetRoom : 6≤W)
    (lo : 2≤Y) (hi : Y≤4)
    (word : wordPrefix (columnSum d W) 6=[1,7,7,2,1,Y]) :
    PreviousColumnRow t W d e K mode ∧
    wordPrefix (columnSum e K) 6∈secondEarlierRows Y ∧ mode=1 ∧ K+1=W := by
  exact P196.Actual196NongrowthAdjacency.H59994SecondEarlierSixthRows.supplied_second_earlier_sixth t W d e K mode Y history sourceRoom targetRoom lo hi word

#print axioms P196.Actual196NongrowthAdjacency.H59994SecondEarlierSixthRows.supplied_second_earlier_sixth

example :
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [10,6,1])=some 0 ∧
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [10,6,10])=some 0 ∧
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode [10,15,1])=some 0 := by
  exact P196.Actual196NongrowthAdjacency.H59994SecondEarlierSixthRows.remaining_growing_heads_invariant

#print axioms P196.Actual196NongrowthAdjacency.H59994SecondEarlierSixthRows.remaining_growing_heads_invariant
