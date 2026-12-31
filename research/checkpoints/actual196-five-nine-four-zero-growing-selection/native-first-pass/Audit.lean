import P196.Actual196NongrowthAdjacency.FiveNineFourZeroGrowingSelection

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection OverflowCarryNormalization SevenColumn
open P196.Actual196NongrowthAdjacency.FiveNineFourZeroGrowingSelection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

example
    (s : List Nat) (tail : OverflowTail [9,4,0] s 14 1 1) :
    s=[4,0,0] ∨ s=[13,0,0] ∨ s=[13,9,9] :=  five_nine_four_zero_overflow_tail s tail

example
    (t L K : Nat) (d e : Nat → Nat)
    (history : SameGrowingFour t L K d e) :
    SameGrowingFour t L K d e ∧
      wordPrefix (columnSum e K) 4=[14,13,9,9] ∧
      OverflowTail [9,4,0] (segment (columnSum e K) 1 3) 14 1 1 :=  same_growing_four_selected t L K d e history

example :
    ∀ (Y : Fin 19) (n : Fin 2),
      (forwardPrefix [14,13,9,9,Y.val] n.val).take 4=[5,9,4,0] →
      (Y.val+n.val)/10=1 ∧
      (forwardPrefix [14,13,9,9,Y.val] n.val).getD 4 0≤9 ∧
      ((forwardPrefix [14,13,9,9,Y.val] n.val).getD 4 0=9 → Y.val=18) :=
  growing_selected_fifth_scalar

example
    (t L K : Nat) (d e : Nat → Nat)
    (history : SameGrowingFour t L K d e) :
    SameGrowingFour t L K d e ∧
      wordPrefix (columnSum e K) 4=[14,13,9,9] ∧
      OverflowTail [9,4,0] (segment (columnSum e K) 1 3) 14 1 1 ∧
      5≤K ∧
      DecimalDigits.carry (columnSum e K) (K-4)=1 ∧
      DecimalDigits.carry (columnSum e K) (K-5)<2 ∧
      forwardPrefix (wordPrefix (columnSum e K) 5)
        (DecimalDigits.carry (columnSum e K) (K-5))=
        wordPrefix (columnSum d L) 5 ∧
      columnSum d L 4≤9 ∧
      (columnSum d L 4=9 → columnSum e K 4=18) :=  same_growing_fifth_selected t L K d e history

example
    (t L K : Nat) (d e : Nat → Nat)
    (history : SameGrowingFour t L K d e)
    (fifth : columnSum d L 4=14) : False :=  same_growing_fifth_fourteen_impossible t L K d e history fifth

example
    (t L K : Nat) (d e : Nat → Nat)
    (history : SameGrowingFour t L K d e)
    (fifth : columnSum d L 4=9) :
    SameGrowingFour t L K d e ∧
      wordPrefix (columnSum e K) 5=[14,13,9,9,18] :=  same_growing_fifth_nine_source t L K d e history fifth

example (t L K : Nat) (d e : Nat → Nat) :
    SameGrowingFour t L K d e =
      (Canonical (orbit 196 t) d L ∧
    Canonical (orbit 196 (t-1)) e K ∧
    4≤K ∧ K+1=L ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧
    wordPrefix (columnSum d L) 4=[5,9,4,0]) := rfl

#print axioms P196.Actual196NongrowthAdjacency.FiveNineFourZeroGrowingSelection.five_nine_four_zero_overflow_tail
#print axioms P196.Actual196NongrowthAdjacency.FiveNineFourZeroGrowingSelection.same_growing_four_selected
#print axioms P196.Actual196NongrowthAdjacency.FiveNineFourZeroGrowingSelection.growing_selected_fifth_scalar
#print axioms P196.Actual196NongrowthAdjacency.FiveNineFourZeroGrowingSelection.same_growing_fifth_selected
#print axioms P196.Actual196NongrowthAdjacency.FiveNineFourZeroGrowingSelection.same_growing_fifth_fourteen_impossible
#print axioms P196.Actual196NongrowthAdjacency.FiveNineFourZeroGrowingSelection.same_growing_fifth_nine_source
#print P196.Actual196NongrowthAdjacency.FiveNineFourZeroGrowingSelection.SameGrowingFour
