import P196.Actual196NongrowthAdjacency.FiveNineFourZeroStrictFifth
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection OverflowCarryNormalization SevenColumn
open P196.Actual196NongrowthAdjacency.FiveNineFourZeroGrowingSelection
open P196.Actual196NongrowthAdjacency.FiveNineFourZeroGrowingEarlierHistory
open P196.Actual196NongrowthAdjacency.FiveNineFourZeroGrowingEarlierContradiction
set_option autoImplicit false
set_option Elab.async false

example
    (t L : Nat) (d : Nat → Nat) (room : 5≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=[14,13,9,9,18]) :
    False := by
  exact P196.Actual196NongrowthAdjacency.FiveNineFourZeroStrictFifth.actual_fourteen_thirteen_nine_nine_eighteen_impossible t L d room can word

#print axioms P196.Actual196NongrowthAdjacency.FiveNineFourZeroStrictFifth.actual_fourteen_thirteen_nine_nine_eighteen_impossible

example
    (t L K : Nat) (d e : Nat → Nat)
    (history : SameGrowingFour t L K d e) :
    (SameGrowingFour t L K d e ∧
      wordPrefix (columnSum e K) 4=[14,13,9,9] ∧
      OverflowTail [9,4,0] (segment (columnSum e K) 1 3) 14 1 1 ∧
      5≤K ∧
      DecimalDigits.carry (columnSum e K) (K-4)=1 ∧
      DecimalDigits.carry (columnSum e K) (K-5)<2 ∧
      forwardPrefix (wordPrefix (columnSum e K) 5)
        (DecimalDigits.carry (columnSum e K) (K-5))=
        wordPrefix (columnSum d L) 5 ∧
      columnSum d L 4≤9 ∧
      (columnSum d L 4=9 → columnSum e K 4=18)) ∧
    columnSum d L 4≤8 ∧
    9≤columnSum e K 4 ∧ columnSum e K 4≤17 ∧
    columnSum e K 4=columnSum d L 4+9 := by
  exact P196.Actual196NongrowthAdjacency.FiveNineFourZeroStrictFifth.same_growing_fifth_strict_selected t L K d e history

#print axioms P196.Actual196NongrowthAdjacency.FiveNineFourZeroStrictFifth.same_growing_fifth_strict_selected
