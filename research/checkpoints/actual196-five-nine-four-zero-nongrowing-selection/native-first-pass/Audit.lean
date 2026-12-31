import P196.Actual196NongrowthAdjacency.FiveNineFourZeroNongrowingSelection
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open P196.Actual196NongrowthAdjacency.FiveNineFourZeroNongrowingSelection
set_option autoImplicit false

example (s : List Nat) (h : NoOverflow [5,9,4,0] s 0 0) :
    s=[2,14,11,9] := nongrowing_five_nine_four_zero_source s h

example (t L K : Nat) (d e : Nat → Nat)
    (history : SameNongrowingFour t L K d e) :
    SameNongrowingFour t L K d e ∧
    wordPrefix (columnSum e K) 4=[2,14,11,9] ∧
    NoOverflow [5,9,4,0] (wordPrefix (columnSum e K) 4) 0 0 ∧
    DecimalDigits.carry (columnSum e K) 4=1 ∧
    DecimalDigits.carry (columnSum e K) (K-4)=1 :=
  same_nongrowing_four_selected t L K d e history

example (t L K : Nat) (d e : Nat → Nat)
    (history : SameNongrowingFour t L K d e)
    (fifth : columnSum d L 4=9 ∨ columnSum d L 4=14) :
    SameNongrowingFour t L K d e ∧
    wordPrefix (columnSum e K) 4=[2,14,11,9] ∧
    ((columnSum d L 4=9 ∧ columnSum e K 4=14 ∧
       DecimalDigits.carry (columnSum e K) (K-5)=0) ∨
     (columnSum d L 4=14 ∧ columnSum e K 4=16 ∧
       DecimalDigits.carry (columnSum e K) (K-5)=1)) :=
  same_nongrowing_fifth_selected t L K d e history fifth

#print axioms nongrowing_five_nine_four_zero_source
#print axioms same_nongrowing_four_selected
#print axioms same_nongrowing_fifth_selected
