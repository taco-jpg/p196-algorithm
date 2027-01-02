import P196.Actual196HighFourthEighteenGrowingArmHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196HighFourthEighteenGrowingArmHistory.actual_fourteen_thirteen_nine_bit_history
example
    (t L b : Nat) (d : Nat → Nat) (hL0 : 5≤L) (hb : b<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[14,13,9,1+4*b]) :
    ∃ (e f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 (t-1)) e L ∧
      Canonical (orbit 196 ((t-1)-1)) f K ∧ 5≤K ∧ K+1=L ∧
      nextWidth (columnSum e L) L=L ∧
      (∀ j, j<L → nextColumns (columnSum e L) L j=columnSum d L j) ∧
      DecimalDigits.carry (columnSum e L) L=0 ∧
      nextWidth (columnSum f K) K=L ∧
      (∀ j, j<L → nextColumns (columnSum f K) K j=columnSum e L j) ∧
      DecimalDigits.carry (columnSum f K) K=1 ∧
      ((wordPrefix (columnSum e L) 4=[7,6,9,10+2*b] ∧
        wordPrefix (columnSum f K) 4=[16,9,9,2*b]) ∨
       (wordPrefix (columnSum e L) 4=[7,6,14,10+2*b] ∧
        (wordPrefix (columnSum f K) 4=[16,9,4,6+2*b] ∨
         wordPrefix (columnSum f K) 4=[16,9,4,15+2*b]))) := by
  exact @Actual196HighFourthEighteenGrowingArmHistory.actual_fourteen_thirteen_nine_bit_history t L b d hL0 hb hd hp

#print axioms Actual196HighFourthEighteenGrowingArmHistory.actual_fourteen_thirteen_nine_bit_history
