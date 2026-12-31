import P196.CapActualFourThreeEighteenEightAncestry
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open SevenColumn (NoOverflow OverflowTail)
open CapActualFourThreeEighteenEightAncestry
set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @CapActualFourThreeEighteenEightAncestry.actual_four_three_eighteen_eight_growing_predecessor
example
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[4,3,18,8]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ 5≤K ∧ K+1=L ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      wordPrefix (columnSum e K) 4=[13,9,8,0] ∧
      OverflowTail [3,18,8] (segment (columnSum e K) 1 3) 13 1 1 :=
  CapActualFourThreeEighteenEightAncestry.actual_four_three_eighteen_eight_growing_predecessor t L d hL hd hp
#print axioms CapActualFourThreeEighteenEightAncestry.actual_four_three_eighteen_eight_growing_predecessor

#check @CapActualFourThreeEighteenEightAncestry.actual_thirteen_nine_eight_zero_nongrowing_predecessor
example
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[13,9,8,0]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K=L ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=0 ∧
      wordPrefix (columnSum e K) 4=[6,14,13,9] ∧
      NoOverflow [13,9,8,0] (wordPrefix (columnSum e K) 4) 0 0 :=
  CapActualFourThreeEighteenEightAncestry.actual_thirteen_nine_eight_zero_nongrowing_predecessor t L d hL hd hp
#print axioms CapActualFourThreeEighteenEightAncestry.actual_thirteen_nine_eight_zero_nongrowing_predecessor

#check @CapActualFourThreeEighteenEightAncestry.actual_four_three_eighteen_eight_same_two_predecessors
example
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[4,3,18,8]) :
    ∃ e K f H,
      Canonical (orbit 196 (t-1)) e K ∧ 5≤K ∧ K+1=L ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      wordPrefix (columnSum e K) 4=[13,9,8,0] ∧
      OverflowTail [3,18,8] (segment (columnSum e K) 1 3) 13 1 1 ∧
      Canonical (orbit 196 ((t-1)-1)) f H ∧ H=K ∧
      nextWidth (columnSum f H) H=K ∧
      (∀ i, i<K → nextColumns (columnSum f H) H i=columnSum e K i) ∧
      DecimalDigits.carry (columnSum f H) H=0 ∧
      wordPrefix (columnSum f H) 4=[6,14,13,9] ∧
      NoOverflow [13,9,8,0] (wordPrefix (columnSum f H) 4) 0 0 :=
  CapActualFourThreeEighteenEightAncestry.actual_four_three_eighteen_eight_same_two_predecessors t L d hL hd hp
#print axioms CapActualFourThreeEighteenEightAncestry.actual_four_three_eighteen_eight_same_two_predecessors


#check @CapActualFourThreeEighteenEightAncestry.actual_four_three_eighteen_eight_growing_predecessor
#check @CapActualFourThreeEighteenEightAncestry.actual_thirteen_nine_eight_zero_nongrowing_predecessor
#check @CapActualFourThreeEighteenEightAncestry.actual_four_three_eighteen_eight_same_two_predecessors
