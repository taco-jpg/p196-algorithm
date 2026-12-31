import P196.CapActualSixteenFifteenThirteenAncestorModes
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open SevenColumn (NoOverflow OverflowTail)
open CapActualSixteenFifteenThirteenAncestorModes

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @CapActualSixteenFifteenThirteenAncestorModes.actual_four_three_eighteen_fourth_lower
example
    (t L u : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[4,3,18,u]) : 8≤u :=
  CapActualSixteenFifteenThirteenAncestorModes.actual_four_three_eighteen_fourth_lower t L u d hL hd hp
#print axioms CapActualSixteenFifteenThirteenAncestorModes.actual_four_three_eighteen_fourth_lower

#check @CapActualSixteenFifteenThirteenAncestorModes.actual_eight_seven_sixteen_correlated_predecessor
example
    (t L w : Nat) (d : Nat → Nat) (hL : 5≤L) (hw : w<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[8,7,16,13+5*w]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      ((w=0 ∧ K+1=L ∧ DecimalDigits.carry (columnSum e K) K=1 ∧
        ∃ p, p<2 ∧ wordPrefix (columnSum e K) 4=[17,9,6,7+9*p] ∧
          OverflowTail [7,16,13] (segment (columnSum e K) 1 3) 17 1 1) ∨
       (w=1 ∧ K=L ∧ DecimalDigits.carry (columnSum e K) K=0 ∧
        wordPrefix (columnSum e K) 4=[4,3,18,8] ∧
        NoOverflow [8,7,16,18] (wordPrefix (columnSum e K) 4) 0 0)) :=
  CapActualSixteenFifteenThirteenAncestorModes.actual_eight_seven_sixteen_correlated_predecessor t L w d hL hw hd hp
#print axioms CapActualSixteenFifteenThirteenAncestorModes.actual_eight_seven_sixteen_correlated_predecessor

#check @CapActualSixteenFifteenThirteenAncestorModes.actual_sixteen_fifteen_thirteen_same_two_modes
example
    (t L w : Nat) (d : Nat → Nat) (hL : 5≤L) (hw : w<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[16,15,13,8+9*w]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K=L ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=0 ∧
      wordPrefix (columnSum e K) 4=[8,7,16,13+5*w] ∧
      NoOverflow [16,15,13,8+9*w] (wordPrefix (columnSum e K) 4) 0 0 ∧
      ∃ f H, Canonical (orbit 196 ((t-1)-1)) f H ∧
        nextWidth (columnSum f H) H=K ∧
        (∀ i, i<K → nextColumns (columnSum f H) H i=columnSum e K i) ∧
        ((w=0 ∧ H+1=K ∧ DecimalDigits.carry (columnSum f H) H=1 ∧
          ∃ p, p<2 ∧ wordPrefix (columnSum f H) 4=[17,9,6,7+9*p] ∧
            OverflowTail [7,16,13] (segment (columnSum f H) 1 3) 17 1 1) ∨
         (w=1 ∧ H=K ∧ DecimalDigits.carry (columnSum f H) H=0 ∧
          wordPrefix (columnSum f H) 4=[4,3,18,8] ∧
          NoOverflow [8,7,16,18] (wordPrefix (columnSum f H) 4) 0 0)) :=
  CapActualSixteenFifteenThirteenAncestorModes.actual_sixteen_fifteen_thirteen_same_two_modes t L w d hL hw hd hp
#print axioms CapActualSixteenFifteenThirteenAncestorModes.actual_sixteen_fifteen_thirteen_same_two_modes


#check @CapActualSixteenFifteenThirteenAncestorModes.actual_four_three_eighteen_fourth_lower
#check @CapActualSixteenFifteenThirteenAncestorModes.actual_eight_seven_sixteen_correlated_predecessor
#check @CapActualSixteenFifteenThirteenAncestorModes.actual_sixteen_fifteen_thirteen_same_two_modes
