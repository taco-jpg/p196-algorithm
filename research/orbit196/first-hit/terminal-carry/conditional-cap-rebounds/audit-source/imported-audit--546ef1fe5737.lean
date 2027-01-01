import P196.CapActualSixFourteenThirteenFifthIncomingModes
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open CapActualSixFourteenThirteenFifthIncomingModes
set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @CapActualSixFourteenThirteenFifthIncomingModes.actual_seven_eighteen_impossible
example
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 2=[7,18]) : False :=
  CapActualSixFourteenThirteenFifthIncomingModes.actual_seven_eighteen_impossible t L d hL hd hp
#print axioms CapActualSixFourteenThirteenFifthIncomingModes.actual_seven_eighteen_impossible

#check @CapActualSixFourteenThirteenFifthIncomingModes.actual_three_seven_six_fourteen_impossible
example
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[3,7,6,14]) : False :=
  CapActualSixFourteenThirteenFifthIncomingModes.actual_three_seven_six_fourteen_impossible t L d hL hd hp
#print axioms CapActualSixFourteenThirteenFifthIncomingModes.actual_three_seven_six_fourteen_impossible

#check @CapActualSixFourteenThirteenFifthIncomingModes.actual_six_fourteen_thirteen_fifth_same_modes
example
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[6,14,13,9,14]) :
    0<t ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ t-1<t ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      ((K=L ∧ DecimalDigits.carry (columnSum e K) K=0 ∧
          wordPrefix (columnSum e K) 5=[3,7,6,9,17] ∧
          NoOverflow [6,14,13,9,14] (wordPrefix (columnSum e K) 5) 0 0) ∨
       (K+1=L ∧ DecimalDigits.carry (columnSum e K) K=1 ∧
          wordPrefix (columnSum e K) 5=[15,8,14,4,9] ∧
          OverflowTail [14,13,9,14] (segment (columnSum e K) 1 4) 15 1 1)) :=
  CapActualSixFourteenThirteenFifthIncomingModes.actual_six_fourteen_thirteen_fifth_same_modes t L d hL hd hp
#print axioms CapActualSixFourteenThirteenFifthIncomingModes.actual_six_fourteen_thirteen_fifth_same_modes

#check @CapActualSixFourteenThirteenFifthIncomingModes.actual_seven_eighteen_impossible
#check @CapActualSixFourteenThirteenFifthIncomingModes.actual_three_seven_six_fourteen_impossible
#check @CapActualSixFourteenThirteenFifthIncomingModes.actual_six_fourteen_thirteen_fifth_same_modes
