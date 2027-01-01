import P196.CapActualSeventeenNineThirteenUpperSourceObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open SevenColumn (OverflowTail NoOverflow)
open CapActualFifteenEightFourteenAncestorModes
open CapActualFourFourTwoFiveThirdEleven
open CapActualEightEightSelectedGrowingCorrelation
open CapActualSeventeenNineThirteenUpperSourceObstruction

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @CapActualSeventeenNineThirteenUpperSourceObstruction.actual_seventeen_nine_thirteen_seven_zero_impossible
example
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[17,9,13,7,0]) : False := by
  exact @CapActualSeventeenNineThirteenUpperSourceObstruction.actual_seventeen_nine_thirteen_seven_zero_impossible t L d hL hd hp

#print CapActualSeventeenNineThirteenUpperSourceObstruction.actual_seventeen_nine_thirteen_seven_zero_impossible
#print axioms CapActualSeventeenNineThirteenUpperSourceObstruction.actual_seventeen_nine_thirteen_seven_zero_impossible

#check @CapActualSeventeenNineThirteenUpperSourceObstruction.refine_eight_eight_upper_source_ordered
example
    (t L U : Nat) (d : Nat → Nat)
    (old : EightEightSelectedGrowingHistory t L U d) :
    EightEightUpperSourceOrderedHistory t L U d := by
  exact @CapActualSeventeenNineThirteenUpperSourceObstruction.refine_eight_eight_upper_source_ordered t L U d old

#print CapActualSeventeenNineThirteenUpperSourceObstruction.refine_eight_eight_upper_source_ordered
#print axioms CapActualSeventeenNineThirteenUpperSourceObstruction.refine_eight_eight_upper_source_ordered

#check @CapActualSeventeenNineThirteenUpperSourceObstruction.refine_fifteen_eight_upper_source_ordered
example
    (t L : Nat) (d : Nat → Nat)
    (old : FifteenEightSelectedGrowingHistory t L d) :
    FifteenEightUpperSourceOrderedHistory t L d := by
  exact @CapActualSeventeenNineThirteenUpperSourceObstruction.refine_fifteen_eight_upper_source_ordered t L d old

#print CapActualSeventeenNineThirteenUpperSourceObstruction.refine_fifteen_eight_upper_source_ordered
#print axioms CapActualSeventeenNineThirteenUpperSourceObstruction.refine_fifteen_eight_upper_source_ordered

#check @CapActualSeventeenNineThirteenUpperSourceObstruction.actual_six_fourteen_thirteen_upper_source_ordered
example
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[6,14,13,9,14]) :
    0<t ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ t-1<t ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      K+1=L ∧ DecimalDigits.carry (columnSum e K) K=1 ∧
      wordPrefix (columnSum e K) 5=[15,8,14,4,9] ∧
      OverflowTail [14,13,9,14] (segment (columnSum e K) 1 4) 15 1 1 ∧
      FifteenEightUpperSourceOrderedHistory (t-1) K e := by
  exact @CapActualSeventeenNineThirteenUpperSourceObstruction.actual_six_fourteen_thirteen_upper_source_ordered t L d hL hd hp

#print CapActualSeventeenNineThirteenUpperSourceObstruction.actual_six_fourteen_thirteen_upper_source_ordered
#print axioms CapActualSeventeenNineThirteenUpperSourceObstruction.actual_six_fourteen_thirteen_upper_source_ordered

#check @CapActualSeventeenNineThirteenUpperSourceObstruction.actual_seventeen_nine_thirteen_seven_zero_impossible
#check @CapActualSeventeenNineThirteenUpperSourceObstruction.refine_eight_eight_upper_source_ordered
#check @CapActualSeventeenNineThirteenUpperSourceObstruction.refine_fifteen_eight_upper_source_ordered
#check @CapActualSeventeenNineThirteenUpperSourceObstruction.actual_six_fourteen_thirteen_upper_source_ordered
