import P196.CapActualSeventeenNineThirteenSourceFourteenHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open SevenColumn (OverflowTail NoOverflow)
open CapActualFifteenEightFourteenAncestorModes
open CapActualSeventeenNineThirteenUpperSourceObstruction
open CapActualEightNineSixteenSeventeenObstruction
open CapActualSeventeenNineThirteenSourceFourteenHistory

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @CapActualSeventeenNineThirteenSourceFourteenHistory.refine_eight_eight_source_fourteen
example
    (t L U : Nat) (d : Nat → Nat)
    (old : EightEightUpperSourceOrderedHistory t L U d) :
    EightEightSourceFourteenHistory t L U d := by
  exact @CapActualSeventeenNineThirteenSourceFourteenHistory.refine_eight_eight_source_fourteen t L U d old

#print CapActualSeventeenNineThirteenSourceFourteenHistory.refine_eight_eight_source_fourteen
#print axioms CapActualSeventeenNineThirteenSourceFourteenHistory.refine_eight_eight_source_fourteen

#check @CapActualSeventeenNineThirteenSourceFourteenHistory.refine_fifteen_eight_source_fourteen
example
    (t L : Nat) (d : Nat → Nat)
    (old : FifteenEightUpperSourceOrderedHistory t L d) :
    FifteenEightSourceFourteenHistory t L d := by
  exact @CapActualSeventeenNineThirteenSourceFourteenHistory.refine_fifteen_eight_source_fourteen t L d old

#print CapActualSeventeenNineThirteenSourceFourteenHistory.refine_fifteen_eight_source_fourteen
#print axioms CapActualSeventeenNineThirteenSourceFourteenHistory.refine_fifteen_eight_source_fourteen

#check @CapActualSeventeenNineThirteenSourceFourteenHistory.actual_six_fourteen_thirteen_source_fourteen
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
      FifteenEightSourceFourteenHistory (t-1) K e := by
  exact @CapActualSeventeenNineThirteenSourceFourteenHistory.actual_six_fourteen_thirteen_source_fourteen t L d hL hd hp

#print CapActualSeventeenNineThirteenSourceFourteenHistory.actual_six_fourteen_thirteen_source_fourteen
#print axioms CapActualSeventeenNineThirteenSourceFourteenHistory.actual_six_fourteen_thirteen_source_fourteen

#check @CapActualSeventeenNineThirteenSourceFourteenHistory.refine_eight_eight_source_fourteen
#check @CapActualSeventeenNineThirteenSourceFourteenHistory.refine_fifteen_eight_source_fourteen
#check @CapActualSeventeenNineThirteenSourceFourteenHistory.actual_six_fourteen_thirteen_source_fourteen
