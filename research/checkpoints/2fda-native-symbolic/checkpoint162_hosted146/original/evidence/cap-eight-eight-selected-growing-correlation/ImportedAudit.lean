import P196.CapActualEightEightSelectedGrowingCorrelation

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open SevenColumn (OverflowTail NoOverflow)
open CapActualFifteenEightFourteenAncestorModes
open CapActualFourFourTwoFiveThirdEleven
open CapActualEightEightSelectedGrowingCorrelation

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @CapActualEightEightSelectedGrowingCorrelation.refine_eight_eight_selected_growing
example
    (t L U : Nat) (d : Nat → Nat)
    (hU : U=0 ∨ U=3 ∨ U=5 ∨ U=7)
    (old : EightEightThirdElevenHistory t L U d) :
    EightEightSelectedGrowingHistory t L U d := by
  exact @CapActualEightEightSelectedGrowingCorrelation.refine_eight_eight_selected_growing t L U d hU old
#print axioms CapActualEightEightSelectedGrowingCorrelation.refine_eight_eight_selected_growing

#check @CapActualEightEightSelectedGrowingCorrelation.refine_fifteen_eight_selected_growing
example
    (t L : Nat) (d : Nat → Nat)
    (old : FifteenEightThirdElevenHistory t L d) :
    FifteenEightSelectedGrowingHistory t L d := by
  exact @CapActualEightEightSelectedGrowingCorrelation.refine_fifteen_eight_selected_growing t L d old
#print axioms CapActualEightEightSelectedGrowingCorrelation.refine_fifteen_eight_selected_growing

#check @CapActualEightEightSelectedGrowingCorrelation.actual_six_fourteen_thirteen_selected_growing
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
      FifteenEightSelectedGrowingHistory (t-1) K e := by
  exact @CapActualEightEightSelectedGrowingCorrelation.actual_six_fourteen_thirteen_selected_growing t L d hL hd hp
#print axioms CapActualEightEightSelectedGrowingCorrelation.actual_six_fourteen_thirteen_selected_growing

#check @CapActualEightEightSelectedGrowingCorrelation.refine_eight_eight_selected_growing
#check @CapActualEightEightSelectedGrowingCorrelation.refine_fifteen_eight_selected_growing
#check @CapActualEightEightSelectedGrowingCorrelation.actual_six_fourteen_thirteen_selected_growing
