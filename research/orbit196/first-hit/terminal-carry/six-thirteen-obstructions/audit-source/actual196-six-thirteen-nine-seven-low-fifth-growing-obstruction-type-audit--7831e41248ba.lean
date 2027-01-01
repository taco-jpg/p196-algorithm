import P196.Actual196SixThirteenNineSevenLowFifthGrowingObstruction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open SevenColumn (NoOverflow)
open Actual196SixThirteenNineSevenLowFifthGrowingObstruction

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196SixThirteenNineSevenLowFifthGrowingObstruction.actual_six_thirteen_nine_seven_low_fifth_nongrowing_predecessor
example
    (t L u : Nat) (d : Nat → Nat) (hL : 5≤L) (hu : u≤10)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[6,13,9,7,u]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K=L ∧
      DecimalDigits.carry (columnSum e K) K=0 ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      NoOverflow [6,13,9,7,u] (wordPrefix (columnSum e K) 5) 0 0 ∧
      t-1<t :=
  Actual196SixThirteenNineSevenLowFifthGrowingObstruction.actual_six_thirteen_nine_seven_low_fifth_nongrowing_predecessor t L u d hL hu hd hp
#print axioms Actual196SixThirteenNineSevenLowFifthGrowingObstruction.actual_six_thirteen_nine_seven_low_fifth_nongrowing_predecessor

#check @Actual196SixThirteenNineSevenLowFifthGrowingObstruction.actual_six_thirteen_nine_seven_low_fifth_nongrowing_predecessor
