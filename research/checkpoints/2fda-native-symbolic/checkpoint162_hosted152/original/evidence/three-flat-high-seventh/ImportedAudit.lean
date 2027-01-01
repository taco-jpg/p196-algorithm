import P196.Actual196ThreeFlatHighSeventhObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196FifteenNineTwelveCZeroSixthHistory
open Actual196ThreeFlatHighSeventhObstruction

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (t L F : Nat) (d : Nat → Nat)
    (old : ThreeFlatSixthHistory t L 1 d)
    (hF : (2≤F ∧ F≤4) ∨ (11≤F ∧ F≤13))
    (hp : wordPrefix (columnSum d L) 7=[16,16,8,4,0,18,F]) : False := by
  exact @Actual196ThreeFlatHighSeventhObstruction.three_flat_high_seventh_impossible t L F d old hF hp

#check @Actual196ThreeFlatHighSeventhObstruction.three_flat_high_seventh_impossible
#print axioms Actual196ThreeFlatHighSeventhObstruction.three_flat_high_seventh_impossible

#check @Actual196ThreeFlatHighSeventhObstruction.three_flat_high_seventh_impossible
