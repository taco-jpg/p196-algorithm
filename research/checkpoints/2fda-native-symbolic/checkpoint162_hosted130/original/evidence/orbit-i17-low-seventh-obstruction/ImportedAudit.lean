import P196.Actual196OneThreeSixEightThirteenSeventeenLowSeventhObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196OneThreeSixEightThirteenSeventeenLowSeventhObstruction

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (q j i : Nat → Nat) (K L M : Nat)
    (hq : Admissible K q) (hj : Admissible L j) (hi : Admissible M i)
    (hM : 8≤M) (hKL : K+1=L) (hLM : L+1=M)
    (hqmode : DecimalDigits.carry q K=1)
    (hjmode : DecimalDigits.carry j L=1)
    (hQJ : ∀ k, k<L → nextColumns q K k=j k)
    (hJI : ∀ k, k<M → nextColumns j L k=i k)
    (hpJ : wordPrefix j 6=[10,2,4,4,9,8])
    (hpI : wordPrefix i 6=[1,3,6,8,13,17])
    (hi6 : i 6=17) (hi7 : i 7≤9) : False := by
  exact Actual196OneThreeSixEightThirteenSeventeenLowSeventhObstruction.common_growing_seventeen_low_seventh_impossible q j i K L M hq hj hi hM hKL hLM hqmode hjmode hQJ hJI hpJ hpI hi6 hi7

#check @Actual196OneThreeSixEightThirteenSeventeenLowSeventhObstruction.common_growing_seventeen_low_seventh_impossible
#print axioms Actual196OneThreeSixEightThirteenSeventeenLowSeventhObstruction.common_growing_seventeen_low_seventh_impossible

example
    (t L : Nat) (i : Nat → Nat) (hL : 8≤L)
    (hi : Canonical (orbit 196 t) i L)
    (hp : wordPrefix (columnSum i L) 6=[1,3,6,8,13,17])
    (h6 : columnSum i L 6=17) :
    10≤columnSum i L 7 := by
  exact Actual196OneThreeSixEightThirteenSeventeenLowSeventhObstruction.actual_one_three_six_eight_thirteen_seventeen_seventh_large t L i hL hi hp h6

#check @Actual196OneThreeSixEightThirteenSeventeenLowSeventhObstruction.actual_one_three_six_eight_thirteen_seventeen_seventh_large
#print axioms Actual196OneThreeSixEightThirteenSeventeenLowSeventhObstruction.actual_one_three_six_eight_thirteen_seventeen_seventh_large

#check @Actual196OneThreeSixEightThirteenSeventeenLowSeventhObstruction.common_growing_seventeen_low_seventh_impossible
#check @Actual196OneThreeSixEightThirteenSeventeenLowSeventhObstruction.actual_one_three_six_eight_thirteen_seventeen_seventh_large
