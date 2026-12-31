import P196.Actual196FirstGrowingZeroPortSixteenObstruction
set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196TenTwoFourCommonGrowingSourceFrame
open Actual196OneThreeSixEightThirteenSeventeenUniqueIncoming
open Actual196TenTwoFourCommonGrowingPredecessor
open Actual196C2BOneJZeroCaseOneGrowingHistory
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroFirstGrowingPositivePorts
open Actual196C2BOneJZeroPositiveEarlierActual
open Actual196FirstGrowingZeroPortSixteenObstruction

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
    (hi6 : i 6=16) : 8≤i 7 := by
  exact Actual196FirstGrowingZeroPortSixteenObstruction.common_growing_sixteen_seventh_lower_bound q j i K L M hq hj hi hM hKL hLM hqmode hjmode hQJ hJI hpJ hpI hi6

#check Actual196FirstGrowingZeroPortSixteenObstruction.common_growing_sixteen_seventh_lower_bound
#print axioms Actual196FirstGrowingZeroPortSixteenObstruction.common_growing_sixteen_seventh_lower_bound

example
    (t L : Nat) (i : Nat → Nat) (hL : 8≤L)
    (hi : Canonical (orbit 196 t) i L)
    (hp : wordPrefix (columnSum i L) 6=[1,3,6,8,13,17])
    (h6 : columnSum i L 6=16) : 8≤columnSum i L 7 := by
  exact Actual196FirstGrowingZeroPortSixteenObstruction.actual_sixteen_seventh_lower_bound t L i hL hi hp h6

#check Actual196FirstGrowingZeroPortSixteenObstruction.actual_sixteen_seventh_lower_bound
#print axioms Actual196FirstGrowingZeroPortSixteenObstruction.actual_sixteen_seventh_lower_bound

example
    (t L N M V K W v : Nat)
    (e a p c s f g h i : Nat → Nat)
    (actual : FirstGrowingActualFrame t L N M V v e a p c)
    (original : OriginalFifthActualSuccessorHistory t K W s)
    (hi : Canonical (orbit 196 ((t-3)-1)) i L)
    (hp : wordPrefix (columnSum i L) 6=[1,3,6,8,13,17])
    (eighth : FirstGrowingEighthRestriction L N M V v
      (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V))
    (hv : v=0) (hi6 : columnSum i L 6=16) : False := by
  exact Actual196FirstGrowingZeroPortSixteenObstruction.first_growing_zero_sixteen_actual_successor_impossible t L N M V K W v e a p c s f g h i actual original hi hp eighth hv hi6

#check Actual196FirstGrowingZeroPortSixteenObstruction.first_growing_zero_sixteen_actual_successor_impossible
#print axioms Actual196FirstGrowingZeroPortSixteenObstruction.first_growing_zero_sixteen_actual_successor_impossible

example
    (t L N M V K W v : Nat) (e a p c s : Nat → Nat)
    (old : FirstGrowingActualEighthHistory t L N M V v e a p c)
    (original : OriginalFifthActualSuccessorHistory t K W s)
    (hv : v=0) :
    FirstGrowingZeroPortFifteenHistory t L N M V K W v e a p c s := by
  exact Actual196FirstGrowingZeroPortSixteenObstruction.refine_first_growing_zero_port_fifteen t L N M V K W v e a p c s old original hv

#check Actual196FirstGrowingZeroPortSixteenObstruction.refine_first_growing_zero_port_fifteen
#print axioms Actual196FirstGrowingZeroPortSixteenObstruction.refine_first_growing_zero_port_fifteen

#check @Actual196FirstGrowingZeroPortSixteenObstruction.common_growing_sixteen_seventh_lower_bound
#check @Actual196FirstGrowingZeroPortSixteenObstruction.actual_sixteen_seventh_lower_bound
#check @Actual196FirstGrowingZeroPortSixteenObstruction.first_growing_zero_sixteen_actual_successor_impossible
#check @Actual196FirstGrowingZeroPortSixteenObstruction.refine_first_growing_zero_port_fifteen
