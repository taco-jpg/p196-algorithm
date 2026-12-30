import P196.Actual196C2BOneJZeroCaseFourObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn Agent124.FastPred
open Actual196SourceNineE8HighFourthCertificate
open Actual196SourceNineE8HighFourthObstruction
open Actual196C2BOneJZeroCaseFourSixSupport
open Actual196C2BOneJZeroCaseFourObstruction

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (t K L : Nat) (p c : Nat → Nat) (_hK : 9 ≤ K)
    (_hp : Canonical (orbit 196 t) p K)
    (_hc : Canonical (orbit 196 (t+1)) c L)
    (_hwidth : K+1=L)
    (_hmap : ∀ i, i < L →
      nextColumns (columnSum p K) K i=columnSum c L i)
    (_hmode : DecimalDigits.carry (columnSum p K) K=1)
    (_hprefix : wordPrefix (columnSum p K) 6=[10,3,4,0,6,5])
    (_hreverse : DecimalDigits.carry (columnSum c L) (L-6)=0),
  False :=
  Actual196C2BOneJZeroCaseFourObstruction.actual_ten_three_four_zero_six_five_guarded_impossible

#check Actual196C2BOneJZeroCaseFourObstruction.actual_ten_three_four_zero_six_five_guarded_impossible
#print axioms Actual196C2BOneJZeroCaseFourObstruction.actual_ten_three_four_zero_six_five_guarded_impossible
