import P196.Actual196TenTwoFourCommonSixteenNineCoupling

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196TenTwoFourCommonGrowingSourceFrame
open Actual196TenTwoFourCommonSixteenNineCoupling
open Actual196TenTwoFourCommonSixteenNineCoupling

example : ∀ (q j i : Nat → Nat) (K L M : Nat)
    (_hq : Admissible K q) (_hj : Admissible L j) (_hi : Admissible M i)
    (_hM : 8≤M) (_hKL : K+1=L) (_hLM : L+1=M)
    (_hqg : DecimalDigits.carry q K=1)
    (_hjg : DecimalDigits.carry j L=1)
    (_hqj : ∀ n, n<L → nextColumns q K n=j n)
    (_hji : ∀ n, n<M → nextColumns j L n=i n)
    (_hjp : wordPrefix j 6=[10,2,4,4,9,8])
    (_hip : wordPrefix i 8=[1,3,6,8,13,17,16,9]),
  16≤M ∧ j 6=8 ∧ j 7=10 ∧
    DecimalDigits.carry j 6=0 ∧ DecimalDigits.carry j 7=0 ∧
    DecimalDigits.carry j 8=1 ∧
    DecimalDigits.carry j (L-6)=0 ∧ DecimalDigits.carry j (L-7)=1 ∧
    ∃ a b c d e f g, CommonGrowingEightFrame K q a b c d e f g :=
  Actual196TenTwoFourCommonSixteenNineCoupling.common_growing_sixteen_nine_columns

#check Actual196TenTwoFourCommonSixteenNineCoupling.common_growing_sixteen_nine_columns
#print axioms Actual196TenTwoFourCommonSixteenNineCoupling.common_growing_sixteen_nine_columns
