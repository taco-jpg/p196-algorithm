import P196.Actual196C2BOneJZeroEarlierActualSixth

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FourteenSourceEighteenZeroReturn
open Actual196C2BOneGrowingEarlier
open Actual196C2BOneJZeroPositiveBoundaryCoupling
open Actual196C2BOneJZeroPositiveActualBoundary
open Actual196C2BOneEarlierFifthTerminalLift


example
    (t K W : Nat) (r s : Nat → Nat)
    (old : BOneGrowingEarlierHistory t K 0 0 r)
    (hKW : K+1=W)
    (hRS : ∀ i, i<W →
      nextColumns (columnSum r K) K i=columnSum s W i)
    (hRmode : DecimalDigits.carry (columnSum r K) K=1)
    (hterminal : columnSum s W 5=7 ∨ columnSum s W 5=8) :
    OriginalGrowingSixthHistory t K 0 0 r :=
  Actual196C2BOneJZeroEarlierActualSixth.jzero_uzero_earlier_fifth_to_sixth t K W r s old hKW hRS hRmode hterminal

#check @Actual196C2BOneJZeroEarlierActualSixth.jzero_uzero_earlier_fifth_to_sixth
#print axioms Actual196C2BOneJZeroEarlierActualSixth.jzero_uzero_earlier_fifth_to_sixth

#check @Actual196C2BOneJZeroEarlierActualSixth.jzero_uzero_earlier_fifth_to_sixth
