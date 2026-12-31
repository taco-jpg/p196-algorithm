import P196.Actual196C2BOneJZeroPositiveOriginalCompatibility

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FourteenSourceEighteenZeroReturn
open Actual196C2BOneFifthCoupling Actual196C2BOneSixthCoupling
open Actual196C2BOneGrowingTerminalIncoming
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroFirstGrowingPositivePorts
open Actual196C2BOneJZeroPositiveActualBoundary
open Actual196C2BOneJZeroPositiveOriginalCompatibility

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (t L N M V W v cbit n : Nat)
    (e a p c s I H G F : Nat → Nat)
    (_actual : FirstGrowingActualFrame t L N M V v e a p c)
    (_positive : FirstGrowingPositivePortFrame L N M V v I H G F
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V))
    (_hs : Canonical (orbit 196 (t+7)) s W)
    (_sixths : BOneSixthCases 0 cbit n (columnSum s W 5))
    (_old : BOneFifthGrowingTerminalHistory (t+7) W 0 cbit n s),
  BOneFifthGrowingTerminalHistory (t+7) W 0 cbit n s ∧
    ∃ r K, Canonical (orbit 196 (t+7-1)) r K ∧
      6≤K ∧ t+7-1<t+7 ∧ nextWidth (columnSum r K) K=W ∧
      (∀ i, i<W → nextColumns (columnSum r K) K i=columnSum s W i) ∧
      DecimalDigits.carry (columnSum r K) K=0 ∧ K=W ∧
      wordPrefix (columnSum r K) 4=[5,2,7,3+5*cbit] ∧
      BOneNongrowingFifthFrame 0 cbit n K (columnSum r K) :=
  Actual196C2BOneJZeroPositiveOriginalCompatibility.positive_original_terminal_nongrowing

#check Actual196C2BOneJZeroPositiveOriginalCompatibility.positive_original_terminal_nongrowing
#print axioms Actual196C2BOneJZeroPositiveOriginalCompatibility.positive_original_terminal_nongrowing
