import P196.Actual196C2BOneGrowingHighReturnActualFrame
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroCaseOneGrowingHistory
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196NineThirteenNineGrowingHighReturnHistory
open Actual196NineThirteenNineGrowingHighReturnAttachment
open Actual196C2BOneGrowingHighReturnActualFrame

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196C2BOneGrowingHighReturnActualFrame.refine_first_p_high_return_actual_history
example
    (t L V v : Nat) (p c : Nat → Nat)
    (old : FirstPHighSixthGrowingHighReturnHistory t L v p)
    (hpActual : Canonical (orbit 196 t) p L)
    (hcActual : Canonical (orbit 196 (t+1)) c V)
    (hLV : L+1=V)
    (hpNext : nextWidth (columnSum p L) L=V)
    (hpMode : DecimalDigits.carry (columnSum p L) L=1)
    (hpCols : ∀ j, j<V → nextColumns (columnSum p L) L j=columnSum c V j)
    (hpPrefix : wordPrefix (columnSum p L) 6=[10,3,4,0,5,11+v])
    (hcPrefix : wordPrefix (columnSum c V) 6=[1,4,7,4,5,7+v])
    (hcBack : DecimalDigits.carry (columnSum c V) (V-6)=1) :
    FirstPHighReturnActualHistory t L V v p c :=
  Actual196C2BOneGrowingHighReturnActualFrame.refine_first_p_high_return_actual_history t L V v p c old hpActual hcActual hLV hpNext hpMode hpCols hpPrefix hcPrefix hcBack
#print axioms Actual196C2BOneGrowingHighReturnActualFrame.refine_first_p_high_return_actual_history

#check @Actual196C2BOneGrowingHighReturnActualFrame.first_p_high_return_actual_preserves
example
    (t L V v : Nat) (p c : Nat → Nat)
    (h : FirstPHighReturnActualHistory t L V v p c) :
    FirstPHighSixthGrowingHighReturnHistory t L v p :=
  Actual196C2BOneGrowingHighReturnActualFrame.first_p_high_return_actual_preserves t L V v p c h
#print axioms Actual196C2BOneGrowingHighReturnActualFrame.first_p_high_return_actual_preserves

#check @Actual196C2BOneGrowingHighReturnActualFrame.refine_first_p_high_return_actual_history
#check @Actual196C2BOneGrowingHighReturnActualFrame.first_p_high_return_actual_preserves
