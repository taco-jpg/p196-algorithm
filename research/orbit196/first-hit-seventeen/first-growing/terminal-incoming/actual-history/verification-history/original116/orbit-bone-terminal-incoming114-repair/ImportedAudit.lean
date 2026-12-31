import P196.Actual196C2BOneTerminalIncomingCore

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196TenThreeFourZeroFifthRestriction
open Actual196C2BOneTerminalIncomingCore

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (t L u V : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hu : u<2) (hV : 7≤V ∧ V≤13)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[1,4,7,4,5+u,V]) :
    OneFourSevenFourGrowingHistory t L u V d :=
  Actual196C2BOneTerminalIncomingCore.actual_one_four_seven_four_growing_history
    t L u V d hL hu hV hd hp

#check @Actual196C2BOneTerminalIncomingCore.actual_one_four_seven_four_growing_history
#print axioms Actual196C2BOneTerminalIncomingCore.actual_one_four_seven_four_growing_history

#check @Actual196C2BOneTerminalIncomingCore.actual_one_four_seven_four_growing_history
