import P196.OriginalArithmeticGuard.GrowingCollarFamily

/-!
Bounded computational probe for the literal upper-cap family.
The original Ready, FiniteBad and stepWord are used directly.
This module supplies no theorem of unbounded safety or eventual termination.
-/
namespace P196.OriginalArithmeticGuard.UpperCollarRenewalProbe

open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalArithmeticGuard.GrowingCollarFamily

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Examine the current word and at most fuel further original transitions.
The Bool records every inspected Ready premise; Option Nat is the first bad index. -/
def scan (w : Word) : Nat → Bool × Option Nat
  | 0 => (decide (Ready w), if decide (FiniteBad w) then some 0 else none)
  | fuel + 1 =>
    if decide (FiniteBad w) then (decide (Ready w), some 0)
    else
      let tail := scan (stepWord w) fuel
      (decide (Ready w) && tail.1, tail.2.map (fun t => t + 1))

def caps : List (Nat × Nat) :=
  [(6,5),(7,5),(8,5),(9,5),(8,7),(9,7),(9,8)]

def stocks : List Nat := [0,1,2,3,4,5,8,16]

/-- Each row is (a,h,k,all_inspected_ready,first_bad_index).
None means only that no bad word was found through the stated finite bound. -/
def rows : List (Nat × Nat × Nat × Bool × Option Nat) :=
  caps.flatMap fun ah =>
    stocks.map fun k =>
      let result := scan (sourceWord ah.1 ah.2 k) 60
      (ah.1, ah.2, k, result.1, result.2)

#eval rows

end P196.OriginalArithmeticGuard.UpperCollarRenewalProbe
