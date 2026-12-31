import P196.Actual196C2BOneOriginalTerminalForwardSeven

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroPositiveEarlierActual

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (K : Nat) (w : Nat → Nat) (a b : Nat)
    (hK : 7≤K) (hw : Admissible K w)
    (ha : a=7 ∨ a=8) (hb : b≤6)
    (hp : wordPrefix w 7=[10,4,14,16,11,a,b]) :
    DecimalDigits.carry w K=1 ∧
    wordPrefix (nextColumns w K) 7=[1,5,9,12,9,a+2,a+b] :=
  @Actual196C2BOneOriginalTerminalForwardSeven.terminal_seven_forward_columns K w a b hK hw ha hb hp

#check @Actual196C2BOneOriginalTerminalForwardSeven.terminal_seven_forward_columns
#print axioms Actual196C2BOneOriginalTerminalForwardSeven.terminal_seven_forward_columns

example
    (t K : Nat) (d : Nat → Nat)
    (hK : 7≤K) (hd : Canonical (orbit 196 t) d K)
    (hp : wordPrefix (columnSum d K) 7=[10,4,14,16,11,7,3] ∨
      wordPrefix (columnSum d K) 7=[10,4,14,16,11,8,5] ∨
      wordPrefix (columnSum d K) 7=[10,4,14,16,11,8,6]) :
    ∃ z : Nat → Nat,
      Canonical (orbit 196 (t+1)) z (K+1) ∧
      (∀ i, i<K+1 → nextColumns (columnSum d K) K i=columnSum z (K+1) i) ∧
      (wordPrefix (columnSum z (K+1)) 7=[1,5,9,12,9,9,10] ∨
       wordPrefix (columnSum z (K+1)) 7=[1,5,9,12,9,10,13] ∨
       wordPrefix (columnSum z (K+1)) 7=[1,5,9,12,9,10,14]) :=
  @Actual196C2BOneOriginalTerminalForwardSeven.actual_terminal_seven_forward_columns t K d hK hd hp

#check @Actual196C2BOneOriginalTerminalForwardSeven.actual_terminal_seven_forward_columns
#print axioms Actual196C2BOneOriginalTerminalForwardSeven.actual_terminal_seven_forward_columns

example
    (t L N M V K W v : Nat) (e a p c s : Nat → Nat)
    (actual : FirstGrowingActualFrame t L N M V v e a p c)
    (original : OriginalFifthActualSuccessorHistory t K W s)
    (hv : v=0) (hc6 : columnSum c V 6=9) :
    ∃ z : Nat → Nat,
      Canonical (orbit 196 (t+8)) z (W+1) ∧
      (∀ i, i<W+1 → nextColumns (columnSum s W) W i=columnSum z (W+1) i) ∧
      (wordPrefix (columnSum z (W+1)) 7=[1,5,9,12,9,9,10] ∨
       wordPrefix (columnSum z (W+1)) 7=[1,5,9,12,9,10,13] ∨
       wordPrefix (columnSum z (W+1)) 7=[1,5,9,12,9,10,14]) :=
  @Actual196C2BOneOriginalTerminalForwardSeven.actual_original_nine_terminal_forward_seven t L N M V K W v e a p c s actual original hv hc6

#check @Actual196C2BOneOriginalTerminalForwardSeven.actual_original_nine_terminal_forward_seven
#print axioms Actual196C2BOneOriginalTerminalForwardSeven.actual_original_nine_terminal_forward_seven


#check @Actual196C2BOneOriginalTerminalForwardSeven.terminal_seven_forward_columns
#check @Actual196C2BOneOriginalTerminalForwardSeven.actual_terminal_seven_forward_columns
#check @Actual196C2BOneOriginalTerminalForwardSeven.actual_original_nine_terminal_forward_seven
