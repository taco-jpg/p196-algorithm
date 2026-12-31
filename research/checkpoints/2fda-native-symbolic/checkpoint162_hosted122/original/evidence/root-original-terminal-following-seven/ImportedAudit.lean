import P196.Actual196C2BOneOriginalTerminalFollowingSeven

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroPositiveEarlierActual

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (K : Nat) (z : Nat → Nat) (a b : Nat)
    (hK : 7≤K) (hz : Admissible K z)
    (ha : a≤1) (hb : b≤a)
    (hp : wordPrefix z 7=[1,5,9,12,9,9+a,10+3*a+b]) :
    DecimalDigits.carry z K=0 ∧
    DecimalDigits.carry z (K-7)≤1 ∧
    wordPrefix (nextColumns z K) 7=
      [2,11,9,5,0,2*a,1+6*a+2*b+DecimalDigits.carry z (K-7)] :=
  @Actual196C2BOneOriginalTerminalFollowingSeven.terminal_seven_nongrowing_columns K z a b hK hz ha hb hp

#check @Actual196C2BOneOriginalTerminalFollowingSeven.terminal_seven_nongrowing_columns
#print axioms Actual196C2BOneOriginalTerminalFollowingSeven.terminal_seven_nongrowing_columns

example
    (t K : Nat) (z : Nat → Nat)
    (hK : 7≤K) (hz : Canonical (orbit 196 t) z K)
    (hp : wordPrefix (columnSum z K) 7=[1,5,9,12,9,9,10] ∨
      wordPrefix (columnSum z K) 7=[1,5,9,12,9,10,13] ∨
      wordPrefix (columnSum z K) 7=[1,5,9,12,9,10,14]) :
    ∃ (y : Nat → Nat) (r : Nat),
      Canonical (orbit 196 (t+1)) y K ∧
      (∀ i, i<K → nextColumns (columnSum z K) K i=columnSum y K i) ∧
      r≤1 ∧ r=DecimalDigits.carry (columnSum z K) (K-7) ∧
      ((wordPrefix (columnSum z K) 7=[1,5,9,12,9,9,10] ∧
        wordPrefix (columnSum y K) 7=[2,11,9,5,0,0,1+r]) ∨
       (wordPrefix (columnSum z K) 7=[1,5,9,12,9,10,13] ∧
        wordPrefix (columnSum y K) 7=[2,11,9,5,0,2,7+r]) ∨
       (wordPrefix (columnSum z K) 7=[1,5,9,12,9,10,14] ∧
        wordPrefix (columnSum y K) 7=[2,11,9,5,0,2,9+r])) :=
  @Actual196C2BOneOriginalTerminalFollowingSeven.actual_terminal_seven_nongrowing_columns t K z hK hz hp

#check @Actual196C2BOneOriginalTerminalFollowingSeven.actual_terminal_seven_nongrowing_columns
#print axioms Actual196C2BOneOriginalTerminalFollowingSeven.actual_terminal_seven_nongrowing_columns

example
    (t L N M V K W v : Nat) (e a p c s : Nat → Nat)
    (actual : FirstGrowingActualFrame t L N M V v e a p c)
    (original : OriginalFifthActualSuccessorHistory t K W s)
    (hv : v=0) (hc6 : columnSum c V 6=9) :
    ∃ (z y : Nat → Nat) (r : Nat),
      Canonical (orbit 196 (t+8)) z (W+1) ∧
      Canonical (orbit 196 (t+9)) y (W+1) ∧
      (∀ i, i<W+1 → nextColumns (columnSum s W) W i=columnSum z (W+1) i) ∧
      (∀ i, i<W+1 → nextColumns (columnSum z (W+1)) (W+1) i=columnSum y (W+1) i) ∧
      r≤1 ∧ r=DecimalDigits.carry (columnSum z (W+1)) ((W+1)-7) ∧
      ((wordPrefix (columnSum z (W+1)) 7=[1,5,9,12,9,9,10] ∧
        wordPrefix (columnSum y (W+1)) 7=[2,11,9,5,0,0,1+r]) ∨
       (wordPrefix (columnSum z (W+1)) 7=[1,5,9,12,9,10,13] ∧
        wordPrefix (columnSum y (W+1)) 7=[2,11,9,5,0,2,7+r]) ∨
       (wordPrefix (columnSum z (W+1)) 7=[1,5,9,12,9,10,14] ∧
        wordPrefix (columnSum y (W+1)) 7=[2,11,9,5,0,2,9+r])) :=
  @Actual196C2BOneOriginalTerminalFollowingSeven.actual_original_nine_terminal_following_seven t L N M V K W v e a p c s actual original hv hc6

#check @Actual196C2BOneOriginalTerminalFollowingSeven.actual_original_nine_terminal_following_seven
#print axioms Actual196C2BOneOriginalTerminalFollowingSeven.actual_original_nine_terminal_following_seven


#check @Actual196C2BOneOriginalTerminalFollowingSeven.terminal_seven_nongrowing_columns
#check @Actual196C2BOneOriginalTerminalFollowingSeven.actual_terminal_seven_nongrowing_columns
#check @Actual196C2BOneOriginalTerminalFollowingSeven.actual_original_nine_terminal_following_seven
