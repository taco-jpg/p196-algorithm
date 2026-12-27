import P196.Direct196Overflow.BGrowingWMinimalGap

open Agent107.FoldedTransducer
open Direct196Overflow.AZeroMinimalPrefixCarryProduct
open Direct196Overflow.AZeroProductChoiceCompleteness
open Direct196Overflow.BFiveMinimalGapParity
open Direct196Overflow.BGrowingWMinimalGap

set_option autoImplicit false

#check (show centreImpCheck=true from @finite_centre_classification)
#print axioms finite_centre_classification

#check (show ∀ (l h d : Nat) (_hl : l≤1) (_hh : h≤1) (_hd : d≤9),
(⟨1,l,h,Int.ofNat d,true⟩ : State)∈growingStates from @growing_state_member)
#print axioms growing_state_member

#check (show ∀ (v w pv pw : State) (a b : Nat)
    (_hv : Transition pv b v) (_hw : Transition pw a w)
    (_he : emit pw a w.high=b)
    (_hvl : pv.low≤1) (_hwl : pw.low≤1)
    (_hwo : pw.overflow=1) (_hwd : pw.delay.toNat≤9),
¬ Dangerous v w from @adjacent_growth_avoids_dangerous)
#print axioms adjacent_growth_avoids_dangerous

#check (show ∀ (n : Nat) (s : List State) (w : State)
    (z : List Nat × List State)
    (_hr : ZeroReach n s) (_hw : w∈growingStates)
    (_hz : z∈productStep (s++[w]) 11)
    (_hc : growingOddCentreTest z.2=true)
    (_hprevious : ¬ Dangerous (s.getD 4 (initial 1)) w),
False from @smallest_odd_growing_impossible)
#print axioms smallest_odd_growing_impossible

