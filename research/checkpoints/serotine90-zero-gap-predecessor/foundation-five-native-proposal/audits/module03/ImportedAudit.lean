import P196.Direct196Nongrowth.GrowingOddMiddleSeventeen

open DecimalDigits FoldedDecimal DecimalZeroGap
open P196.Direct196Nongrowth.GrowingOddMiddleSeventeen
set_option autoImplicit false
set_option Elab.async false

example
    (q : Nat→Nat) (N j : Nat)
    (hq : Admissible N q) (hN : N=2*j+1)
    (hj : 1≤j) (hGrow : carry q N=1)
    (hTarget : nextColumns q N j=17) :
    carry q (j-1)≤1 ∧
      ((q (j-1)=9 ∧ q j=8 ∧ carry q (j-1)=0 ∧
        carry q j=0 ∧ carry q (j+1)=0 ∧ carry q (j+2)=0) ∨
       (q (j-1)=18 ∧ q j=8 ∧
        carry q j=1 ∧ carry q (j+1)=0 ∧ carry q (j+2)=1) ∨
       (q (j-1)=8 ∧ q j=18 ∧
        carry q j=0 ∧ carry q (j+1)=1 ∧ carry q (j+2)=0) ∨
       (q (j-1)=17 ∧ q j=18 ∧
        carry q j=1 ∧ carry q (j+1)=1 ∧ carry q (j+2)=1)) :=
  growing_odd_middle_seventeen q N j hq hN hj hGrow hTarget

#print axioms P196.Direct196Nongrowth.GrowingOddMiddleSeventeen.growing_odd_middle_seventeen
