import P196.Direct196Nongrowth.GrowingOddMiddleEightEighteen

open DecimalDigits FoldedDecimal DecimalZeroGap
open P196.Direct196Nongrowth.GrowingOddMiddleEightEighteen
set_option autoImplicit false
set_option Elab.async false

example
    (q : Nat→Nat) (N j : Nat)
    (hq : Admissible N q) (hN : N=2*j+1)
    (hj : 1≤j) (hGrow : carry q N=1)
    (hTarget : nextColumns q N j=8 ∨ nextColumns q N j=18) :
    carry q (j-1)≤1 ∧ q j%2=0 ∧ q (j+1)=q (j-1) ∧
    backCarry q N (j-1)=carry q (j+2) ∧
    backCarry q N j=carry q (j+1) ∧
    backCarry q N (j+1)=carry q j ∧
    backCarry q N (j+2)=carry q (j-1) ∧
    ((nextColumns q N j=8 ∧
       ((q j≤8 ∧ q (j-1)+q j=8 ∧
          carry q j=0 ∧ carry q (j+1)=0 ∧ carry q (j+2)=0) ∨
        (10≤q j ∧ q j≤16 ∧ q (j-1)+q j=17 ∧
          carry q j=0 ∧ carry q (j+1)=1 ∧ carry q (j+2)=0) ∨
        (q (j-1)=9 ∧ q j=18 ∧ carry q (j-1)=0 ∧
          carry q j=0 ∧ carry q (j+1)=1 ∧ carry q (j+2)=1) ∨
        (q j≤6 ∧ q (j-1)+q j=17 ∧
          carry q j=1 ∧ carry q (j+1)=0 ∧ carry q (j+2)=1) ∨
        (10≤q j ∧ q j≤16 ∧ q (j-1)+q j=26 ∧
          carry q j=1 ∧ carry q (j+1)=1 ∧ carry q (j+2)=1))) ∨
     (nextColumns q N j=18 ∧
       ((q (j-1)=9 ∧ q j=8 ∧ carry q (j-1)=1 ∧
          carry q j=1 ∧ carry q (j+1)=0 ∧ carry q (j+2)=0) ∨
        (q (j-1)=18 ∧ q j=18 ∧
          carry q j=1 ∧ carry q (j+1)=1 ∧ carry q (j+2)=1)))) :=
  growing_odd_middle_eight_eighteen q N j hq hN hj hGrow hTarget

#print axioms P196.Direct196Nongrowth.GrowingOddMiddleEightEighteen.growing_odd_middle_eight_eighteen
