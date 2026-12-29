import P196.Direct196Nongrowth.Earlier000OlderSixNineRaw
open Agent124.FastPred
open SevenColumn
open P196.Direct196Nongrowth.Earlier000OlderSixNineRaw
set_option autoImplicit false

example (epsilon : Nat) (he : epsilon ≤ 1) (s : List Nat)
    (h : NoOverflow [6,9,3+4*epsilon] s 0 0) :
    s = [3,4,11+2*epsilon] :=
  six_nine_odd_third_nongrowing_source epsilon he s h

#print axioms P196.Direct196Nongrowth.Earlier000OlderSixNineRaw.six_nine_odd_third_nongrowing_source
