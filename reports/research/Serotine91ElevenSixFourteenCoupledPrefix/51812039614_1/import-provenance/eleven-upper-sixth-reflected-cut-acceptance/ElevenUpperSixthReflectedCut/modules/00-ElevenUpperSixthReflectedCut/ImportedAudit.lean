import P196.Direct196Nongrowth.ElevenUpperSixthReflectedCut

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
set_option autoImplicit false
set_option Elab.async false

example
    (q : Nat → Nat) (W : Nat)
    (ha : Admissible W q) (hg : carry q W = 1)
    (i : Nat) (hi1 : 1 ≤ i) (hiW : i ≤ W)
    (hprev : q (i-1) = 9) (hlow : carry q i = 0)
    (hhigh : carry q (W-i+1) = 1) :
    carry (nextColumns q W) (W-i+1) = 0 :=
  P196.Direct196Nongrowth.ElevenUpperSixthReflectedCut.opposed_nines_force_zero_next_carry q W ha hg i hi1 hiW hprev hlow hhigh

example
    (t : Nat) (d : Nat → Nat) (L r : Nat)
    (hd : Canonical (orbit 196 t) d L)
    (hL : 6 ≤ L) (hr0 : 5 ≤ r) (hr1 : r ≤ 8)
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4] = [1,7,15,11,r])
    (hmax : columnSum d L 5 = r+8) :
    carry (columnSum d L) (L-6) = 0 :=
  P196.Direct196Nongrowth.ElevenUpperSixthReflectedCut.actual196_upper_endpoint_reflected_zero t d L r hd hL hr0 hr1 hcurrent hmax

#print axioms P196.Direct196Nongrowth.ElevenUpperSixthReflectedCut.opposed_nines_force_zero_next_carry
#print axioms P196.Direct196Nongrowth.ElevenUpperSixthReflectedCut.actual196_upper_endpoint_reflected_zero
