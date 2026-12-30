import P196.Direct196Nongrowth.Earlier000AOneOneOneBoundaryCuts

namespace P196.Direct196Nongrowth.Earlier000AOneOneOneBoundaryCutsFullAudit
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn (NoOverflow OverflowTail lowDigit)
open P196.Direct196Nongrowth.Earlier000AOneOneOneBoundaryCuts
set_option autoImplicit false
set_option Elab.async false

example
    (c : Nat) (s : List Nat) (hc : c < 2)
    (h : NoOverflow [14,8,18,6+9*c] s 0 0) :
    s = [7,4,9,3+4*c] :=
  nongrowing_fourteen_eight_eighteen_sources c s hc h

example
    (c : Nat) (s : List Nat) (hc : c < 2)
    (h : NoOverflow [7,4,9,3+4*c] s 0 0) :
    s = [3,12,4,1+2*c] ∨ s = [3,12,9,1+2*c] :=
  nongrowing_seven_four_nine_sources c s hc h

example
    (c : Nat) (s : List Nat) (hc : c < 2)
    (h : NoOverflow [12,18,9,10+2*c] s 0 0) :
    s = [6,9,4,15+c] :=
  nongrowing_twelve_eighteen_nine_sources c s hc h

example
    (v : Nat) (s : List Nat) (hv : 12 ≤ v)
    (h : OverflowTail [9,4,v] s 15 1 1) : False :=
  growing_six_nine_four_high_impossible v s hv h

example
    (t L v : Nat) (d : Nat → Nat)
    (hL : 6 ≤ L) (hv : 12 ≤ v)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [6,9,4,v]) : False :=
  actual_six_nine_four_high_impossible t L v d hL hv hd hp

example
    (t L c : Nat) (d : Nat → Nat)
    (hL : 6 ≤ L) (hc : c < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [12,18,9,10+2*c]) : False :=
  actual_twelve_eighteen_nine_small_fourth_impossible t L c d hL hc hd hp

#print axioms P196.Direct196Nongrowth.Earlier000AOneOneOneBoundaryCuts.nongrowing_fourteen_eight_eighteen_sources
#print axioms P196.Direct196Nongrowth.Earlier000AOneOneOneBoundaryCuts.nongrowing_seven_four_nine_sources
#print axioms P196.Direct196Nongrowth.Earlier000AOneOneOneBoundaryCuts.nongrowing_twelve_eighteen_nine_sources
#print axioms P196.Direct196Nongrowth.Earlier000AOneOneOneBoundaryCuts.growing_six_nine_four_high_impossible
#print axioms P196.Direct196Nongrowth.Earlier000AOneOneOneBoundaryCuts.actual_six_nine_four_high_impossible
#print axioms P196.Direct196Nongrowth.Earlier000AOneOneOneBoundaryCuts.actual_twelve_eighteen_nine_small_fourth_impossible

end P196.Direct196Nongrowth.Earlier000AOneOneOneBoundaryCutsFullAudit
