# Complete incoming descriptions of the two [10,3] diagonal rows

Status: SOURCE_ONLY_UNCOMPILED. P196 remains UNDECIDED.

The four Lean endpoints preserve full actual predecessors 和 handle both growth cases. They continue the SAME b=0/c=e branch retained by OneFourSixThreeDiagonalSelection; neither target is asserted to occur.

## Target [10,3,3,0]

The nongrowing first two cells give [5,1], low carries[0,0,0] 和 reflected carries[0,0,1]. Third output3 forces predecessor11 with low/high next carries(1,1). Fourth output0 then forces predecessor9 和 outgoing carries(1,1). The complete incoming prefix is[5,1,11,9], low[0,0,0,1,1], high[0,0,1,1,1].

The growing case instead gives[9,13,9] with reflected third carry0. The fourth output includes residue9, contradicting output0. Therefore the actual predecessor is necessarily nongrowing, has the SAME widthW, 和 sits at the exact clock k-1. The full canonical record 和 column join are retained.

## Target [10,3,12,9]

Nongrowth gives predecessor[5,1,16,4+5*t], t<=1, low[0,0,0,1,t], high[0,0,1,0,0], SAME widthW. The bit t is the actual low carry4.

Growth gives predecessor[9,13,8+9*b,1+9*c], low[0,0,1,b,c], high[1,1,b,c,e], b,c,e<=1, widthL with L+1=W. All three bits are actual carries of the SAME predecessor. No independent choice or realizability is claimed. Both width alternatives retain canonical/admissible data, all columns of the join 和 strict clock decrease.

Five new bounded scalar checks support the proposed algebra. They are computational evidence only. Four complete imported Lean callers await actual compilation, official same-object replay 和 axiom audit. The module is outside the already fixed four-module native scope.
