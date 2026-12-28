# [10,3,12,0] incoming obstruction

Status: SOURCE_ONLY_UNCOMPILED. P196 remains UNDECIDED.

## Exact scope

The first theorem excludes any admissible predecessor of width L>=4 whose next folded columns begin [10,3,12,0]. It splits carry p L into 0 和 1, so both width alternatives are covered. The actual196 corollary requires canonical width W>=5, obtains the actual positive-clock predecessor, 和 applies that obstruction.

In the nongrowing case the first two columns force low/high carry states (0,0) then (0,1). The third column12 then forces p(2)=16 with outgoing low carry1 和 reflected carry0. A fourth output0 contradicts the next NgCell identity.

In the growing case head10 forces p(0)=9, low carry1=0 和 reflected carry(L-1)=1. Output3 forces p(1)=13 和 low carry2=1. Output12 gives p(2)=8+9*b for b=carry(L-2)<=1. For c=carry(L-3)<=1, the residue (8+9*b+c)%10 is positive in all four bit cases. This residue is a nonnegative summand of output3, contradicting output3=0.

## Consequence for the same retained predecessor

For an actual canonical [10,3,3+9*c,9*e] row with c,e<=1 和 e<=c, the only off-diagonal possibility is c=1,e=0. The obstruction removes it, giving c=e.

The second module calls actual196_one_four_six_three_retained_incoming exactly once, keeps its SAME p,L,b,c,e,f, 和 adds exactly (b=0 -> c=e) inside that existing existential. Every parent clock inequality, W>=10, k>=13, L>=9, canonical witness, full column join, both five-entry carry vectors, e<=c, e<=f, 和 width-eight guard is retained. No local bit choice is asserted to occur on the orbit.

## Verification boundary

Both sources 和 four fully expanded imported callers are preserved here. Their Lean elaboration, all dependency compilation, official same-object replay, imported full-type checks 和 axiom audits remain pending. These source arguments are not accepted theorems. Neither an original196 entry witness, unrestricted First228 witness, nor global descent is supplied.
