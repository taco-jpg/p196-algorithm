# Rank-two Pal5 FG inverse of the odd-Pal4 Pal1 endpoint

The positive finite relay in odd-pal4-defect-relay.md reaches the same-next class of 
`10Q` where 
`Q=18 9^(s-2) 6248 9^(ell-5) 8426 9^(s-2) 81`, s odd >=3, ell>=5.

One possible unequal-age ancestor would be a true rank-two palindrome source
`100P` with one F and one G, rather than the actual Pal9 ancestor's two G's.
Here only the exact physical-column inverse grammar is excluded. No numerical
palindrome-to-lag adapter is formally proved in this packet; the numeric
interpretation is conditional on the elementary lag identities below.
There is no general inverse exclusion or Lychrel existence claim.

A rank-two palindrome digit tape p has ordinary raw labels q_i=p_i+p_(i-2),
with p_-2=p_-1=0; every p_i is a digit. For a source of even width 2m,
the palindrome P has length 2m-2, and its final ordinary lag column
uses p_(m-1)=p_(m-2) by true reflection. F has no center; both actual
carry traces meet; G's new true doubled center is twice its terminal delay.
For an odd source width 2m+1, P has odd length 2m-1 and true doubled
source center is 2*p_(m-2). Normalize it through the true F terminal,
then use the true G terminal-extra emission. These are exactly the
physical terminal conditions encoded in the Lean grammar.

Use cut (a,b,F,G) storing two previous digits and the original
Agent107.FoldedTransducer.State for each clock. Enumerate the current
digit z=0..9 and the two inward high carry bits; require the original
Transition predicates and emit values. This is an offline finite
relation, not adversarial approximation.

The initial target labels [1,9,17] leave exactly the two cuts (in the
equivalent reduced port notation a,b,lF,hF,lG,hG,pendingG):
`(4,4,0,0,1,0,8),(4,4,0,0,1,1,9)`.
Each two ordinary target 18 labels switches the lag pair 4,4 to 5,5 or
back, hence the entire arbitrary even stock length has period two.
The defect target [15,8,6,12] leaves two cuts for each outer phase:
lag pairs (3,1) or (4,2), F low/high 0/1, G low/high 1/0 or 1/1,
delay 7 or 8 respectively. The exact true-terminal checks fail at
ell=5,6,7, and for every longer center, consuming ordinary target 17
already leaves no cuts. This is an all-parameter physical grammar
exclusion, not a finite-horizon literal trace. In fact the F meeting
failure at ell=5 persists even if the final pal mirror constraint is
omitted; at ell=6 arbitrary even source center cannot produce G extra
17 either (delay7 would need a digit10, delay8 needs digit9 but then
G high carry is 0 rather than 1).

The independently checked Lean 4.19 module imports the actual original
local State/Transition/emit/Terminal operations. It proves stock_cycle,
phase_two, every_outer_stock_rejected, longer_central_stock_rejected.
Exact blob 303513521b13ada29e19c6f565770e7e68a79dd3 passed warnings-as-errors
and official lean4checker; stock_cycle has no axioms and the other
three have only propext. The separate JS checker agrees on exact
period and terminal gates. The numerical lag-adapter scope above is
intentional. No continuation of the finite relay has been proved.
