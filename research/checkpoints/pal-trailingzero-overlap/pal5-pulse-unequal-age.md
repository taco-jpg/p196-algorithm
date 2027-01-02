# Pal5 pulse family reaches arbitrary-width general adjacent coalescence
Exact finite two-clock vs one-clock safe relation, not all-time recurrence.

Let C be a decimal palindrome beginning/ending9 over {4,9}, with every maximal4-run exactly44, separated by at least one9. C may consist solely of9's, including single9. Put A=54 C 45 (palindrome), N=10A. Actual width l=|C|+5. Define B from adjacent pairs of C in order: output18 for equal pair99 or44, output7 for unequal pair94 or49. B is a palindrome of length |C|−1. In particular if B has odd length its center is18 (middle C pair equal). Define full symmetric raw W=[11,9,7] B [7,9,11], length l.

The actual first clock of N is flat and has output fold W. Proof in original decimal column addition: source raw q is the adjacent sum of digits of A, with outside zeros, symmetric of length l. Starting outside q0=5,q1=9,q2=13. Both ends q0=5 low. The q1=9 has low incoming0, high incoming1 from adjacent13, so output pair sum9. At q0, low digit5, high digit6, output11. At q2=13 adjacent to boundary9, inward carry1 because next raw q≥13 (C begins9), low incoming0 through raw9, both outgoing/incoming strict high at q2, so output7. Interior q are:
* 99 -> q18, both neighbors high (13 or18), output18.
* 94/49 -> q13, one neighbor low8 (because4-runs exactly44) and one high13/18, output7.
* 44 -> q8, both neighbors high13, low and high incoming1, output18.
These carry values are precisely actual carries (strict raw q except boundary9, whose carry determined by neighboring strict q; no ambiguity). Reflected caps and true center follow automatically from actual pal A, including C even midpoint44 or99, giving folded center18. Thus first literal X=f(N) has actual width l and full raw W. X is nonpal since head sum11 odd, N nonpal endpoints5,0.

Apply general adjacent-width selector (d569f6f518a2c8a5224152cdc3bc86232d48c049; its construction extends unchanged to empty B). Let e_i=(W_i−7)/11 for 2≤i≤l−3, endpoints e2=e_(l−3)=0, and define V full length l+1 by
V=[1,0,18] , then V_i=16+e_(i−1)+e_i for 3≤i≤l−3, then [18,0,1].
For z=[0]2^(l−3)[0] length l−1 the exact identity (1+x)W−11V=(−101x+10+10x²)z holds coefficientwise, and evaluating at10 gives W(10)=V(10). V symmetric with physically legal midpoint (when l even centered V pair uses equal e's). Any actual representative M of V has true width l+1, leading1 units0 (only possible nonzero leading split), nonpal. Its actual flat next equals actual growing second clock of N, Y=f(X)=f(M). Y has leading and units1, second high digit1 vs low digit0 because V first three raw 1,0,18, so Y nonpal. Thus safe coalescence f²(N)=f(M), one actual growth, sources widths differ1. B arbitrary pulses7,18,7 separated by any number of18's (the image of 44 pulse C), not bounded-active stock.

Dependency-free JS checker verifies 343 literal bridges through |C|24, 319 containing a44 pulse: exact actual F,G clocks for N, common flat for M, full folds, all columns of the polynomial identity, actual width and nonpal. No recursive connection across parameter widths is established; this alone does not supply an unbounded safe component.
