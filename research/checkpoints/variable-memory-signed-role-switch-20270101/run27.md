# Run 27 — even complementary center, complete growing same-next ancestry, new three-traversal pump

2027-01-02. Read current main README/check.py and Run24–26. Issue506 owner evidence explicitly disclaims a solution of P196; MathWorld still open. No existence established. Serotine join AGENT_LIMIT; no Lean executable.

## A. Structural pivot

Keep lambda=5, s=2h+4, u=s+1, L=3s-2, but h even and a_h=b_h=7. The true half remains a|(4,14,4,b0)|(a_i+b_(i+1)) for i=0..h-1. At the center of the first traversal, a_hi and reflected-backward lo must satisfy lo in G(hi,7). The third traversal finishes G(o,a_(h-1)+7) with an even raw symbol and equal outgoing carries. At the folded center the forward and reverse normalization bits must identify the same actual coefficient 7.

Old U/W cannot simply be extended by one pair. With high port charge H=-1, an even terminal A and odd terminal D of paired total P in {4,13}, the middle word (A,D,7,P-D,14-A) has outgoing charge 21-P-H, i.e. 7 or 9 mod11. Exact domain of old W=(3,4,3,2) has charges only 0,1,2,10; hence both fail regardless of A,D. This motivates changing the actual product-state pump, not just the center.

## B. NEW constructive invariant of the three local traversals

Drop the fixed U/K/O boundary assumption altogether. Use Run26 simultaneous product graph with first e1 relaxed, no prescribed terminal pump and no length limit. At even h accept only the physical center, high/low junction, and true central parity/carry checks above. Executed full local graph closure (not a finite seed grid): 69,783 reachable states, 679,291 generated edges, 1,891 physically compatible even center candidates, 26 complementary center matches, 9 true-center matches. Reverse coaccessibility has 2,577 states in one cyclic SCC. A specific exact fixed-point word was extracted, then independently checked without the graph search.

Write each label (a,b,e). The prefix P, pump U, suffix V are:

P = [(10,4,0),(0,4,0),(4,10,0),(3,1,0),(3,11,0),(3,10,1),(4,10,0)]
U = [(4,9,1),(4,10,0),(4,0,0),(4,10,0)]
V = [(4,9,1),(4,10,0),(3,1,0),(10,4,0),(9,4,1),(11,3,0),(10,3,1),(10,4,0),(9,4,1),(10,4,0),(10,3,1),(10,4,0),(10,3,1)]

Product state (hi,lo,o,a,b,e,parity,carry-bits)
J=((4,0,0),(18,1,1),(4,0,0),4,10,0,0,(0,1,0,1)).
There is an exact initial-to-J path on P, J-to-J path on U, and J-to-accepted-terminal path on V. Thus by induction P U^k V has all three simultaneous traversals and terminal checks for every k>=0; h=20+4k, s=44+8k. This is an exact product-state loop across three distinct physical traversals, not modular charge alone. Local finite-support intervals on each bond and reflected mate follow by complementary capacities; t+t_ref equals the sum of the three raw lanes. The center (7,7,0) and endpoint closure are fixed. Carry bits on the repeated bond are identical, so retention is not based on an assumed carry-free 9-run.

## C. Actual original integer evidence

For k=0,1,2 (s=44,52,60), construct p=a|(4,14,4)|reverse(a), q=(1+x^u)p; physical signed interval split yields N=(10^s-1)H and Y=T(N)=(10^u+1)Pq, with actual T(Y)=(10^u+1)T(Pq), Pq>H and true width L+1. Exact signed normalization carries [-1]^s, then -e, then zeros, and recentered identity checked. Fixed residue4 four-digit alias move gives M with T(M)=Y, quotient difference 2 mod9 and Pq greater than both quotients. N,M leading 10000010,10001010; Y leading 10043334. All actual rows tested nonpalindromic.

NEW: extract full growing predecessor G path, not merely local or complementary center. Construct actual X of true width L-1, with N2=T(X) true width L and exactly the same raw q as N and M. Hence T(N2)=Y exactly. This is valid same-next reembedding of an actual growing ancestor into the signed source grammar. Importantly N2 is NOT divisible by 10^s-1 in these representatives; do not claim the signed source N itself has an ancestor. The original orbit X,N2,Y,T(Y),T^2(Y) is safe at these tested clocks. Analytic arbitrary pump repetition follows the product-state loop; actual integer and safety checks are only the three named representatives. Not a forward renewal. No claims of all-time nonpalindromicity or existence.

## D. Next task

The first actual growing same-next ancestry in this lane removes the Run19 type immediate barrier. Now take Z=T(Y) and Vnext=T(Z); derive their exact folded raw tapes for the fixed word P U^k V. Seek a forward macro that returns to a higher-rank accepted product-state word (or an alias with the same next); require real width gain of at least 24 per increment of k, changed payload, actual signed normalization and all intermediate safety. Alternatively compute inverse output digit residues at each G path to determine whether N2 itself can have the negative factor, but do not confuse arbitrarily repeatable inverse stock with a recurrent forward orbit. No all-time result.
