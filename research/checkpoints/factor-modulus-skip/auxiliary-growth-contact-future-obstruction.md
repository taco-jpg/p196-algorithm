# Immediate future obstructions after genuine G rank contact

Companion to `auxiliary-growth-rank-contact.md` (genuine finite original contact, rank117→118 width464→465). All claims below are restricted to the fixed P53 auxiliary phase and separated cap architecture.

## Immediate future literal rank obstruction (fixed p117)

For any such contact, the target cap sum \(T'\) has width229 and rank118. If \(W'\) is its reflected carry tape (228 binary bits), the next actual integer is divisible by \(10^{118}-1\) iff \(99W'\) is, by reflected carry normalization and the divisibility of \(R_{229}T'\). Modulo \(10^{118}-1\), the bits add without decimal carries across two blocks; exponents110 through117 are singly covered. Hence the cyclic residue consists of a two-digit multiplier \(b\in\{0,1,10,11\}\).

The local contact graph's actual center carries at cuts114,115 are equal (both 0 or both1), excluding b=1,10. For b=0, every carry must vanish. The same contact selector with zero target carries dies at source pair62, max172 states. For b=11, require both target carries at depths111,\ldots,114 equal1 (the 8 singleton-covered positions) and binary cut-pair sums \(c_j+c_{j+118}=1\) for \(1\le j\le110\). Pair this with the target complementary digit links. The two depth indices sum111, so at each matched pair of payload edges the entering carry of one side and exiting carry of the other sum1, and vice versa, in both orientations. The singleton filter leaves one local terminal, then paired counts [1,0]. This rules out the remaining compensated literal rank. Exact checker d5016ff6ca84b4d4253f05020cf2f243f33a0a96.

The displayed witness is therefore finite, not a literal rank-preserving auxiliary cycle.

## Next equal-folded auxiliary phase also obstructed (p>=113)

Allow a different digit split with the same genuine folded row after the next actual clock, but require a separated rank \(p+1\) representation with auxiliary word of length111 and the skew of \(\Phi(D')\). This desired skew is fixed by the preceding skew (independent of the chosen D' split); \(\Phi(D')\) has length111 and negative first skew. The candidate cap sum length remains \(p+112\). Thus the next actual clock must F: a G would require one extra digit in the full high cap, exceeding the cap-sum width. A lower cap overflow during F also protrudes one ordinary raw cell beyond the desired separated cap.

For the remaining F case, extend the contact carry graph by the exact four actual next carry bits for \(U=A'+R L'\), \(V=L'+R A'\), initial outer carries zero. At each paired target cap, the two next raw sums are \(U_r+V_s,U_s+V_r\). For proposed alias cap digits with these raw sums, choose the two cap-sum normalization carries and digits. Local feasibility is exactly the interval test in the earlier next-skew obstruction. Permit every normalized digit pair consistent with the desired next auxiliary skew (complementary cross-index links need not be checked, giving a necessary overapproximation). The resulting graph has maximum2496 states and dies at source pair75. Actual center and suffix restrictions are not needed for this negative. The same initial 113 digits at both ends of \(T=(D+1)(10^p-1)\) occur for every \(p\ge113\); all comparisons through pair75 are identical regardless of cap parity. Hence this immediate phase2 same-folded reentry is impossible at any such separated rank. Exact checker 0d1c7b70c20518f555cdc40513d3299a8bec3ac7.

This result does not exclude unequal-width same-next aliases, new auxiliary skew roles, a delayed return, overlapping caps, or non-auxiliary continuation. 
Root independently replayed both exact future checkers. No delayed reset is excluded.
