# Variable shifted-overlap reverse-add recurrence

A conditional constructive architecture with exact original integer arithmetic. This checkpoint has a positive finite internal controller, not an actual infinite decimal seed. The two external stationary tape constructions and the minimal fully robust terminal-cell controller were completely exhausted unsuccessfully. The external nonstationary renewal problem remains open.

## Exact words and true carry

Choose positive external block width \(p\), overlap width \(k\ge0\), and true inner width \(m\ge0\). Put \(S=10^p,B=10^k,Q=10^m,P=SB\). Use the padded reversal \(R_j\). The actual digit word is

\[
J\;\big|\;U\;\big|\;W\;\big|\;\overline U\;\big|\;\overline r
\]

where \(J,r\) have width \(p\), \(J\ge S/10\), \(U,\overline U=B-1-U\) have width \(k\), \(W\) has width \(m\), and \(\overline r=S-1-r\). Equivalently put \(A=JB+U\), \(V=US+r\), \(Z=P-1-V\), so the literal positive integer is \(A P Q+WP+Z\). This is not a modified reverse-add definition.

Let \(T=U-R_k(U)\), \(D=R_{p+k}(V)-A\), \(E=V-R_{p+k}(A)\). Then exactly
\[
D=(R_p(r)-J)B-T,\qquad
E=TS+r-R_p(J).
\]
The low carry into \(W\) is \(l=[E<0]\); the true high carry out of \(W\) is \(h=\lfloor(W+R_m(W)+l)/Q\rfloor\). Even \(m=0,W=0\) is allowed in these arithmetic formulas, with \(h=l\).

The shift-overlap preservation gate is precisely \(h=[r\ge R_p(J)]\). If \(T=0\), this forces \(h=1-l\). If \(T\ne0\), \(l=[T<0]\) instead, and the actual \(h\) must agree with the specified exterior comparison, not an independently chosen bit.

Under this gate, define
\[
\begin{aligned}
J_*&=J+S-R_p(r)-l,\\
r_*&=r-R_p(J)+(1-h)S,\\
U_*&=T-1+h+lB,\\
W_*&=W+R_m(W)+l-hQ.
\end{aligned}
\]
Here \(0\le r_*<S,\ 0\le U_*<B,\ 0\le W_*<Q\). The actual growth bit is \(g=[J_*\ge S]\) because the true untruncated high exterior sum is \(J_*B+U_*\), and the new complemented low exterior is \(U_*S+r_*\). This proves the exact integer update at F by replacing all four blocks with the starred blocks.

At G with \(k\ge1\), let \(\kappa=U_*\bmod 10\). The true high-to-middle delay is \(\kappa\). New widths are \(p+1,k-1,m+1\), and new blocks are \(J_*,\ r_*+\kappa S,\ \lfloor U_*/10\rfloor,\ W_*+\kappa Q\). Thus G transfers one U digit into the head of W and increases the outer paired width by one, preserving literal total-width increase by one. The empty-overlap G case is not claimed (there \(J_*B\) need not be divisible by10).

## Exact nonneutral absorption from W

For post-step widths \(p\ge2,m\ge2\), put \(a=J\bmod10\), \(u=\lfloor r/10^{p-1}\rfloor\). If the actual padded W outer pair is \(u,9-a\), change representation as follows:
\[
\begin{aligned}
J'&=\lfloor J/10\rfloor,&r'&=r\bmod 10^{p-1},\\
U'&=a\cdot 10^{k+1}+10U+u,&
W'&=\lfloor(W\bmod 10^{m-1})/10\rfloor.
\end{aligned}
\]
New widths \(p-1,k+2,m-2\) represent exactly the same original integer (compare the literal concatenation). The absorbed actual pair need not sum9: it does so iff \(a=u\). The combined width \(k+m\) of U,W stays constant. Two growths and one such peel therefore increase external width by one, leave both internal widths unchanged, and increase actual full width by two.

## Actual safety certificate

All guarded steps with nonempty U are safe, independent of the exterior content, as follows from the original palindrome characterization. If U is nonpalindromic, the raw coefficients over U and its complemented U contain a reflected pair \(9+\Delta,9-\Delta\) with \(\Delta>0\). The first is strictly high and these two cannot both belong to \(\{0,11\}\). This excludes both original Bad branches. If U is palindromic, its adjacent raw coefficients are9, and the gate gives a true opposite carry cut at the W boundary. The carry excludes FullLow and q9 excludes the exceptional branch. This argument does not require W to be nonpalindromic. If U is empty, this safety assertion is not made.

## Positive conditional internal cycle (not an actual exterior)

For \(k,m=(2,1)\), use the phase with two G clocks and one immediate W peel at the second. The total U+W width is3. The following controller is exact:

|U,W| clock | l,h | G delay | next U,W |
|---|---|---|---|---|
|40,6|F|0,1|—|36,2|
|36,2|G|1,0|2|7,25|
|7,25|F|1,0|—|9,78|
|9,78|G + peel|0,1|0|40,6|

The last true W after G before peel is \(065\) padded to width3, so the actual peel endpoints are \(u=0,a=4\) (low digit5). The old exterior inner head must therefore emit digit4 before dropping the extra column. The true outermost pair sums \(8,11\) and \(17,3\) can alternate locally with this F,G,F,G chronology and appropriate inward carries; only the first two physical columns are asserted. There is no known authentic entire J/r realizing this controller indefinitely.

All 2,000 internal states (U2,W1 or U1,W2) have 3,800 locally valid branches, 1,900 in the greatest existential live set, recurrent SCCs of sizes 58,10,10. Only a recurrent core/head-pair candidate is positive here.

## Exact external stationarity and robust gates

Write the external low block as \(t=S-1-r\); its raw pair symbols are ordinary sums of the digits of J and reflected digits of t. During clock \(\mathrm F\) or \(\mathrm G\) before absorption, local external operations are standard original folded carry emission, with terminal low-out \(1-h\) and high-in \(1-l\). At the first G a new external last pair is the emitted high digit of the previous last pair plus \(9-\kappa\). At the second G with a peel, discard the extra pair and require the emitted high digit at the true last source pair to be \(a\). The low extra is exactly \(9-\kappa\), so the absorbed \(u=\kappa\) condition is automatic at this G.

For the displayed four-clock internal cycle, \(p\) increases by one. A recurrent macro requires initial and newly appended raw last pair6. In fact the final G high emission4 and terminal outgoing low0 force the preceding extra pair3; the intervening F forces first G extra11 and that pair's incoming low1; the first G then forces preceding terminal pair14 and initial F source last pair6.

The exact complete spatial-column graphs (no spatial-width cap) for this particular controller are:
- Stationary absolute tape append: require final output at every old spatial column to retain its source symbol, so only the newborn terminal symbol is appended; all true head candidates 17 states, 16 arcs, no true terminal (not just no cycle).
- Right-relative tape prepend: require final output at old column \(i>0\) to equal old source column \(i-1\), permit any positive new head and require the actual appended terminal symbol equal the old last symbol. This is necessary for a tape growing by prepending one new symbol in right-relative coordinates. Exact finite-delay relation 833 states, 931 arcs, no true terminal.
- Minimal robust controller: instead of fixed four-clock cycle, use all internal states of width3 and track one external last raw symbol under any allowed F or G with the prescribed two-growth/one-peel schedule. For every possible incoming low bit of that symbol, compute the true needed h; require the internal gate and, on the second G, the exact peel high digit. Pending high digits come from all preceding raw coefficients and incoming low bits compatible with the current cut carry. This conservatively includes every physically realizable input even though distant head constraints can restrict them. The game has 38,000 states, 73,100 locally valid arcs, 28,100 initially failing at least one alternative, and empty greatest all-alternatives closed set. This is not an exclusion of existential or correlated adaptive exterior continuation.

## Computational scope

`validate.js` independently reconstructed literal original integers and checked 96,060 candidate configurations, 40,643 guarded original steps (19,983 F, 20,660 G), and 2,866 exact representation changes, of which 2,589 were genuinely nonneutral. It checked 16,968 matched and 23,675 opposite cases, including 5,580 empty-W and 3,441 empty-U flat cases. There were 4,299 empty-overlap G candidates explicitly skipped. All nonempty-U guarded numeric successors were nonpalindromic. These finite consistency checks supplement the preceding all-width block algebra.

`controller.js` independently checks the complete exact finite graphs, the displayed internal and local head cycle, and the scoped no-terminal/empty robust results. Validator exact blob `871590b75c7eb65de277b2df95637b634172efc5`; controller exact blob `dd048b70fc31c08ceff7c3f9f212f51223aeac6d`. The root independently replayed both with Node and matching git hashes. No Lean theorem for this additional overlap adapter is claimed yet. No decimal Lychrel existence result follows until an actual nonstationary exterior/core self-renewal is supplied.
