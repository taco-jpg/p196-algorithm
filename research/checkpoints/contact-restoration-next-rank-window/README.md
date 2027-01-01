# Natural next-rank window after contact restoration

Continuation of the actual contact-restoration packet
238ebf2332f4543756084f2dd9476f387bac147b. For \(Q=10^k\)
its seventh row is exactly
\[
 N_7=7997Q^4-410989.7Q^3+40329.3Q^2+41098.97Q-4103.
\]
It has literal factor \(10Q-1\). We examine only the natural
next width window, not arbitrary later horizons or ranks.
All statements below take \(k\ge20\), ensuring every normalized
signed coefficient block in the window is separated.

## Exact symbolic reversal

Write \(N=\sum c_i Q^i/10^K\) with integer coefficients
and remove common powers of ten. Let \(b_{-1}=0\) and
\(b_i=[c_i-b_{i-1}<0]\); let \(d\) be the ordinary digit length
of the positive normalized top coefficient. For each coefficient,
put \(v=c_i-b_{i-1}\), \(z=|v|-b_i\), and
\(h=\mathrm{digits}(z)\) (zero reversal contributes zero).
Reversal of the original numeral equals reversal of
\(10^K N\), since added trailing zeros disappear on reversal.
The contribution to its reflected coefficient is
\[
 (b_i-b_{i-1})10^d+(1-2b_i)\operatorname{rev}(z)10^{d-h}.
\]
This follows by writing the normalized positive or complemented
block \(c_i-b_{i-1}+b_i Q\), reversing its ordinary \(k\)-digit
decimal block and collecting the adjacent borrow correction.
For the leading coefficient use its true width \(d\).
All powers of ten in denominators are exact; no floating
point is used. The true original width is \(4k+d-K\).

The successive excess widths at rows 7 through 16 are
\(4,5,5,6,6,6,6,7,7,8\); the checker verifies all coefficient
updates and symbolic queried digits. Each coefficient remains
shorter than 20 digits. A symbolic digit at position
\(\alpha k+\beta\) is obtained from the finite normalized
coefficient cap or its exact zero/nine padding, with the
\(K\)-digit shift from clearing denominators. Thus the
listed endpoint values hold for every \(k\ge20\), not
merely the replayed sample values.

## Larger adjacent rank \(2k+3\)

Let \(M=1000Q^2-1\). No row in this window is literally
divisible by \(M\): substituting \(Q^2=1/1000\) and clearing
the powers of ten gives the nonzero bounded linear
remainders recorded by the checker.

At the exact half-width \(4k+6\) (rows10–13), a disjoint
repunit factor of rank \(2k+3\) imposes the mirror-paired
folded-sum relation \(q_i+q_{r-1-i}=18\). Actual sums
\(q_0+q_{r-1}\) are \(5,10,21,24\) respectively.
The only longer multiplier exceptions at this width,
\(10^r\) or \(10^r+1\), give head sum nine or eighteen,
also absent here. Thus same-width samefold representatives
cannot realize the proposed half-rank factor.

The preceding row9 has width \(4k+5\), and genuine growth
to row10. A wider flat representative with that same
numeric output is impossible: the output begins 12 and
ends 01. Its wider flat raw outer sum would be one with
zero inward carry, but the next paired low digit zero
and high digit two cannot be emitted from a single raw
sum with those carries.

At rows14–15 the width is \(2r+1\), \(r=2k+3\).
A samefold alias divisible by \(10^r-1\) has cyclic
residue column sums \(S_j\), with
\(S_0=q_0+c_{\rm center}/2\) equal to 15 or 21 and
\(S_j\le18\) otherwise. Integer cyclic carries
\(S_j+c_j=10c_{j+1}\), \(c_r=c_0\), satisfy
\(0\le c_j\le2\). For nonzero residue pairs,
\(S_j+S_{r-j}=q_j+q_{r-j}\). At row14 the value for
\(j=3\) is 14; at row15 the value for \(j=1\) is 21.
Neither can be made a multiple of ten by adding two
carries of at most two. These odd-width aliases are
therefore excluded as well.

## Natural four-block rank \(k+2\) at row16

At width \(4(k+2)\), let \(r=k+2\). Each residue mod
\(10^r-1\) has four ordinary digits, \(S_j\le36\);
cyclic carries have \(0\le c_j\le4\).
Their paired sums are fixed by the raw folded word:
\[
 T_j=S_j+S_{r-1-j}=q_j+q_{j+r}+q_{r-1-j}+q_{2r-1-j}.
\]
Symbolic endpoint extraction gives \(T_0=42,T_1=43\).
The first pair equation
\(42+c_0+c_{r-1}=10(c_1+c_0)\) forces
\(c_0=c_{r-1}=4,c_1=1\).
The next requires \(43+c_1+c_{r-2}\) a multiple of
ten, impossible since it is between44 and48.
Thus no samefold alias realizes this natural smaller-rank
increment either.

These are scoped exclusions only, not a general rank
migration obstruction. Standalone checker: \`node window.js\`;
all exact coefficient identities, sampled literal original
iterations and symbolic endpoint formulas were independently
replayed. The underlying contact restoration remains a
genuine finite positive result, not an existence proof.
