# Trailing-zero rank release and an exact seven-clock head return

For any padded decimal palindrome \(P\) of length \(p\ge1\),
let \(m=p+7,\ X=10^m,\ Y=10X\),
\[
 b=X/10+71,\quad V=674X/10000+1000P+398,\quad B=b+V+1,\quad
 N=(X-1)(bX+B).
\]
Thus the cap words are \(\texttt{1}0^{m-3}\texttt{71}\) and
\(\texttt{0674}\,P\,\texttt{398}\). This is a genuinely different
factor-release source: the first step is flat (not growth),
with initial head pair sums \((1,3,5)\).

The addition \(b+V\) has one carry at the tens position,
so its reflected internal carry word is \(C=X/1000\).
With width-\(m\) padded reversal \(R_m\),
\[
 R_m(b)=17X/100+1,\qquad
 R_m(V)=893X/1000+10000P+4760.
\]
The exact reversal identity for three blocks of \(N\) gives the
new-factor congruence
\[
 -101+110(R_m(b)-b)-100V+10R_m(V)+110C=10X-1.
\]
Consequently \(N_1=N+\operatorname{rev}(N)\) is divisible by
\(Y-1\). Direct division gives
\[
 N\bmod(Y-1)=594034X/100000-430-900P>0,\qquad
 N_1\bmod(X-1)=99X/1000>0.
\]
Both remainders are below the respective modulus. Rank gain and
old-factor release are genuine. The source begins with 1 and
ends in 0; the first output's high block is
\(\texttt{135}\bar P\texttt{5309}\), while the padded reversal
of its low block is \(\texttt{135}\bar P\texttt{5200}\).
Thus both real rows are nonpalindromic.

## One cofinal payload lane, exact all-width edge projection

Restrict \(P\) to palindromes beginning and ending in five fours,
with arbitrary palindromic interior, \(p\ge10\). This family has
the exact real calendar F,F,F,F,G,G,G, all eight rows safe,
and the exact return head \((1,3,5)\) at the next-rank width.
But the next factor does not reenter. This statement does not
require a long numerical orbit or assume a selected interior.

For proof, split each actual numeral into the three \(X\)-blocks
\(a_0,a_1,a_2\) from low to high and a top cap \(a_3\) of current
true excess width \(g\) above \(3m\) (empty if \(g=0\)).
Then its exact reversed contribution is
\[
 10^g\sum_{j=0}^2 R_m(a_{2-j})X^j+\operatorname{rev}_g(a_3).
\]
Each block is added and normalized with the real carry from
the preceding lower block. Initially keep the top and bottom
\(k=7\) digits of each \(m\)-block. They are identical for every
allowed payload, as follows from the explicit source caps above;
there is no overlap since \(m\ge17\).

At a step with old excess \(g\), keep \(k'=k-g\) outer digits.
The high part of the shifted reflected block is exactly the
reversal of the old \(k\)-digit low part. Add it to the current
truncated high part, with a possible inward carry
\(\varepsilon\in\{0,1\}\) from omitted middle digits. This carry
is at most one: the shifted reflected term is divisible by
\(10^g\), the low block carry is at most \(10^g\), and the two
remaining lower parts cannot reach twice their place value.
Thus the true high block carry to the next block is obtained
by division by \(10^{k'}\). The low \(k'\) digits are the exact
modular sum of the current low part, the shifted reversal of
the required high part, and this true preceding carry.
The top cap is updated by the actual final high block carry.
Enumerate the at most eight choices of the three omitted
interior carry bits at each step, merging identical projected
states. This is an overapproximation of all interiors, not an
assumption that those bits are independent in a real word.

The included exact projection exhausts the seven steps with
state counts \(8,64,512,4096,32768,4050,48\).
There are zero wrong-width successors and zero possibly
palindromic edge projections: mirrored end digits of the
three blocks suffice at flat clocks, and the actual leading
and trailing digits at the growth clocks. All final states
have head sums \((1,3,5)\).

At the final width \(3m+3\), split the true numeral into three
\(Y=10X\)-blocks. The sum of these blocks modulo 100 is exactly
\[
 a_0\bmod100+\lfloor a_1/10\rfloor\bmod100
 +\lfloor a_2/100\rfloor\bmod100\equiv29\pmod{100}
\]
for all 48 projected states. Were the numeral divisible by
\(Y-1\), the sum of its three \(Y\)-blocks would be
\(j(Y-1)\) with \(j=1,2,3\), giving residues \(99,98,97\).
Hence literal reentry into the next-rank factor family is
impossible in this lane, despite its genuine head cycle.
No claim is made for other endpoint payloads or cross-width/
same-next aliases, or for all-time behavior.

Standalone replay: \`node bridge.js\`. Exact all-width edge
projection plus 11 independently replayed literal palindromic
payloads, 77 original clocks, 88 safe rows.
