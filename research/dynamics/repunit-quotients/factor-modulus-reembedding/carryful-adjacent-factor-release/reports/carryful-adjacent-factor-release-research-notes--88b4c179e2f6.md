# Carryful adjacent factor release with arbitrary palindromic payload

Actual positive decimal reverse-and-add. For every \(m\ge5\) and
every padded decimal palindrome \(P\) of length \(p=m-5\) (leading
zeros allowed), there is an exact one-growth bridge gaining factor
\(10^{m+1}-1\) while losing \(10^m-1\). This is a finite bridge,
not an all-time Lychrel construction.

Let \(X=10^m,Y=10X\) and use ordinary reversal \(\operatorname{rev}\)
and width-\(m\) padded reversal \(R_m\). Put
\[
 b=3X/10+23,\quad
 V=4X/1000+100P+17,\quad B=b+V+1,\quad
 N=(X-1)(bX+B).
\]
The decimal forms of \(b,V,B\) are \(3\,0^{m-3}\,23\),
\(004\,P\,17\), \(304\,P\,41\). Thus the addition \(b+V=U\)
has just one carry at the units. Its reflected internal carry word
is \(C=X/100\), excluding the final zero carry. In particular
\[
 R_m(b)+R_m(V)-R_m(U)=99C.
\]
The ordinary width of \(b\) is \(m\), and
\[
 R_m(b)=32X/100+3,\qquad R_m(V)=10V+67X/100+230.
\]
Hence \(R_m(U)=10V+233\).

The original numeral has three width-\(m\) blocks,
\[
 N=bX^2+VX+(X-B).
\]
Their padded reversal, using \(X-B=X-1-U\), yields the exact
one-step target
\[
 N+\operatorname{rev}(N)=(Y-1)Q,\qquad
 Q=13X^2/100-1051X/50+21-V(X-1).
\]
Writing \(\bar P=10^p-1-P\) as a padded \(p\)-digit word,
the two \(m\)-digit blocks of \(Q\) are
\[
 \texttt{125}\ \bar P\ \texttt{61}
 \quad\vert\quad
 \texttt{984}\ P\ \texttt{38}.
\]
All identities are integer equalities. The source has width
\(3m\), leading/units \(3,9\); the target has width \(3m+1\),
leading/units \(1,2\). Both are nonpalindromes.

For exact factor distinction, put \(\delta=P-4(10^p-1)/9\).
Direct polynomial division gives
\[
 N\bmod(Y-1)=Y-X/1000-90\delta,\qquad
 (N+\operatorname{rev}(N))\bmod(X-1)=99X/100.
\]
The first expression lies strictly between \(0,Y-1\)
because \(|\delta|<X/100000\); so the new factor is genuinely
absent initially. The old factor is genuinely lost. This is
not just a retained divisor or a change of representation.

The constant interior \(4\)-digit family also has the above
rank gain for \(m=4\) with \(V=17\); its quotient is
\(\texttt{12}5^{m-4}\texttt{6198}4^{m-4}\texttt{38}\).
The arbitrary payload proof uses \(m\ge5\), including empty \(P\).

## Recursive gap

The same source's first two raw folded sums are \(12,5\).
The first true growth gives head sums \(3,8\); the next two
flat clocks give heads \(6,13\), and the second growth gives \(4\).
The next possible heads are \(8,9\); after the third true growth
(the requisite width \(3m+3\) for the next rank) they are
\(7,8,9,10\). Subsequent flat steps at that width cannot reach
head \(12\): heads \(7,8,9\) jump to at least \(14\) or grow,
and \(10\) must grow. This excludes direct literal repetition
of this fixed-cap family at adjacent rank; a changed source
cap or rank/phase mechanism is required. Nor can a cross-width
flat representative have the same next numeral (leading
1 and units 2) as this growing source: a non-growing source
would have raw outer sum 2 and leading output at least 2.

Exact standalone checks: \`node constant.js\` (101 genuine
gains/releases, 202 safe rows, \(m\) through 1000, both parities);
\`node palindrome.js\` (420 genuine gains/releases, 840 safe
rows, varied padded palindrome words, both parities).
Both independently replayed. No all-time conclusion.
