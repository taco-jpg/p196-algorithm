# Decimal binary-run threshold at multiplier 66

Finite exact birth/contact, not an inductive language.

Let \(B\) be a decimal binary palindrome beginning and ending in 1, with a palindromic list of one-run lengths \(\ell_i\) and intervening zero-gaps \(g_i\ge1\). Multiplying a run by 55 or 66 gives a block of width \(\ell_i+1\), disjoint from its neighbors. Actual reversal reflects these blocks at that true total width.

For 55, the first clock equals \(11C\), where each run is replaced by the binary block \(\mathtt{10\,1^{\ell-1}}\) (read most-significant first) and the gaps are \(g_i-1\). For 66, the corresponding block of \(C\) is \(\mathtt{12\,3^{\ell-1}}\). These follow by the literal decimal reversal of \(55R_\ell\), respectively \(66R_\ell\), \(R_\ell=(10^\ell-1)/9\); they include \(\ell=1\). Products \(11C\) are carry-free, so the next quotient is \(S=C+R(C)\), with no addition carries. The literal \(S\) is palindromic. In the 55 case its digits are at most 2, so \(11S\) is a literal palindrome: this family terminates no later than two clocks.

In the 66 case its per-run blocks are \(\mathtt{33}\) for \(\ell=1\), \(\mathtt{444}\) for \(\ell=2\), and \(\mathtt{45\,6^{\ell-3}\,54}\) for \(\ell\ge3\), with gaps \(g_i-1\).
Restrict henceforth to all \(\ell_i\ge3\). The actual first three clocks are
\[
66B\to11C\to11S\to11P,\qquad P_i=\mathtt{90\,3^{\ell_i-3}\,09}.
\]

To prove the third clock, use the exact quotient identity: when \(11S\) has ordinary width \(d+1\) for \(S\) of width \(d\), its product normalization carry word \(J\) (padded to \(d\) digits) gives \(\operatorname{rev}(11S)/11=R_d(S)-9R_d(J)\), by reversing the polynomial \((1+z)S+(z-10)J\). For each block of \(S\), the multiplication carries in low-to-high order are zero in its first two positions and one in its remaining positions (the final 9-sum propagates the carry). Across block boundaries the sum at most 8 resets the incoming carry even if the gap is zero. Thus \(2S-9R_d(J)\) normalizes blockwise to the claimed \(P\): units 4 give raw -1 and borrow, next 5 gives 1 and clears it, inner 6 digits give 3; high 5 produces a carry into high 4, giving the displayed 90/09 ends.

All three source rows in this restricted family are safe by leading/units digits: 66B begins 7 and ends 6, 11C begins 1 and ends 3, and 11S begins 5 and ends 4. Also multiplication11 of S has nonzero carry, so cannot be palindromic. The latter claim follows from uniqueness of pal signed polynomials with coefficient bound <90 at base10: a nonzero reciprocal difference vanishing at10 also vanishes at1/10, so its leading coefficient is divisible by10, too large to cancel lower coefficients bounded by 18. Thus if both raw symmetric polynomial and normalized digits were pal, the carry correction would vanish. If every \(g_i\ge2\) (or there is a single run), \(11P\) is carry-free and palindromic, so that branch terminates.

## Natural gap-one contact

Assume at least two runs, all \(g_i=1\), and all \(\ell_i\ge3\). Then the blocks of \(P\) are adjacent, with literal boundaries 99. Multiplication11 has carries exactly at the second 9 of each boundary and the following 0. They reflect onto the preceding two high-end digits (0 and 9) of each block except the highest. Normalizing \(2P-9R(J)\) gives
\[
f(11P)=11A,\quad A=\mathtt{180\,6^{r_0}\,18}\ \prod_{i>0}\mathtt{81\,6^{r_i}\,18},
\quad r_i=\ell_i-3.
\]
The highest block adds one true leading digit; all other blocks keep width. The low-end 9 doubles to 18, giving low digits 18 in high-to-low order, and the high-end 09 correction in the nonhighest blocks gives high digits 81. Actual \(11P\) is nonpalindromic because of overlapping product carries (same pal polynomial uniqueness). Actual \(11A\) is nonpalindromic (leading 1, units 8).

For all \(r_i\ge1\), put \(V=\prod_i\mathtt{81\,6^{r_i}\,18}\) (a literal palindrome), \(d=|V|\); then \(A=10^d+V-10^{d-2}\). Its multiplication11 fits width \(d+2\). The carry word consists of first two digits of each nonlowest block, and the adjacent internal 66 sums of every block. The raw quotient next \(A+R_{d+1}(A)-9R_{d+1}(J)\) has symmetric part \((1+z)V+z^d+1-z^{d-2}-z^2\), followed by the indicated reflected carry subtraction. Every coefficient is a valid decimal digit. In high-to-low order the next quotient \(A_3\) is highest block \(\mathtt{996\,3^{r-1}\,797}\), middle blocks \(\mathtt{07\,3^{r-1}\,797}\), lowest block \(\mathtt{07\,3^{r-1}\,699}\). The actual row \(11A_3\) has leading 1 and units 9 (overflow in multiplication by11) and is safe. This is a near-palindromic role, not a recovered palindrome or a repeatable rank increase.

No future avoidance is asserted. The gap-one formula is a finite physical continuation of the specified masks, not a general contact law.
