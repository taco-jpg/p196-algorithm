# Two-clock restoration of an exterior trailing-zero rank

Let \(k\ge2,p\ge1,Q=10^k,B=10^p\). Let \(X\) be a genuine k-digit positive integer and \(0\le A<B\). Consider the literal source \(N=Q(XB+A)\), which is nonpalindromic because it ends in zero. Write \(R_j\) for reversal of exactly j padded digits, \(U=A+R_p(A)\), \(e=\lfloor U/B\rfloor\in\{0,1\}\), and \(E=U-eB\). Let f be ordinary decimal reverse-add.

**No leading overflow in the first step**, X+e<Q: the exact first and second integers are
\[
S=(X+e)BQ+EQ+R_k(X),\qquad
T=(2X+e)BQ+Q(E+R_p(E))+R_k(X)+R_k(X+e).
\]
The first width is exactly 2k+p, because X+e remains k-digit. The padded low block is permitted to start with zeros. Therefore Q divides T exactly when the sum of the two small reversed caps equals Q (both strictly between 0 and Q in this case since X and X+e have nonzero leading digit). If e=0, this would require R_k(X)=Q/2; impossible since its units digit is nonzero, whereas Q/2 has units zero. For e=1, adding one to X either retains its leading digit, or increases it by one. To make the reversed-cap sum have units zero, the latter case is impossible (odd sum), and the former requires leading digit5. The low incoming carry after that units column is1. At the next reversed column, equal digits cannot sum with 1 to 10; a difference of one by the ripple is required, or a changed 9 to 0. If this were a changed9 to0 at the second most significant digit in X, the leading digit would also have increased, already excluded. Thus second digit is4, increases to5, and every remaining digit must be9 for that ripple. Conversely this X satisfies R_k(X)+R_k(X+1)=Q. Thus there is precisely one non-overflow branch:
\[
e=1,\quad X=55\cdot10^{k-2}-1,\quad
T=Q\left[(11Q/10-1)B+E+R_p(E)+1\right].
\]
The first step is F, the second G (T's leading coefficient is between 1.01 Q and 1.12 Q, counting the central corrections; for k=2, direct bounds Q≥100 already suffice). Both S and T nonpal: S has units5 and leading5, but for k≥2, its second paired digits are 5 and4. T ends in zero.

**Leading overflow in the first step**, X+e=Q: necessarily e1 and X=Q−1. Then
\[
 S=Q^2 B+Q(E+1)-1=1\,0^k\,E_{(p)}\,9^k,
\qquad T=Q[11QB-10B+E+1+10R_p(E)].
\]
Both steps G by the literal leading widths. S's two ends 1 and9 differ. T ends in zero. This branch always restores Q, and the final extra trailing-zero rank equals the valuation of the central debt C=E+1+10R_p(E)−10B unless C=0. Indeed |C|<10B≪QB, hence the higher coefficient cannot cancel the first nonzero low decimal position. T is divisible by11 because either N or S has even width and any reverse-add from even width is divisible by11, a property preserved by reversal and addition afterward. Thus C divisible11. For negative C=−11·10^s M with M>0 and 10∤M, the result is exactly 11·10^(k+s)(10^(k+p−s)−M). If C=0, T=11Q²B and the next integer is the palindrome 11Q²B+11.

The statement classifies literal two-clock return of trailing-zero rank at least k in this architecture for all X,A,k,p. It is not an all-time obstruction or recurrence. The restored trailing-zero state T has actual leading1 and the next units digit1; the original two source heads are5 or9. A literal repeated application of the same two-clock rank rule therefore cannot start at T. A mature trailing-zero state always has leading1 because a source with a new zero units digit necessarily has exterior raw sum10, hence its next width grows. A samefolded continuation to different literal source caps remains a separate question.
