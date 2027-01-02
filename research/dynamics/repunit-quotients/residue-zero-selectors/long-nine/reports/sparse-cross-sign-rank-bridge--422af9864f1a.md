# Sparse trailing-zero factor bridge to an adjacent cross-sign rank, with exact safety

Finite arithmetic result; no regenerative closure or Lychrel claim. It extends the sparse aliases associated with the long-nine rank-release family, but does not assume an alias can be reached from any prior orbit.

Let R=10^h, Q=R/10, 2<=u<R, H=u-1 of true decimal width d<=h, P=10^d, rho=rev_d(H). The literal integer N=uQ(R-1) ends in zero. The factor u(R-1)=H R+(R-u) has high block H and h-digit complementary low block comp_h(H). Reversing this padded low block gives R-1-rho*R/P; appending rev_d(H) therefore yields
\[
\operatorname{rev}N=(P-\rho)(R-1),\qquad f(N)=(R-1)(uQ+b),\quad b=P-\rho>0.
\]
This holds even when the original numeral has additional zero suffix.

For fixed u,b and sufficiently large h (e.g. R>220(u+b)), the exact larger adjacent rank factor 10R+1 divides f(N) iff u=100b. Indeed g=gcd(R-1,10R+1) divides11. If divisibility holds, g(uR/10+b)=c(10R+1) for some positive integer c, so
\[
(gu-100c)R=10(c-gb).
\]
Here c<=11(u+b), gb<=11(u+b), and the assumed lower bound on R forces the integer coefficient of R to be zero. Then c=gb and u=100b. The converse is direct. The same-sign factor 10R-1 cannot divide this output for the same sufficiently large R: its gcd with R-1 is at most9 and the corresponding equation has right side -10(c+gb), which cannot vanish. These are immediate factor statements only.

Set u=100k. For k>1, write y=k-1 with true width m. Now H has digits y followed by99. Consequently b=10^m-rev_m(y). Thus u=100b precisely when y+rev_m(y)=10^m-1. This is equivalent to every reflected digit pair of y summing to9 (read the carry equations starting from the units digit; 19 is outside the raw range), and therefore m is even. The k=1 case also satisfies u=100b directly. Under this condition,
\[
V=f(N)=k(R-1)(10R+1).
\]
The old minus factor is retained and the adjacent plus factor is gained. Both are literal numeric divisibilities. For h>=m+2, k and 9k are strictly smaller than R and k has true width m: y is nonzero and anti-complementary, cannot be all nines, and its units digit is at most8, so k is nonzero mod10 and does not lengthen the prefix.

For k>1 the exact width of N and V is 2h+m+1, hence the bridge is genuine F. The explicit block expansion
\[
V=(10k-1)R^2+(R-9k-1)R+(R-k)
\]
has literal decimal form y | 9 | comp_h(9k) | 9^(h-m) | rev_m(y). In particular V is a palindrome iff the padded (m+1)-digit word of 9k is a palindrome: remove the matching outer y/rev_m(y) and complement the remaining digits. The remaining word becomes 0 | (9k padded h digits) | 0^(h-m), with true 9k having nonzero units. Matching the leading and trailing zero pads forces its width to be exactly m+1, and then its inner digits must be palindromic.

Moreover this happens precisely when y's digits are nondecreasing from high to low. To see this let y_i denote its low-first digits. The number 9k has symmetric signed coefficients a_0=a_m=y_(m-1)>0 and a_i=y_(i-1)-y_i for 1<=i<m, since 9-y_0=y_(m-1) and the anti-complement condition reflects adjacent differences. Each coefficient lies between -9 and9. If all are nonnegative they are already true palindrome digits. Conversely if the true (m+1)-digit output is palindrome, write its decimal normalization d_i=a_i+c_i-10c_(i+1), with borrow carries c_i in {0,-1}, c_0=c_(m+1)=0. Symmetry gives c_i-c_(m-i)=10(c_(i+1)-c_(m-i+1)); the left side is in [-1,1], forcing both differences zero. Combining the equalities makes the borrow sequence period2, and c_0=0, c_1=c_(m+1)=0 force every c_i=0. Thus all coefficients are nonnegative, i.e. y nondecreasing high-to-low. So any y with a digit descent yields actual nonpal N,V. There are such y of every positive even width, for example (54) repeated. In contrast k=1 gives V=9^h 0 9^h, a palindrome.

Finally let ell=rev_(m+1)(9k) (padded width). Reversal of the displayed V block expansion, using rev_m(y)=10^m-k, gives exactly
\[
\operatorname{rev}(V)=10kR^2-\ell R-k,
\qquad f(V)=2V+(9k-\ell)R.
\]
For a nonpal V, 0<|9k-ell|<10^(m+1)<R-1. Since R is invertible modulo both R-1 and10R+1, **neither old nor new factor literally survives this next clock**. This immediate loss does not preclude a later factor return or a same-folded alias at some rank. We do not assert next-row safety or an all-time recurrence.

The literal checker verifies fixed anti-complement blocks of increasing and decreasing types, both safety branches, exact widths, both arithmetic identities and immediate loss in the nonpal branch. The arbitrary-width proof is independent of the examples.
