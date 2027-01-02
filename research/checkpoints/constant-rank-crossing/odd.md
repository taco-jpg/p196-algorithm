# Constant-count odd-to-even rank crossing (finite safe edge)

Exact source: `lean/P196/Foundations/ConstantRankCrossingOdd.lean`. Uses the original decimal reversal and `Lychrel196.step`. The proof is all-parameter and **does not** establish an unbounded component or Lychrel seed.

For integers (t\ge1), (6\le h\le9), (h\le k\le9), put (r=2t+1), (R=10^r), (Z=100^t). Define the displayed MSD-first word
\[
 X=h((10-h)(h-1))^{t-1}(10-h)(h-2),\qquad c=20-2h,
\]
where juxtaposition here concatenates individual ordinary decimal digits. Let (p_i) be the MSD-first digits of (X), indexed from zero. Put (Q=X\,c\,X^R) (a true palindrome of length (2r+1)), and (B=\sum_{i=0}^{r-1} b_i10^i) with (b_0=k-h), (b_i=9-p_i) for (1\le i\le t), and (b_i=0) otherwise.

The literal integer (N=(R-1)(kR+B+1)) has true width (2r+1), and ordinary digit word (k\mid(B-k)_r\mid(R-1-B)_r). Here _r denotes zero-padding. The subtraction (B-k) borrows at the units place through the next digit, which is positive. The actual folded source is (q_i=p_i+9a_i) with (a_0=1), (a_i=0) for (1\le i\le t), (a_i=1) for (t<i<r); its true raw center is (c). Both reflected carry traces follow the categories (a_i). In particular this is a genuine growth step, not a projected sum.

The exact verified two-clock identity is
\[
 f^2(N)=11Q=f(10Q)=(10R-1)(11X+22-2h).
\]
The source, first iterate, second iterate and representative (10Q) are all nonpalindromic. Their respective widths are (2r+1,2r+2,2r+2+[h=9],2r+2). The new divisor has rank (r+1); old divisor retention/release is not asserted.

The coefficient identity follows from the mirrored half-sums (p_i+p_{r-1-i}=2h-2) on even (i), (20-2h) on odd (i). Hence (10(X+X^R)+c=18h\operatorname{geom}(100,t+1)), and (99\operatorname{geom}(100,t+1)=10R-1). In fact (X+1=h Z+(99-9h)\operatorname{geom}(100,t)), so (11X+22-2h=(10h+11)Z-h).

At (h=9) both clocks grow, and the second iterate is itself a literal overlapping even-rank product:
\[
 f^2(N)=(10R-1)(10R+(Z-10)+1).
\]
This is **not** the previous uniform even-rank source: its offset is (Z-10), not the sparse offset of that family. No connection between repeated growing ranks is proved. In particular no extrapolation from rank divisibility or the finite replay is allowed.

The checker `odd-check.js` independently replayed 80 cases, 320 safe rows with exact integer arithmetic (including physical center, true widths and all same-next equalities). The Lean theorem is not derived from those finite checks.
