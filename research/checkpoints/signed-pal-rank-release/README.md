# Signed palindromic coefficient: large-overlap rank release

Let \(h,d,s\) be positive integers with \(d\le h\) and
\(s\ge h+d\). Write \(H=10^h,D=10^d,R=10^s,W=HD\), and let \(M_j=10^j-1\).
Choose an integer \(a\ge2\) with
\[
10^{d-1}\le a-1<D,\qquad 10\nmid a .
\]
Define \(r=\operatorname{rev}_d(a-1)\) by reflecting exactly d digits
and \(b=D-r\). Here d is the true width of \(a-1\).
Then \(2\le a,b<D\), \(10\nmid b\), \(b-1\) also has true width d, and
\[
\operatorname{rev}_d(b-1)=D-1-(a-1)=D-a .
\]
Indeed \(b-1=D-1-r\) is the digitwise complement of the reversed
\(a-1\). Its lead is nonzero since the units of \(a-1\) are at most 8;
its last digit is at most 8 because \(a-1\) has nonzero lead. This yields
both the width assertion and the involution
\(D-\operatorname{rev}_d(b-1)=a\).

Consider the actual positive integer
\[
N=(H-1)(aR-b).
\]
The inner coefficient is the literal palindrome
\[
aR-b=(a-1)R+(R-D)+r,
\]
with word `(a−1) | 9^(s−d) | rev_d(a−1)`.
The outer factor rank h is strictly smaller than this coefficient width.

## Exact actual reverse-add identity and true width

The products \(U=a(H-1)\), \(V=b(H-1)\) both have actual width h+d.
For example \(U=(a-1)H+(H-a)\) with \(H-a=(H-1)-(a-1)\).
Using padded h-digit reversal of the lower complement and d-digit reversal
of the upper part gives
\[
\operatorname{rev}(U)
=D[H-1-10^{h-d}r]+r=b(H-1)=V.
\]
The same involution gives \(\operatorname{rev}(V)=U\).
Their units digits are nonzero by the hypotheses on a and b; hence
subtracting 1 modifies only their units digit and retains their true width.
Thus
\[
\operatorname{rev}(U-1)=V-W/10,\qquad
\operatorname{rev}(V-1)=U-W/10.
\]

Now \(0<V<R\) since \(V<W\le R\), and the exact decimal block decomposition
is
\[
N=(U-1)R+(R-V).
\]
Its true width is s+h+d, because U−1 has width h+d and the low block is
strictly between 0 and R. The low block is the s-digit complement of V−1.
Writing \(\operatorname{rev}_s\) for padded reversal,
\[
\operatorname{rev}_s(R-V)
=R-1-(R/W)(U-W/10).
\]
Therefore the original canonical reversal gives
\[
\begin{aligned}
\operatorname{rev}(N)
 &= W\big[R-1-(R/W)(U-W/10)\big]+V-W/10\\
 &= (W+W/10)(R-1)-UR+V.
\end{aligned}
\]
Since \(N=UR-V\), this proves the actual identity
\[
\boxed{f(N)=11\,10^{h+d-1}(10^s-1).}
\]
No condition \(h\mid s\) is needed.

The same literal successor is \(f(K(s,h+d))\) where
\(K(x,y)=M_xM_y\) for \(x\ge y\): the usual separated repunit-factor
reversal gives \(f(K(x,y))=11\,10^{y-1}M_x\), including x=y.
Both sources have true width s+h+d and the shared target has width one
larger, so this is a genuine same-width source coalescence, not by itself
an unbounded component. Equivalently, its raw-folded class is the already
known S10 source with ordinary low-nine stem length h+d and centered high
stock of full-digit length s-h-d. The new representation is its free
precision signed palindromic coefficient and smaller factor rank.

## Nonpalindromicity and rank release

The target ends in at least one zero and is positive, hence is not a
palindrome. If h≥2 then \(N\equiv b\pmod H\). Since \(10\nmid b\), we have
\(H\nmid2b\) (already 100 cannot divide 2b). Thus \(2N\) is not divisible by
H, whereas the target is; N cannot be a palindrome. When h=1, necessarily
d=1 and b=11−a. The same units argument applies unless b=5. In that lone
case a=6 and
\[
N=54R-45,\qquad f(N)=110(R-1),\qquad f(N)-2N=2R-20>0
\]
because s≥2. Thus all stated parameters give both true nonpalindromic
rows. The comparison K source has leading9 and units1, so is safe as well.

For h≥3 with h not dividing s, the old minus-factor \(M_h\) does not divide
the shared target. Indeed \(\gcd(M_h,M_s)=M_{\gcd(h,s)}\), coprime to 10.
For g=\(\gcd(h,s)<h\), the ratio \(M_h/M_g\) exceeds 11 when h≥3
(as h/g≥2, and the exceptional binary ratio 11 occurs only h=2,g=1).
Hence \(M_h\nmid11M_s\). The true new factor \(M_s\) is acquired, with
old-factor release when stated. Exception h=2 can retain M_2 by the
extra factor 11; h=1 always divides s.

The high-cap degeneracy a=D is **excluded** by 10∣a; its reversal
borrow changes the formula. It yields the separate pure K source
\(M_hM_{s+d}\), whose literal successor differs by
\(11\,10^{h-1}(10^d-1)\); no coalescence claim is made between them.
The self-complement a=b=55, d=2 recovers the previously studied 55K
rank relay. Free a,b includes more than that symmetric special case.

No recurrence, larger-width source connection, or all-time Lychrel claim
is established. The exact rank migration is analytic, with accompanying
finite literal checks of the original operation.

## Lean 4.19.0 verification

The exact source `SignedPalRankRelease.lean` proves the original edge
and source width bound (`main_step`), the nonempty palindromic inner coefficient
(`coefficient_palindrome`), the shared original safe edge including h=1
(`safe_shared_edge`), acquisition of the target factor (`new_factor`), and
old-factor release for h≥3 and h not dividing s (`old_factor_release`).
Parameters k,z,t range over all natural numbers, with d=k+1, h=d+z,
s=h+d+t, so every stated width case is included. The modular release proof
uses the remainder of exponent s modulo h directly, rather than assuming a
gcd identity. Both strict Lean4.19 and independent official kernel replay
pass all five endpoints, reporting only `propext`, `Classical.choice`, and
`Quot.sound`. No `sorry`, `admit`, or `native_decide`. Immutable Lean blob:
`f5b1f23316d949b61e44df26fe2fa21ba5aff6b6`.
