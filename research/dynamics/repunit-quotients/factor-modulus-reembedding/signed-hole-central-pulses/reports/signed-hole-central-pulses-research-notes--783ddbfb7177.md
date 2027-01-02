# Signed-hole synthesis and separated central-pulse obstruction

Actual positive decimal reverse-and-add: a finite bridge, and a scoped
exclusion of a fixed separated degree-six scale cycle. No Lychrel seed
or genuine contact exclusion is claimed.

Let \(k\ge3,\ r=2k+2,\ T=10^{k-2},\ P=10^r\), and \(1\le a<h\le8\).
Define a signed decimal word by the four nonzero coefficients
\[
 H_{k-2}=a,\quad H_{k-1}=h,\quad H_{k+1}=9-h,\quad H_{k+2}=-a.
\]
Let \(H=\sum H_i10^i,\ J=\sum H_i10^{r-1-i}\), and let \(D\) have
ones at \(k,k+2\). Then \(10H+J=9D\), and
\[
 H=-UT,\quad J=VT,\quad
 U=9999a+990h-9000>0,\quad V=99990a+9900h+900>U.
\]
Take \(X=10^m,\ Y=10X\), sufficiently separated (e.g. \(m\ge3r+8\)).
The actual decimal source \(N=(X-1)((F+1)X-E)\) constructed below
satisfies
\[
 N+\operatorname{rev}(N)=(Y+1)((P-H)Y-1-J).
\]
True growth; leading 1 and units 8/9 prove both rows nonpalindromic.

## Physical construction

Set \(d=r+2,\ h_i=9-H_{i-2}\) with missing indices zero, and
select digits \(f_i,e_{d-1-i}\) summing to \(h_i\).
Choose \(f_0=5,f_{d-1}=1\). Let \(S_i=1\) at \(k-1,k+1\), zero
elsewhere. The desired output carry at interior column \(i\)
is \(1-S_{i-1}\); initial and final carries zero.
For reflected columns \(i,j=d-1-i\), the actual raw sums are
\(q_i=f_i+h_j-f_j,\ q_j=h_i+h_j-q_i\).
The special transitions \((H_{i-2},H_{i-1})\) admit these sums:

| Transition | \((q_i,q_j)\) |
|---|---|
| \(0\to a\) | \(9+a,9\) |
| \(a\to h\) | \(h-a-1,10\) |
| \(h\to0\) | \(10,8-h\) |
| \(0\to9-h\) | \(8-h,10\) |
| \(9-h\to-a\) | \(10,h-a-1\) |
| \(-a\to0\) | \(9,9+a\) |

Every pair has the required carry inequalities and its entries belong
to the realizable interval
\([\max(0,h_i-9)+\max(0,h_j-9),\min(9,h_i)+\min(9,h_j)]\).
Ordinary interior pairs use \(9,9\), endpoints \(13,5\).
Thus each mirror pair is realizable independently. Put
\(F=\sum f_i10^i,\ E=\sum e_i10^i\). Writing \(R_d\) for padded
reversal and \(B\) for the reflected carry word of \(F+E\),
\[
 F+1+R_d(E)=100(P-H),\quad
 E+R_d(F)-10^d=-1-J,\quad 9B=10(P-H)-1-J.
\]
Expansion of the separated decimal blocks proves the claimed output.
The standalone checker independently selects digits and verifies
original reversal, width and palindrome status.

## Scope of the separated recurrence exclusion

Write \(Y=KT^2\). The target has degree six in \(T\), with
coefficients in ascending order
\[
 [-1,-V,-K,(U-V)K,10^6K,UK^2,10^6K^2].
\]
The coefficients \(c_2,c_3\) are negative. In separated signed-block
normalization, the reflected contribution at column \(i\) is
nonpositive when the preceding borrow at its reflected block \(6-i\)
is one. This follows directly by reversing its normalized positive or
complemented decimal block: the contribution is either minus a
reversal, or \(-10^d\) plus a strictly smaller nonnegative reversal.
For \(i=2,3\), the preceding blocks are respectively \(3,2\), so
their signs persist while separated. This works also for terminating
rational coefficients by clearing powers of ten before reversal.

Consequently \(M=-c_3>0\) undergoes positive padded reflection at
the precision \(d\) determined by the leading coefficient. Write
\(M=10^v n\), where integer \(n>0\) has no trailing zero,
\(L=\mathrm{digits}(n)\), \(r=d-L-2v\).
The two summands have relative offset \(r\). Set \(W=L+|r|\).
In their sum let \(\gamma\in\{0,1\}\) be the additional leading
digit and \(z\) the terminal zeros discarded. For \(d'=d+g\),
\(g\in\{0,1\}\), direct width accounting gives
\[
 r'=g-\gamma-z,\qquad
 W'-W=\gamma-z+|g-\gamma-z|\ge g.
\]
If \(z=0\) immediate; otherwise the summands must be aligned with
reflected endpoint sum ten, so \(\gamma=1\) and the expression is
\(2-g\ge g\). A return to the same coefficient profile at
\(T\mapsto10^sT\) would require \(d\mapsto d+6s\) and
\(M\mapsto10^{3s}M\), leaving \(W\) unchanged: contradiction.
Only separated fixed-profile scale cycles are excluded, not actual
contacts or changing exponent geometry.

More generally for signed \(H_i\in[-9,9]\) with shifted pair sums
\(H_i+H_{r-2-i}=9S_i\in\{0,9\}\), the physical
\(S_i=S_{i+1}=0\) transition requires \(H_{i+1}\ge H_i\).
Above the last nonzero \(S_i\), the signed digits are therefore
nonpositive until the top zero guard. The shifted support word
\(D=\sum S_i10^{i+1}\) then satisfies \(D-H>0\) for a nonzero
hole tape: the lower signed digits cannot reach the leading shifted
power of ten. Hence \(H+J=9(D-H)>0\). This forbids initial centered
impulse cancellation in this symmetric separated construction.

Replay: node bridge.js. Exact original arithmetic: 280 cases,
280 true G, 560 safe rows, independently replayed by the root.
