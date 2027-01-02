# Exact asymmetric central-cap overlap correction

Original decimal reversal, not a recurrence/existence proof.

Let \(L=10^v\), \(X=10^m\), \(H_0=10^{2v+r}\), \(U=H_0X\), \(W=L(X-1)\), and
\[
N=A U+E+B W.
\]
Assume \(v,m\ge1,r\ge0\), \(A>0\) has width \(h>v\), \(0\le E<10^h\), \(B\ge1\), \(t=h-v\), and \(d=h+r\). Write
\(E=qL+a\), \(0\le a<L\), and
\(B-1=p10^{v+r}+b\), \(0\le b<10^{v+r}\).
Use padded reversal \(R_s\) on \(s\) digits, including leading zeros. Assume
\(B-1<10^d,\ B-q-1\ge0,\ A+p<10^h,\ D=LB-E>0,\ D\le X,\ m\ge d+v\).
Then the true high coefficient \(AH_0+LB-1\) has width \(h+2v+r\) and \(N\) has width \(m+h+2v+r\).

Define
\[
F_- =R_d(B-q-1)-R_d(B-1)+R_t(q)10^{v+r},\quad
F_+=R_h(A+p)-R_h(A)-L R_t(p).
\]
Here \(R_t(q),R_t(p)\) are valid since \(E<10^h,B-1<10^d\).
The actual clock is
\[
\begin{aligned}
f(N)={}&(A+R_h(E))U+(E+R_h(A))\\
 & +(B+10^d-R_d(B-1))W-LF_-X+F_+.
\end{aligned}
\]
Thus the central coefficient update survives physical overlap; the residual affects the outer caps. This is an exact identity, not a claim that the caps subsequently remain in this family.

Proof: normalize \(N=(AH_0+LB-1)X+(X-D)\). The reversal of the low block is
\(X-1-10^{m-d-v}R_{d+v}(D-1)\), since
\[
D-1=(B-q-1)L+(L-a-1).
\]
Its padded reversal is
\((L-1-R_v(a))10^d+R_d(B-q-1)\).
Using \(R_h(E)=10^tR_v(a)+R_t(q)\) gives the high residual \(-LF_-X\).
The high block is
\[
AH_0+LB-1=(A+p)H_0+Lb+(L-1).
\]
Its reversal is \(((L-1)10^{v+r}+R_{v+r}(b))10^h+R_h(A+p)\).
Use \(L R_d(B-1)=10^h R_{v+r}(b)+L R_t(p)\) for the low residual \(F_+\).
Combining proves the formula at the actual physical width. In particular both residuals vanish when subtracting \(q\) digitwise from the lowest \(t\) digits of \(B-1\) needs no borrow and adding \(p\) digitwise to the lowest \(t\) digits of \(A\) needs no carry.

## Scalable Pal-center first contacts

This is a finite continuation of the central Pal alias studied by the team. Let \(k\ge8,T=10^k,m\ge2k+10,X=10^m,v=3,r=2k+2\); hence \(U=10^8T^2X,W=1000(X-1)\).

At the first overlapping row
\[
N_0=1837(U+1)+(181060T^2-15950T+15873)W
\]
we have \(t=1\), \(q=1,p=1,a=837\); subtraction from the units 2 of \(B-1\) is borrow-free and adding 1 to the units 7 of \(A\) is carry-free. Padded reversal of \(B-1\) is \(278510T^2+50490T-49819\), so the actual next row is
\[
N_1=9218(U+1)+(902550T^2-66440T+65692)W.
\]
This exact identity holds despite the overlap of the caps. The first subsequent wrap is forced: \(t=1,q=9,p=9,a=218\), and \(B-1\) ends in 91, so subtracting 9 changes 91 to 82. Thus
\(F_-=99\cdot10^{d-2}\), \(F_+=R_4(9227)-R_4(9218)-9000=-9900\).
The padded reversal of \(B-1\) is \(196560T^2+65340T-54791\).
Therefore
\[
N_2=17347(U+1)+(1705990T^2-131780T+120483)W-99U/10-9900.
\]
Equivalently its high cap is 173371 at \(U/10\), and low cap 7447. It is not the previous symmetric cap family. The reversal identities follow by grouping two \(k\)-digit blocks: e.g. \(181060T^2-15950T+15872=181059T^2+(T-15950)T+15872\), and similarly \(902550T^2-66440T+65691=902549T^2+(T-66440)T+65691\). Reverse the padded \(k\)-digit blocks and the six-digit high block.

All displayed rows have the stated positive leading width for the given guards. Literal leading and units digits of \(N_0,N_1,N_2\) are respectively \(1,7\), \(9,8\), \(1,7\) (each leading digit follows from its true high coefficient and each units digit from its low cap, since the stock term is divisible by 1000). Thus all three are nonpalindromic. The finite checker independently tests selected cases; no future avoidance theorem is claimed. There is no demonstrated rank gain or symmetric role restoration.
