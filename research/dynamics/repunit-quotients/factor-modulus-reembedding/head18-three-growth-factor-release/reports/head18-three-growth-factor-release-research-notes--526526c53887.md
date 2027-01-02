# Alternate head-18 factor release and true three-growth recharge obstruction

This is a second actual rank-gain family, with a distinct physical head
and three consecutive growth clocks. The first clock genuinely releases
the old factor and gains the next rank. There is no literal next-rank
factor recovery at the third clock, for the entire permitted padded
palindrome payload family. No general Lychrel conclusion is claimed.

Let \(P\) be any padded decimal palindrome of length \(p\ge1\), including
leading zeros, with endpoint digit \(d\le8\). Set \(m=p+7\),
\(X=10^m,Y=10X\). Define
\[
 b=9X/10+89,\quad V=9X/1000+1000P+1,\quad B=b+V+1,
 \qquad N_0=(X-1)(bX+B).
\]
Thus \(b\) is \(\texttt{9}0^{m-3}\texttt{89}\) and \(V\), padded to
\(m\) digits, is \(\texttt{0090}\,P\,\texttt{001}\).
There is just one carry at the units of \(b+V=U\); its
reflected internal word is \(C=X/100\). With \(R_w\) denoting
width-\(w\) padded reversal,
\[
 R_m(b)=98X/100+9,\qquad R_m(V)-10V=X/100+890.
\]
Then \(R_m(U)=10V+899\). The exact original first step gives
\[
 N_1=(Y-1)Q,\quad
 Q=19X^2/100-8108X/100+81-V(X-1).
\]
Its two \(m\)-digit blocks are
\(\texttt{1809}\,\bar P\,\texttt{917}\) and
\(\texttt{9290}\,P\,\texttt{082}\), where \(\bar P\) is the padded
digitwise complement. Direct division gives
\[
 N_0\bmod(Y-1)=9X/10000-90-900P>0,\qquad
 N_1\bmod(X-1)=99X/100>0.
\]
These remainders are below their respective moduli; \(m\ge8\)
and \(P<10^p=X/10^7\).

## Genuine consecutive growths

The source's raw outer pair sums begin \(18,0,9,9-d\).
All stock sums beyond the first two are at most nine, with a
strict low before the end of the outer block, so inward carry
into the third pair is zero. The first growth produces head
sums \(9,9,9,18-d\); the last is high. Thus the second clock
grows, giving head sum \(10\), which forces a third growth.
The widths are exactly \(3m,3m+1,3m+2,3m+3\).
The source is nonpalindromic at the third mirror pair (digits
zero and nine), and the three targets have first/last digits
\(1/8,1/9,1/0\). This is safety at these four actual rows only.

## Exact obstruction at the third clock

Put \(M=11P,\ M^*=R_{p+1}(M)\), \(J=M+10M^*\), and
\(J^*=R_{p+2}(J)\), using padded widths. They fit in those widths
since \(d\le8\), regardless of internal multiplication carries.
The numeral after two growths is exactly
\[
 N_2=10X^3+H_2X^2+W_2X+L_2,
\]
where the three valid \(m\)-digit blocks are
\[
 H_2=X/100-10000M-10119,\quad
 W_2=199X/1000+1000J+9921,\quad
 L_2=791X/1000-1000M-1001.
\]
These follow by expanding the first target, reversing its padded
blocks (the extra leading digit shifts their weight by ten),
and normalizing carries. Their reversals are
\[
 R_m(H_2)=18899X/100000-100M^*-100,\quad
 R_m(L_2)=9999X/10000-1000M^*-903.
\]
Let \(D=10^{p+2}\), \(a=[J+9\cdot10^{p+1}+9\ge D]\),
\(T=J+9\cdot10^{p+1}+9-aD\). Then
\[
 R_m(W_2)=129X/1000+100R_{p+2}(T)+91-89a.
\]
For \(d\ge1\), \(a=1\); let \(t\in[0,p]\) count consecutive
nines after the units of \(J\), excluding its top digit. Addition
of nine at the units has the exact reversal correction
\[
 R_{p+2}(T)=J^*-2\cdot10^{p+1}+11\cdot10^{p-t}-1.
\]
For \(d=0\), no units carry occurs, and
\[
 R_{p+2}(T)=J^*+9\cdot10^{p+1}+9-10a.
\]

The third step is
\(N_3=N_2+100X^2R_m(L_2)+100XR_m(W_2)+100R_m(H_2)+1\).
Modulo \(Y-1\), substituting \(X=1/10\) is legitimate after
clearing the displayed terminating decimal denominators. It yields
\[
 10^5N_3\equiv
 \begin{cases}
 -1198988021+10^8(J^*-J)+11Y/10^t,&d\ge1,\\
 -109987911-1089000000a+10^8(J^*-J),&d=0.
 \end{cases}
\]
Were this zero, the displayed integer would equal \(k(Y-1)\).
The bound \(|J^*-J|<D=Y/10^6\) gives \(|k|\le113\)
in the first case and \(|k|\le102\) in the second.
But reduction modulo \(10^8\) requires respectively
\(k\equiv98988021,\ 9987911,\ 98987911\), none within those
bounds. Thus the newly acquired factor \(Y-1\) is not recovered
at the correct next-rank source width after three growths.
This is an exact obstruction for this cap, not a claim about
arbitrary different source heads or longer rank changes.

Standalone replay: \`node bridge.js\` — 3753 independently
replayed payloads, 11259 genuine growth clocks, 15012 safe rows,
3753 first gains/releases, zero rank reentry.

## Same-next reembedding also fails at this adjacent rank

The third numeral has leading block \(109\) and three normalized
\(m\)-digit blocks
\[
 H_3=X-10000J-100406,\quad
 W_3=99X/1000+1000J+10000R_{p+2}(T)+19040-8900a,\quad
 L_3=69X/100-1000J-11000.
\]
Here \(J+10<D\): otherwise \(J\) would have all nines above its
units. No carry can start while producing an interior nine from
two ordinary digits and incoming zero; its leading digit would
then be \(d\le8\), a contradiction. Put \(K=R_{p+2}(J+10)\).
The two fixed outer block reversals are
\(R_m(H_3)=496X/1000-1-10K\) and
\(R_m(L_3)=X/1000-100K-14\).
Moreover \(W_3\) ends in zero, so its padded reversal is below
\(X/10\).

Set \(Z=100X\). Reversing the actual third numeral with top width
three and substituting \(X=1/100\) after clearing denominators gives
\[
 10^8N_4\equiv10^8[-991J+100R_{p+2}(T)-10010K+10R_m(W_3)]
   +C_a\pmod{Z-1},
\]
where \(N_4=N_3+\operatorname{rev}(N_3)\),
\(C_0=-1091507357910,\ C_1=-1100407357910\).
Both constants are \(92642090\bmod10^8\). If the displayed
integer were \(k(Z-1)\), then \(|k|<1200000\):
the first three payloads have absolute value below
\(D=X/10^5\), and \(R_m(W_3)<X/10\).
Yet modulo \(10^8\), \(k\equiv7357910\), impossible.
Thus \(N_4\) lacks factor \(Z-1\), precluding a same-next
reembedding of \(N_3\) into any next-rank source that would
immediately acquire that factor. Again this concerns just this
specific adjacent-rank architecture.

The extended checker additionally verifies the exact normalized
\(N_3\) blocks and \(N_4\) modular identity for all 3753 sampled
payloads; independently replayed.
