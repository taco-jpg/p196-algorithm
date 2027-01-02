# Arbitrary-payload decimal overlap relay and odd Pal8 unit-debt repair

Scope: actual finite reverse-and-add paths for arbitrarily large positive integer inputs. The overlap rank is a parameter, **not an invariant proven to grow indefinitely**. The odd Pal8 repair joins the previously observed odd-rank Pal8 component, not an unbounded safe component or a Lychrel proof. This note and the independent literal JS checker are analytic/literal. The original Lean adapter is separate.

Write \(R_m(x)\) for the reversal padded to exactly \(m\) decimal digits (including leading padding zeros before reversal), \(F(n)=n+\operatorname{rev}(n)\) for the true operation, and \(\bar C\) for digitwise nine-complement of a digit string. All widths below are actual widths, never padded leading zeros of \(n\). Mixed-base blocks are given least significant first with the top block's actual width stated separately.

## A. Even rank arbitrary payload, all nine leading amplitudes

Let \(t\ge2\), \(T=10^t\), \(R=T^2\), \(1\le b,d\le9\). Let \(C\) be a padded \((t-1)\)-digit string with units digit \(1,\ldots,8\) (so its value is positive). For \(b\ge6\) also require its first padded digit at most 8. Write \(D=R_{t-1}(C)\), \(a=10C+d\), and
\[
 N=(R-1)(bR+aT+1).
\]
Its literal base-\(T\) blocks are
\[
 [T-1,\ T-a-1,\ T-b,\ a-1,\ b],
\]
top width one, hence width \(4t+1\). Direct reversal (multiply the reversed padded outer blocks by their true positional powers, with top width one) gives
\[
 Y_0=F(N)=(b+10)T^4+10CT^3+(2-2b-10D)T^2-(10C+11)T+10D+b-1 .
\]
Indeed \(R_t(a)=dT/10+D,\ R_t(a-1)=(d-1)T/10+D\), and \(R_t(T-b)=(11-b)T/10-1\). The literal base-\(T\) blocks of \(Y_0\) are
\[
 [10D+b-1,\ T-10C-11,\ T-10D+1-2b,\ 10C-1,\ b+10].
\]
All are in the indicated digit ranges by the assumptions, and top width two gives \(4t+2\).

Use \(E=R_{t-1}(C-1)=D-T/100\) and \(G=R_{t-1}(C+1)=D+T/100\). Reversing the four low ordinary blocks in order gives
\[
 (b-1)T/10+C,\quad T-1-G,\quad T-1-C-\kappa T,\quad 9T/10+E,
\]
where \(\kappa=(2b-2)/10\) for \(b\le5\), and \(\kappa=(2b-12)/10+1/100\) for \(b\ge6\). The latter uses the no-ripple assumption on the units of \(D\), namely the first padded digit of \(C\le8\). The reversed top \(b+10\) is \(10b+1\). Substitution gives
\[
 F(Y_0)=11P_b,\qquad
 P_b=bT^4+(10C+9)T^3+(-10D+\lambda_b)T^2-(10C+2)T+10D+b,
\]
where \(\lambda_b=2-2b\) for \(b\le5\), and \(11-2b\) for \(b\ge6\).
The literal ordinary palindrome is
\[
 P_b=\texttt{b C 8 }\overline{C^{rev}}\,\texttt{m_b}\,\bar C\,\texttt{ 8 }C^{rev}\,\texttt{b},
 \quad m_b=\begin{cases}11-2b & b\le5\\20-2b&b\ge6.\end{cases}
\]
This follows by normalizing its base-\(T\) blocks as
\[
[10D+b,\ T-10C-2,\ T-10D+\lambda_b-1,\ 10C+8,\ b].
\]
In particular \(F(10P_b)=11P_b=F^2(N)\). Pal \(P_b\) is not itself asserted to be on the safe path.

Safety: \(N\) has leading \(b\), units 9; if \(b=9\), its first \(t\) digits cannot all be 9 because \(C\) has units at most 8, while its last \(t\) digits are all 9. \(Y_0\) has leading 1, units \(b-1\); if \(b=2\), a palindrome would force \(C=2^{t-1}\) from matching the first \(t\) digits of \(12(C-1)\) to the reverse of the low block (\(1C\)); its next high digit would be 1 while the next reversed low-block digit is 9. \(10P_b\) has leading nonzero and trailing zero.

For any ordinary palindrome \(P\), multiplication by 11 has symmetric uncarried adjacent sums \(q_i=p_i+p_{i-1}\) (zero digit beyond either endpoint). If the resulting digit count is the \(L+1\) columns for \(L=\operatorname{digits}(P)\) and the result is palindromic, equality at mirrored columns gives
\(c_i-10c_{i+1}=c_{L-i}-10c_{L-i+1}\).
The carry bits are uniquely recoverable from the expression, so \(c_i=c_{L-i}\), \(c_{i+1}=c_{L-i+1}\), hence \(c_i=c_{i+2}\), with \(c_0=c_1=0\). Thus all carries vanish. Conversely, absent any carry the result is exactly the symmetric uncarried row. Here \(P_b\) has an adjacent sum at least 10 because its marker 8 borders a digit \(x\in[1,8]\) and its complement \(9-x\); \(\max(8+x,17-x)\ge12\). Therefore \(11P_b\) is nonpalindromic if its width is \(4t+2\). Any extra overflow (possible only at \(b=9\)) yields leading 1 and units 9, likewise nonpalindromic. For \(b\le8\) the final carry cannot overflow and the width gain from \(N\) to the common endpoint is one.

The familiar uniform \(b=1,C=1^{t-1}\) is the earlier Pal1 edge. Arbitrary payload is a genuine extension, **not** an automatic odd-rank factor alias.

## B. Odd rank arbitrary payload, positive central offset

Let \(t\ge2\), \(T=10^t\), \(H=10T\), \(R=HT=10T^2\), \(J\) a padded \((t-1)\)-digit string with units in \(1,\ldots,8\), \(K=R_{t-1}(J)\). For \(b\ge6\) impose the same leading-digit constraint on \(J\). Choose \(1\le d<e\le9\), \(\delta=e-d\in[1,8]\), \(a=100J+10e+d\).
\[
 N=(R-1)(bR+aT+1).
\]
Literal mixed-base blocks (low widths \(t,t+1,t,t+1\)) are
\([T-1,\ H-a-1,\ T-b,\ a-1,\ b]\).
The actual top width one gives \(4t+3\). Direct reversal and normalization gives \(Y_0=F(N)\) with low widths \(t+1,t,t+1,t\), top width two:
\[
 [\delta T+10K+b-1,\ T-10J-\delta-11,\ (10-\delta)T-10K+1-2b,\ 10J+\delta-1,\ b+10].
\]
The polynomial for this row is
\[
 Y_0=100(b+10)T^4+(1000J+90\delta)T^3+(-100K+20-20b)T^2-(100J+9\delta+110)T+10K+b-1 .
\]
The four reversed low blocks, using the same \(\kappa\) as above, are
\[
 (b-1)T+10J+\delta,\quad
 T-1-\delta T/10-R_{t-1}(J+1),\quad
 (10-10\kappa)T-1-10J-\delta,\quad
 (\delta-1)T/10+K.
\]
Here the middle coefficient \(10-10\kappa=12-2b\) for \(b\le5\); for \(b\ge6\), it is \(22-2b-1/10\). The respective positional shifts of these reversed blocks are \(1000T^3,1000T^2,100T,100\), with reversed top \(10b+1\).
Substituting \(R_{t-1}(J+1)=K+T/100\) gives
\[
 F(Y_0)=11P,\qquad
 P=100bT^4+(1000J+90\delta+90)T^3+(-100K+10\lambda_b)T^2-(100J+9\delta+20)T+10K+b .
\]
Normalize with low widths \(t+1,t,t+1,t\). The literal palindrome is
\[
 P=\texttt{b J }\delta\,(8-\delta)\,\overline{J^{rev}}\,\texttt{m_b}\,
 \bar J\,(8-\delta)\,\delta\,J^{rev}\,\texttt{b}.
\]
Consequently \(F^2(N)=F(10P)=11P\). Widths are \(4t+3\) for \(N,P\) and \(4t+4\) for \(Y_0,10P\); \(11P\) may have extra overflow only for \(b=9\). As above \(N,10P\) are nonpalindromes by endpoint or first-\(t\) comparison. \(Y_0\) has leading 1 and units \(b-1\); the exceptional \(b=2\) first \(t+1\) mirrored digits would force \(J=2^{t-1},\delta=2\), then next high digit 1 versus reversed next-block units 7. Thus \(Y_0\) is nonpalindromic.

**Safety scope important:** \(11P\) is nonpalindromic if and only if \(P\) has an adjacent sum at least 10, by the carry argument in A (extra overflow has unequal endpoints). For this odd family the no-carry case occurs exactly when
\[
 b+J_0\le9,\quad \text{every adjacent pair in }J\text{ sums to }9,\quad
 J_{\rm last}+\delta\in\{8,9\},\quad m_b\le J_0 .
\]
The adjacent-pair condition includes the reversed complement pairs. In particular safety holds automatically for \(b=1\) or \(b\ge6\), since the two constraints on \(J_0\) are incompatible. Cases \(b=2,\dots,5\) require the stated positive high-pair test. The checker deliberately includes some terminal cases and does not count them as safe edges.

## C. Odd Pal8 endpoint, exact two-clock unit debt repair

Choose \(t\ge5,\ b=8,\ d=1,\ e=5,\ \delta=4\);
\[
 J=\texttt{50}\,2^{t-5}\,\texttt{46},\quad K=R_{t-1}(J),\quad a=100J+51 .
\]
The base odd source \(N_0=(R-1)(8R+aT+1)\) has palindrome half (including center)
\(\texttt{8 J 4 4 }\bar K\,\texttt{4}\) by B.
Define a different actual source
\[
 N'=(R-1)(8R+(a+T)T+11).
\]
This simultaneously raises the leading padded digit of \(J\) by 1 and inserts \(+10\) in the low overlap residual. Since \(J\) starts 5, \(a+T=100(J+T/100)+51\) is still a legal padded upper block with leading 6. The low overlap residual 10 exceeds \(b=8\), so the actual mixed-base input blocks are now
\([T-11,H-(a+T)-1,2,a+T,8]\) with low widths \(t,t+1,t,t+1\), true top width one. That middle block \(2=\epsilon-b\) is the correct no-borrow branch; keeping the old \(T-b\) formula would be wrong.

For an unchanged \(a\), adding residual \(\epsilon=10\) to the cap changes \(N\) by \(10R-10\). The literal reversal of the modified row changes by \(-10T^4-10T^2+110T\): the reversed low \(T-11\) rather than \(T-1\) gives \(-10T^4\), middle switch \(T-8 \to2\) gives \(-10T^2+100T\), upper \(a-1\to a\) contributes \(+10T\). Thus the forward change is \(-10T^4+90T^2+110T-10\). Raising \(J\) by \(T/100\) raises \(K\) by 1 and changes the base \(Y_0\) polynomial of B by \(+10T^4-101T^2+10\). Therefore
\[
 F(N')-F(N_0)=-11T^2+110T .
\]
In the literal mixed-base blocks of \(Y_0\) from B this changes only the width-\(t\) next block by \(11-T/10\) and the following width-\((t+1)\) block by \(-1\), both within their valid digit ranges (the former initially near \(T/2\); the latter ends in 5 at \(b=8,\delta=4\)). All other blocks and true width remain unchanged. The first modified block changes its padded reversal by \(11T/100-1\); the second changes its reversal by \(-T\). Indeed before the first change its complement bracket is \(10J+14\), afterward \(10(J+T/100)+3\), so the reversal difference follows directly from the units and \(K\to K+1\) (equivalently reverse \(10J+14=10(J+1)+4\)). The corresponding true shifts are \(1000T^2\) and \(100T\), respectively.
Hence
\[
 F^2(N')-F^2(N_0)=11(10T^3-101T^2+10T).
\]
After division by 11, this adds 1 at both mirrored marker positions and subtracts 1 at the two mirrored center-adjacent digits. Exactly the Pal8 half becomes
\[
 \texttt{850}\,2^{t-5}\,\texttt{464535}\,7^{t-5}\,\texttt{934},
\]
including central 4. Thus \(F^2(N')=F(10P_8)=11P_8\) for all \(t\ge5\). The source \(N'\) has leading 8 and units 9, width \(4t+3\); its first true growth output has leading 1 and units 7, width \(4t+4\). The ordinary palindrome is \(P_8\), not on the path; \(10P_8\) and \(11P_8\) are both nonpalindromic by the endpoint/carry arguments (head 8 followed by 5 gives an actual carry). Their true widths are \(4t+4\). No extra literal clocks are needed for this commonfuture relation.

This odd source is a different overlap representation of the already known Pal8 endpoint, at the same odd factor rank \(2t+1\), hence not a net rank-growth theorem.


## D. Same exact odd residual repair for the complementary alternating Pal family

Let \(t\ge2,\ 6\le b\le9\), \(T=10^t,\ R=10T^2\). Put
\[
 X=\texttt{b}\bigl(\texttt{(10-b)(b-1)}\bigr)^{t-1}
          \texttt{(10-b)(b-2)},\qquad Q=X\,\texttt{(20-2b)}\,X^{rev}.
\]
These parentheses denote single decimal digits as \(b\) is in the stated range. This is the complementary alternating palindrome from the independent odd-to-even rank relay. Let \(J\) be the \(t-1\) digits after the initial \(b\) in \(X\), and \(\delta\) the next digit. Thus \(J\) alternates \(10-b,b-1\), beginning with \(10-b\), and \(\delta=b-1\) for even \(t\), \(10-b\) for odd \(t\). Choose \(d=1,e=\delta+1\). The positive-offset base source of B has \(a=100J+10(\delta+1)+1\); set
\[
 N_0=(R-1)(bR+aT+1),\qquad N'=(R-1)(bR+(a+T)T+11).
\]
The same exact mixed-block difference argument in C works for every \(6\le b\le9\): in the no-borrow residual branch the middle input block is \(10-b\), and its padded reverse minus the old padded reverse of \(T-b\) is \(-T/10+1\), independent of \(b\). In the output block decrement, the relevant units are \(9,7,5,3\) respectively, hence subtraction by 1 never ripples. The other reversed block difference is \(11T/100-1\), also independent of \(b\), since increasing the first padded digit of \(J\) by one increments \(K=R_{t-1}(J)\) by one. Consequently
\[
 F(N')-F(N_0)=-11T^2+110T,\qquad
 F^2(N')-F^2(N_0)=11(10T^3-101T^2+10T).
\]
The base half from B is \(\texttt{b J }\delta\,(8-\delta)\,\bar K\) (before the center). The displayed correction increments the marker to \(9-\delta\), then decrements the final inner complement digit from \(b-1\) to \(b-2\), exactly giving \(X\). Therefore \(F^2(N')=11Q=F(10Q)\), and this is a new two-clock overlap representative in the same component as the separate complementary odd relay. All actual source paths are safe: \(N'\) leads with \(b\) and ends in 9 (for \(b=9\) its high payload starts \(10-b+1=2\), not 9, unlike the matching low 9 stock); \(F(N')\) leads with 1 and ends \(b-1\); and \(11Q\) is nonpalindromic because either it overflows (only \(b=9\), leading1/units9) or the carry lemma applies and \(Q\) has a high adjacent pair. In fact \(b=9\) overflows: \(Q\) starts \(9,1,8,1,\dots\); the outer adjacent sum10 carries into the leading9, giving the additional digit. Widths are \(4t+3\), \(4t+4\), \(4t+4\) for \(b=6,7,8\), and \(4t+5\) for the last endpoint when \(b=9\).

The alternating \(Q\) is the same literal palindrome as in the independent odd-to-even factor relation. No new repeated safe rank cycle follows merely from this equal common future. In particular no connection of the even payload family to this odd family at a changing parameter has been shown by these identities.
