# Carry-free partner retains gained rank for two actual flats

**Status:** positive arbitrary binary palindromic payload, a genuine G,F,F rank-gain/retention chain, and exact obstruction to retaining that same factor on the very next addition. No recurrence or Lychrel proof.

This is a structurally tuned different guard, not a continuation of the alternating 747... orbit. The earlier high-adjacent payload overflow lemma suggests making the postgain b+V addition carry-free. In the one-unit-carry guard parameterization, low two columns are carry-free when w>=t and t+2w>=9. We select t=1,w=4, giving a=t+w+1=6; no guard grid was used. The complement payload is binary, so its two successive multiplier-11 filters are carry-free and the inner columns can be checked exactly.

## Original finite family and actual G,F

Let C be any true binary decimal palindrome of length p>=1, leading1. Put W=10^p, P=W-1-C, X=10^5W, Y=10X, m'=p+6. Thus P is a genuine palindromic 8/9 word with leading8. The selected source is
\[
b=2X/10+12,\quad V=6X/1000+100P+48,\quad B=b+V+1,\quad N_0=(X-1)(bX+B).
\]
It has original literal width3p+15 and different leading/units digits2/9.

The exact first rank release can be checked directly: b+V has just the units carry (2+8=10, tens1+4+1=6, remaining columns clear); its reflected carry tape is X/100. With R_m(b)=21X/100+2 and R_m(V)=84X/100+1000P+600 (m=p+5), the ordinary three-block reverse-add identity gives
\[
N_1=(Y-1)Q,\quad Q=\texttt{113}\mid C\mid\texttt{40}\mid\texttt{996}\mid P\mid\texttt{59}.
\]
The two Q blocks each have true length m. Put S=11C (palindromic, from carry-free adjacency of binary digits), and T=11S (palindromic, again carry-free, because S digits are at most2). Regroup and normalize the overflow as in the earlier broad high-adjacent result. The true Qtrim is 7W-S-5, of length p+1, and R(Qtrim)=Qtrim+1−W. The literal N1 and reversal are exactly
```
N1    = 113 | C | 40985 | Qtrim    | 49003 | C | 41
R(N1) =  14 | C | 30094 | R(Qtrim) | 58904 | C | 311.
```
Their direct concatenation expansion gives genuine N2=(Y−1)(b2 Y+B2), with
\[
\begin{aligned}
b_2&=2530W+10S+34,\\
B_2&=195700W-100S-352,\\
V_2&=B_2-b_2-1=193170W-10T-387.
\end{aligned}
\]
Here b2 has actual length p+4=m'−2; B2,V2 have m' digits. No assumed fixed width head is used.

N1 has width3p+16, leading1, units1, but its second leading digit1 differs from the tens digit4. N2 is a genuine F of the same width: in the mirrored raw sum of N1, every column out through position p+4 is <=9, with the raw at p+4 equal0 and the next inward raw18. The high mirrored digit at raw0 receives carry1, the reflected low digit receives0. This is a true original nonpalindromic mismatch independent of payload.

## Exact carry-free second partner and third rank-factor row

For p>=3 let U be the length p−1 palindrome of adjacent binary sums of C, with u=U_0 in{1,2}. Let J be the length p−2 palindrome of adjacent sums of U, and v0=9−J_0. Then S=`1|U|1`, and ordinary carry-free multiplication gives T=`1 (1+u)|J|(1+u) 1`. Exact normalization of b2,V2 above yields the literal words
```
b2 = 254u | U.dropFirst | 44
V2 = 1930(5−u)v0 | comp(J).dropFirst | (503−100u).
```
Each of the leading six aligned sums (b2 padded with two leading zeros) is at most9: 1,9,5,5,9−u,9−U_1. The subsequent aligned interior sum at index j is U_j+9−(U_j+U_(j+1))=9−U_(j+1). The last remaining U digit equals u and pairs with5−u, giving5; the final two sums are4 and7. Hence **b2+V2 is genuinely carry-free for arbitrary binary palindromic payload**. The two finite p=1,2 boundary cases fit the same arithmetic formulas and are checked directly.

Write K=10^(m'−2)=Y/100, r_b=R_(m'−2)(b2), r_v=R_m'(V2). The literal guards above give exact
\[
r_b=4300W+100S+352,\qquad r_v=317000W-1000T-38609.
\]
Because b2+V2 has no carries, R_m'(b2+V2)=100r_b+r_v. The actual literal N2 is b2 | V2 | Y−B2; its reversed low block is the complement of b2+V2. Consequently
\[
R(N_2)=(Y-1)[KY-Kr_v-(Y+1)r_b].
\]
Adding N2 gives exact N3=(Y−1)(b3 Y+B3), where
\[
\begin{aligned}
b_3&=5060W+20S+68,\\
B_3&=281400W-200S-704,\\
V_3&=276340W-220S-773.
\end{aligned}
\]
All quotient and literal block bounds hold for every p>=1. N3 has the same actual width3p+16, begins50 and ends04, hence the third original clock is F and N3 is nonpalindromic. Thus the genuine calendar G,F,F gains rank Y−1 and retains it for **both** subsequent flat clocks, over the full nonperiodic binary palindromic payload class.

## Exact next same-factor limitation

For a genuine source n=(Y−1)(bY+B) of this shallow width with V=B−b−1 and no overflow in b+V=B−1, let K_c be the reversal of its ordinary carry tape (length m'−1, excluding final zero carry). The exact digit reversal of b+V differs from the sum of reversals by −99K_c, so
\[
n+R(n)\equiv99\cdot 10^{m'-2} K_c\pmod{Y-1}.
\]
Since gcd(10,Y−1)=1, same-factor retention requires K_c=0 when m' is odd, and either K_c=0 or the length m'−1 alternating 101...01 mask when m' is even (use gcd(99,Y−1)=9 or99, and the binary tape bound).

For b3,V3 the units digits are8,7, so K_c is nonzero. In the even-rank case the required alternating mask would include a carry after the penultimate digit; b3 has two padded leading zeros and the penultimate V3 digit is7, so no such outgoing carry is possible. Thus the next actual reverse-add does **not** retain this same factor. This is a scoped obstruction to a fourth same-factor clock, not a claim about other factors, other subsequent role transfers, or a palindrome. No later trajectory is computed.

The companion checker independently matches original literal arithmetic for 48 sample palindromic binary payloads (both parities, p1..80), verifies all exact quotient/reversal identities, safety, the guard decomposition, carry-free partner, and the final mandatory-carry limitation. The closed carry/guard proof above gives the all-parameter statement.
