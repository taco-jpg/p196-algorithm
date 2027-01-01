# Hierarchical payload inverse selector and whole-integer cap recoding

2027-01-01. Independent paper proof. **No Lychrel existence claim. Not Lean-checked.** Original unpadded integer reversal and addition only. No external width clock. This note does not assume the moving local cut.

## 1. Exact arithmetic and safety of the source

Let m>=1, B=10^m, Q=B^2, H an m-digit positive integer with nonzero units, r=rev_m(H), X=(H+1)B-r, and
N_H=(Q+X-B+1)(Q-1), P_H=X(Q-1), M_H=11P_H.
All fixed-width reversals in the derivation below are merely a way to compute the original integer reversal; leading zeros of a reversed integer contribute zero.

N_H has exactly 4m+1 digits, in blocks
  1 | H-1 | B-1-r | B-H | r-1.
The last four blocks are padded to m digits. Since the relevant units are nonzero,
rev_m(r-1)=H-B/10,
rev_m(B-H)=B-1-r+B/10,
rev_m(B-1-r)=B-1-H,
rev_m(H-1)=r-B/10.
Thus
rev(N_H)=10[(H-B/10)B^3+(B-1-r+B/10)B^2+(B-1-H)B+(r-B/10)]+1.
Expansion proves F(N_H)=N_H+rev(N_H)=11X(Q-1)=M_H.

The source is never palindromic: equality of its first m digits and reversed last m digits would give H-floor(H/10)=2B/10. Writing H=10A+b, 1<=b<=9, reduction modulo 9 forces b=2 and H to be the all-2 word. But the next mirrored pair is then 1 versus 8 (last digit of H-1 versus last digit of B-H), contradiction.

Put A=X-1. Its exactly 2m digits are H | comp_m(r). In particular A is anti-complementary under reflection, X has leading digit h and units 10-h, and Q/10<=X<Q. The 4m-digit integer P_H=(X-1)Q+(Q-X) is the genuine palindrome A | rev(A), equivalently H | comp(rev H) | comp(H) | rev H. Its two equal-length halves are digitwise 9-complements.

## 2. Complete lower-width coalescent inverse selector

The following criterion applies to ANY genuine palindrome P of length L>=3, in particular P_H with L=4m. Write its digits a_i in least-significant-first order, 0<=i<L. A genuine L-digit z satisfies F(z)=11P if and only if the following selector succeeds:
  u_i = 1 if a_i>=8, else 0; u_{-1}=u_L=0.
  u_0=u_{L-1}=0;
  s_i=11a_i-101u_i+10u_{i-1}+10u_{i+1} belongs to [0,18] at every position.
When it succeeds, s is the unique symmetric raw digit-sum word for such z. The selector determines all possible preimages by choosing digits in each reflected pair with sum s_i (at an odd center require even s_i). For the application L=4m there is no odd center. For a general odd L the even-center test is part of the criterion.

Proof. If z has length L, let S(x)=sum s_i x^i, where s_i are actual reflected digit sums, and A(x)=sum a_i x^i. Both coefficient words are symmetric. Their difference W=S-11A satisfies W(10)=0 and, by reciprocity, W(1/10)=0. Over Q the product of the two distinct linear factors divides W. The primitive integer polynomial 10x^2-101x+10 therefore divides W over Z by Gauss's lemma. Write W=(10x^2-101x+10)T, deg(T)<=L-3, extending coefficients t_i by zero outside their range. Every coefficient of W lies in [-99,18].

If a negative minimum t_j=-k occurs, k>=1, coefficient W_{j+1}>=101k-20k=81k>18. If a positive maximum t_j=k>=2 occurs, W_{j+1}<=-101k+20k=-81k<-99. Thus every t_i is 0 or 1. Set u_i=t_{i-1}; the two endpoint bits are zero. If u_i=0, the raw bound requires a_i<=1. If u_i=1, it requires a_i>=8. So the selector above is forced. Conversely its formula telescopes exactly at x=10, since 10*10^2-101*10+10=0. Symmetry holds since a and u are symmetric. Every allowed raw pair sum is realizable by two digits (choose min(9,s_i) for the leading half and the complement for the other half), with an even raw sum at an odd center. The endpoint sum is 11: a_0>=1, u_0=0, and the bound forces a_0=1,u_1=0. Hence the constructed z has genuine length L, and is not a palindrome. QED.

Equivalent word criterion for L even: digits belong to {0,1,8,9}; each maximal high run (8/9) has length at least two and both endpoints 9; immediately neighboring low digits are 0; gaps between high runs have length at least two; the leading and trailing digits are 1, and neither directly neighbors a high digit. All other low digits may be 0 or 1.

For P=P_H, this exactly selects whether N_H has a one-digit-shorter coalescent predecessor of its successor. There cannot be any preimage shorter than L=4m because 11P>=11*10^(L-1), whereas F(z)<2*10^(L-1) for length(z)<=L-1. The criterion is not a bounded search.

## 3. Explicit infinite coalescent family

For arbitrary a>=1,b>=2 take H=1 0^a 9^b (concatenation), m=a+b+1. Then
P_H=1 0^a 9^b 0^b 9^a 88 9^a 0^b 9^b 0^a 1.
The complete selector succeeds, so there is an actual length-4m nonpalindromic z with F(z)=F(N_H)=M_H, one digit shorter than N_H.

Example H=1099:
  z   = 9988998700110012
  N_H = 11098009889019900
  P_H = 1099009889009901
  M_H = 12089108779108911.
All three of z,N_H,M_H are nonpalindromic. In the entire family M_H is nonpalindromic: multiplying P_H by 11 produces a symmetric raw word (adjacent digit sums with zero padding), with outer sum 1 and at least one raw value >=16. No leading growth beyond L+1 is possible. If its normalized word were palindromic, equality of reflected digits would force the reflected incoming carries equal and the reflected outgoing carries equal (a difference in {-1,0,1} cannot equal ten times a nonzero difference in that set). Consequently the carry tape would be 2-periodic, and the initial two zero carries force it identically zero, contradicting the high raw value.

## 4. Direct factor upgrade obstruction

For *every* allowed H, M_H has no divisor 10^p-1 with p>2m. Set s=p-2m>0,g=gcd(p,2m), d=(10^p-1)/(10^g-1). Such a divisor would require d|11X. Always g<=s and d>Q.

If s is odd, g and p/g are odd, so d=1+10^g+...+10^(p-g) is 1 modulo 11. Thus d|X, impossible. If s is even, g is even. If g<s, then s-g>=2, d>=100Q>11X. The only remaining case is g=s even. Put C=10^s>=100, so 1<d/Q<C/(C-1). Write 11X=t d with integer 1<=t<=10. Then t-1<10X/Q<t, so its leading digit h=t-1. Reduction modulo 10 gives the units of X as t mod 10. Units cannot be zero, excluding t=10. Since the units are 10-h, we would need (t-1)+t=10, impossible.

Also there is no same-width direct return N_H -> N_K. If equality held, writing r'=rev_m(K) and Y=(K+1)B-r', we would have Y=11X-Q+B-1. Consequently
  11r+1=jB+r',   K=11H-B+11-j,
where 1<=j<=10. Put epsilon=(-1)^m. Reversal modulo 11 gives K+epsilon*r'=0 mod 11. The displayed formulas give K+epsilon*r'=-2j mod 11, contradiction. Smaller-width N_K is impossible by true digit length, larger-width N_K by the preceding divisor obstruction. This rules out a one-clock N-to-N recurrence, not later factor contacts.

## 5. Exact whole-integer cap update for the next actual clock

Let p=2m,L=2p and a_i be the LSD-first digits of P_H, extended by zero at i=-1,L. Let q_i=a_i+a_{i-1} (0<=i<=L). Define actual multiplication carries c_0=0 and c_{i+1}=floor((q_i+c_i)/10), each 0 or 1. In this section suppose c_{L+1}=0, i.e. M_H has true length L+1. This always holds when leading H digit h<=8.

By reversal of the normalized digit formula, using q_i=q_{L-i},
  rev(M_H)=M_H-99 C,   C=sum_{j=1}^L c_j*10^(L-j).
Write C=DQ+E, both p-digit padded binary-decimal blocks. Because the two halves of P_H are complementary, q_{i+p}=18-q_i for 1<=i<p. We have c_1=0 and q_p=18-2h. Thus c_{p+1}=1 if h<=4 and 0 if h>=5.

Define ell=0 when h<=4. When h>=5 let ell be the first i in [1,p-1] with q_i!=9, or p if none. For ell>0, the first ell paired carry positions are both zero. At the first non-9 pair they become complementary. Once complementary, the paired raw totals plus incoming carries sum to 19, preserving complementary outgoing carries. For ell=0 the paired carries are complementary from the start. Hence exactly
  D+E=(10^(p-ell)-1)/9,
and
  F(M_H)=11[(2X-9D)(Q-1)-(10^(p-ell)-1)].

This gives a genuine numerical self-recoding candidate in the h<=4 regime:
  X' = 2X-9D-1,   F(M_H)=11X'(Q-1),   X<X'<Q.
The inequalities follow from strict positive actual reversal and X<Q/2. To return to a hierarchical payload, compute K=floor(X'/B), r'=B-(X' mod B), and require 1<=r'<B, nonzero units of K, and r'=rev_m(K). This is a fully deterministic whole-integer condition, not a claimed automatic closure. Equivalently X'-1 must be the anti-complementary word K|comp(rev K) with the stated endpoints.

For h>=5, 0<ell<p implies loss of 11(Q-1); if p>=4 it also implies loss of Q-1, since gcd(10^p-1,10^(p-ell)-1)=10^gcd(p,ell)-1 and the quotient is >=10^(p/2)+1>11. If ell=p the carries vanish and M_H is already palindromic. The overflow case c_{L+1}=1 is not covered by this identity.

## 6. Exact payload recoding for the coalescent family, and its obstruction

The following local calculation is used only to evaluate the whole-integer cap identity of section 5, not to select a new width. Suppose P_H has h<=4, with low digits 0..4 and high digits 5..9, maximal high and low runs of length >=2, and every mixed adjacent pair sums to 9. The leading/trailing run is low, and the center consists of equal high digits. Let u be the high-digit mask, U=sum u_i 10^i. The carry recursion gives c_j=u_{j-2} (with out-of-range bits zero): same-category pairs set the carry, mixed pairs copy it, and a run of length at least two supplies the required incoming bit. Symmetry of u therefore gives C=U/10. In particular
  F(11P_H)=11 P', P'=2P_H-9U/10.

The exact normalized digits of P' are:
- low nonflank b -> 2b;
- low flank b next to a high run -> 2b+1;
- high interior d -> 2d-9;
- high endpoint d -> 2d-10.
Indeed at the low digit just before a high run in LSD order the raw coefficient 2b-9 is negative, requiring one borrow from the first high digit; at the last high digit the raw coefficient 2d gives one carry to the next low flank. Run lengths >=2 separate these corrections. All displayed final digits are in 0..9. The rule is reflection-symmetric and preserves digitwise 9-complement across the two halves, since paired low/high digits have matching flank/endpoint status; the outer low endpoints pair with center high interiors. Thus P' has the original form P_K with genuine length L, provided its payload has the stated nonzero endpoints.

For arbitrary a>=1,b>=2, beginning at H0=1 0^a 9^b, this gives exact actual identities F(M_Hj)=M_H(j+1) for j=0,1,2 with
  H1=2 0^(a-1) 1 8 9^(b-2) 8,
  H2=4 0^(a-1) 3 6 9^(b-2) 6,
  H3=8 0^(a-1) 7 2 9^(b-2) 2.
For the first two outputs the high/low run structure is unchanged (mixed pairs are 8+1 or 6+3); center high interiors evolve 8->7->5. The third output remains a hierarchical payload with nonzero endpoints, but its category pattern changes. All four M_Hj are nonpalindromic. For j<=2, the paired carries are complementary and thus not all zero; at j=3 the first adjacent raw sum is 15 if a=1, or 8 if a>1, hence ell=1 and the carry tape is nonzero. A symmetric raw word with outer sum <=8 and nonzero carries cannot normalize to a palindrome, by section 3.

For H3, h=8 and ell=1, so the very next actual clock loses Q-1. There is no fixed-width induction here, despite the infinite parameter family and actual coalescence. The required next research problem is a genuine variable-time return from this asymmetric residual to a larger hierarchy, or an independent global safe class. The selector does not imply accessibility of the shorter preimage from a preceding orbit, and coalescence does not permit replacing actual forward iterates with chosen predecessors.

## Verification and limits

Independent Python integer tests: 64 pairs (a,b) with a=1..8,b=2..9 checked the original source and constructed shorter preimage, the three exact payload recodings, and loss of Q-1 afterward. For a separate deterministic set of 420 endpoint-valid payloads across m=1,2,3,5,10,30, checked the original source identity, nonpalindromicity of N_H, and palindrome P_H. 388 nonoverflow cases checked the exact cap formula and absence of any larger minus factor up to the actual digit length; 32 overflow cases were excluded from the cap formula. These checks are not the proof.

No Lean executable was available in this environment. No claimed Lean compilation, standard-axiom audit, all-time safety, or existence result. Issue #964 returned 404 through the available GitHub connector; the starting identity was independently derived above. No branches, PRs, force updates, or existing files changed.
