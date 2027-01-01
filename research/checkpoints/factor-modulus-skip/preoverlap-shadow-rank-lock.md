# Pre-overlap growth-shadow alias and exact rank lock

**Scope.** Finite common-future bridges to the existing singleton-payload family, plus an all-parameter obstruction to repeating those bridges while staying disjoint. No Lychrel seed, no general obstruction after overlap, no Lean verification claimed. Uses the fifth-clock identity and coefficient bound from [balanced singleton release](balanced-singleton-disjoint-release.md) (provider blob `1b7808b084061a01dc0a37009ed5f62773891de4`).

## Physical G shadow and alias criterion

Write T(N)=N+rev(N), where rev is the actual integer reversal. For even width 2M, let q_i be paired raw digit sums from the outermost pair inward; l_i,h_i are the low inward and high outward carry ports, so at column i

    l_(i+1) = [q_i + l_i >= 10], h_i = [q_i + h_(i+1) >= 10].

The actual G clock has l_0=0,h_0=1,l_M=h_M. The canonical emitted shadow symbol is

    z_i = q_i - 10 h_i + l_(i+1),  tau(-1)=10,tau(10)=-1,tau(a)=a (0<=a<=9).

Put z_(-1)=0. Low output digit plus previous high output digit is exactly z_(i-1)+tau(z_i); at i=0 the previous high digit is the newly created leading1. The G output has odd center twice the last high output digit. This follows by substitution: z_(i-1)=b_(i-1)+l_i-h_i and tau(z_i)=q_i-10l_(i+1)+h_i (strict or matched bits give identity; opposite bits force q_i=9 and swap the two extrema). Thus equality of full z and true last high output digit implies equal folded G outputs, hence literal equality after a *second* reverse-add. It does not imply literal equality immediately after G.

For P=10^m and d=digits(D)<m, consider the positive disjoint-minus number

    N=(P-1)(D+1)=D P + (P-1-D).

Its actual width is m+d; the lower m digits are the padded nine's complement of D. For even m+d the first d folded raw columns are

    q_i=9+D_i-D_(d-1-i),

where D_i are the d actual digits in outer order; the remaining (m-d)/2 columns are raw18 (not raw9), with matched11 ports in the deep interior. At a true G with q_0=11, the anti cap ends in q_(d-1)=7. Its boundary ports are (l_0,h_0)=(0,1) and (l_d,h_d)=(0,1). Reflection and complementation of these two directional carry recurrences preserves the cap and the boundary data; uniqueness in the two directions gives l_(i+1)=1-h_(d-1-i), h_i=1-l_(d-i). Consequently the cap shadow obeys

    z_(d-1-i)=9-tau(z_i).

The remaining shadow symbols are all9, the last high output digit is9. (The incoming low bit at the first raw18 can be0; this does not alter its shadow or its high output digit.) At a strict cap endpoint the last z is7, not9.

For even p>=4, Q=10^p, Delta=decimal 2 4^(p/2-1) 5^(p/2-1) 8, put delta=Delta-1 and alpha=Q-Delta=rev_p(delta). Both p-digit blocks delta and alpha are individually complement-reflected. Let W be a binary base-Q digit word starting10 and ending in a run of r>=1 ones; s=length(W). The singleton-payload source is

    N0=(Q-1)(Delta W Q^s+1),

with actual even width (2s+1)p. The integer W is interpreted in base Q. Write W as 1^(r1)0^(g1)...1^(rk), r1=1,rk=r. Each active run of length j contributes to Delta(Q-1)W the high block delta, j-1 blocks Q-1, then alpha, with inter-run zero blocks filling gaps of length g-1. This follows from Delta(Q^j-1)=delta Q^j+(Q-1)(Q^(j-1)+...+Q)+alpha. The lower s blocks of N0 are zero except final Q-1. Thus the first p folded sums are delta+9 digitwise, then the subsequent strict blocks are the ordinary delta/alpha/zero digits, and the raw9 runs between low strict endpoints have matched00. The final alpha block pairs to raw9 by its complement reflection; the final low strict delta ends in7. This yields the actual G shadow

    K = delta 9^((r1-1)p) alpha 0^((g1-1)p) ... delta,
    z(N0)=K 9^((r-1/2)p).

Here K ends at the delta of the final active run, d=length(K)=(s-r+1)p, and the actual last high output digit is9. The source G is forced by head11; N0 starts at an odd paired sum so is nonpalindromic.

If an even disjoint-minus source shares a folded G output with N0, canonical z is uniquely recovered from that output by z_i=tau(y_i-z_(i-1)), so its cap has the same terminal non9 position, length d. Its actual width must also match. Hence necessarily

    m=(s+r)p, d=(s-r+1)p.

All cap symbols K are ordinary digits; the twisted reflection is ordinary complement. Since delta and alpha are distinct and individually complement-reflected, comparing the alternating blocks in K shows that K is complement-reflected iff r_i=g_(k-i) for 1<=i<k. Equivalently the binary word A=W with its last ones-run deleted is anti-reflected: rev(A)=comp(A). This includes variable internal run lengths, not just alternating W.

Conversely take any such nonempty A starting10, of even length L, and r>=1. Let W=A 1^r. K above is complement-reflected. Construct the raw cap from its first half: if z=0 choose q=0, if z=9 choose q=18, otherwise choose q=z+9. At the mirrored cell choose 18-q. All q in this cap are strict (no raw9), so the shadow is exactly K; head11 forces G, and append the mandatory (m-d)/2 raw18. The cap is realized by d decimal digits D: for each opposite pair with a=q_i-9 in [-9,9], choose (D_i,D_(d-1-i))=(max(a,0),max(-a,0)). The first a=2 gives a real leading digit. Adding the same amount to both digits of a pair does not change q. In particular D can be chosen congruent1 modulo9: the first two pairs have room7 and5 (first two delta digits2,4), so a total paired increment in 0..8 suffices, since it changes D mod9 by twice that increment.

Both N,N0 are nonpalindromic from the first odd raw11. Both first G outputs are nonpalindromic because delta contains consecutive 4,5, forcing an ordinary odd paired sum9 in the G output; same folded G output includes true center18. The actual common future is reached at T^2, not T.

## The stronger rank-lock obstruction

Apply the existing verified arithmetic identity for the fifth clock of N0 using the palindrome V=W rev(W), with singleton active and singleton-gap masks S,G and K3 as in the provider:

    T^5(N0)=(Q-1)K3 V+(99Q/10)(S-G).

Here V=A 1^(2r) comp(A), L=length(A), and P=Q^(L+2r)=10^m is exactly the rank of the disjoint-minus alias above. Therefore

    V = (P-1)(A + 1/(Q-1)).

Mark the left A at singleton active runs by +1 and at singleton zero gaps by -1; let E be the corresponding signed base-Q integer. The last gap is bounded by the central active run and the first active run is outer and singleton. The anti-reflection of A interchanges these signs. In V the right comp(A) has precisely the negative masks, and the central active run length 2r>=2 has none. Thus

    S-G=(P-1)E.

It follows, with genuine time alignment T^2(N)=T^2(N0), that

    T^5(N)=(P-1)C,
    C=K3((Q-1)A+1)+(99Q/10)E.

This generalizes the special (10)^k payload factorization to every alias-compatible anti prefix A. The actual coefficient width is *exactly* d+2: provider gives 19Q<K3<19.5Q. Since A begins10, Q^(L-1)<=A<=(Q^L-1)/(Q-1), and |E|<Q^L/(Q-1), these bounds yield

    10 Q^(L+1) < C-1 < 20 Q^(L+1).

Hence digits(C-1)=(L+1)p+2=d+2<m (m-d=(2r-1)p>=4). This is an exact disjoint-minus return, with C-1 congruent1 modulo9 by the provider's K3 residue and Q≡1 mod9 (E also divisible9 by anti-reflection). But **the rank m has not increased**: the alias source and the five-clock output use exactly the same P. Each such bridge increases cap width by two, and ordinary protected disjoint-minus clocks do not decrease actual width. Any infinite repetition avoiding overlap would keep one finite rank m and actual widths strictly below 2m, impossible because T(N)>N for all positive N. So even successful pre-overlap shadow reembeddings along this entire singleton role cannot supply indefinite regeneration. A genuine later rank migration or a different target role is necessary.

## One selected existing-coefficient event

For p=4,k=1,r=2 in the provider, P=10^24 and D0=19394250574951. The analytically selected sixth further actual G would give d=20, gap4 and p'=4,s=5,r'=1 for a possible alias. Exact actual arithmetic with the protected recurrence D'=10^digits(D)+D-rev(D) reaches d20 before overlap at t15, all 16 rows nonpalindromic. But D=17939685049505129503, N=17939685049505129503999982060314950494870496, head q0=7, next true clock F. Thus this event fails at the required G head. No later event or broader parameter grid was scanned; the rank-lock theorem explains why repetition of this architecture would not suffice anyway.

[Exact hosted BigInt replay](preoverlap-shadow-rank-lock.js), blob `351d5812b6676ad7a69cd3d372a7af684dc888eb`, checks four literal constructions (including nonalternating A=100110 and p6) with physical carry shadows, actual T^2 coalescence, all six safe rows, exact mask factors, fixed-rank five-clock return, and the single selected sixth-G event. All assertions passed. Example A=1010,p4,r1 gives D=44577542240000000002, D≡1 mod9, and the two actual sources 44577542240000000002999955422457759999999997 and 24577542245775422457754200000000000000009999. Their G outputs differ as integers but have identical folded row [2,6,9,12,14,12,9,6,4,6,9,12,14,12,9,6,4,6,9,12,16,18], c18; the common T^2 output is 270352964703529647037999729647035296470352962.
