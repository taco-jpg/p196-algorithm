# Arbitrary plus-to-minus factor rank leap by one genuine overlap growth

Parameters k≥2, r≥2k+1, Q=10^k, P=10^r−1. Choose any nonpalindrome k-digit B with leading digit1..8 and units≤8; let C=Q−1−R_k(B) padded k digits, so C's units=9−leading(B)∈1..8. Let A=B·10^r+(10^r−Q)+C (literal B | 9^(r−k) | C), and N=(Q+1)A. Then N is actual positive nonpalindrome, plus factor 10^k+1 divides it, target minus factor P does NOT divide it, and original reverse-add gives exactly
N' = P·U, U=Q²+9·10^(k−1)+1.
This is an arbitrary one-clock factor-rank leap (r has no upper bound). Target nonpal, true width+1. Every admitted B coalesces to the same literal next N' for fixed k,r. No proof of repeated recurrence.

Proof: A has true width n=r+k with independent padded block C. Its paired raw digit sums are9 at the k outer pairs (B,C mirrored complementary by construction), and18 on the central all9 interval. Directly
A+R_n(A) = (Q−1)10^r +2(10^r−Q)+(Q−1) = (Q+1)P.
In the unsigned product N=(Q+1)A, decimal pre-normalization raw coefficient at position i is a_i+a_(i−k), zero outside A. Overlap positions i=k..n−1=r+k−1, length r. Every overlap pair includes at least one central digit9 because r≥2k+1. At i=k the other digit is C units≥1, so carry starts1; every later overlap continues carry1. At the first position after overlap i=n, the sole coefficient is A_r=B units≤8, so carry stops. Others do not carry. Physical outgoing carry tape is exactly k zeros, r ones, k zeros. Consequently N true width L=r+2k (top non-overlap leading a=leading B unaffected), units9−a; a and9−a unequal, safe.

Write unnormalized coefficient polynomial S(X)=(X^k+1) A(X), carry Cpoly(X)=X^k(1+X+...+X^(r−1)), actual digits D(X)=S(X)+(X−10)Cpoly(X). Reverse polynomial in true width L: S reverses to (X^k+1)R_n A; carry correction at X=10 is −99·R_(L−1)Cpoly=−99·10^(k−1)(10^r−1)/9. Thus R_L(N)=(Q+1)R_n A−11P·10^(k−1). Original reverse-add N'=(Q+1)(A+R_n A)−11P·10^(k−1)=P[(Q+1)^2−11·10^(k−1)]=P[Q²+9·10^(k−1)+1], exact integer. As U>Q² and r≥2k+1, N'>10^r Q²; also U<2Q², N'<2·10^r Q². Thus true width r+2k+1, leading1, units9, safe.

Source target-factor absence: mod P, 10^r=1, hence A≡B+1−Q+C=B−R_k B. Nonzero by nonpal B. |(Q+1)(B−R B)|<Q²+Q<P for r≥2k+1, so P∤N. Real rank gain absent→present, no assumed preloaded factor.

## Earliest rank contact, exact scoped continuation
For k≥3 and minimum r=2k+1, let U0 as above. First three coefficient updates retain P:
U1=11Q²−891Q/10,
U2=11Q²+1089Q/10+99,
U3=22Q²−8712Q/10+88.
For full product P U with coefficient sufficiently short, signed borrow tape gives actual next coefficient U−R(U)+11·10^(w−1−ν10 U). For U0 width r, all signed births before deaths, usual. U1 width r+1, units zero, valuation k−1, so overlap column (leading negative and low zero) retains existing borrow; signed births start at k−1, first strictly positive at r+k−1, interval length r. U2 width r+1, units9>leading1, first positive at overlap position r, interval r. Thus rank formula exact for all three. Reversals: R(U0)=Q²+90Q+1, R(U1)=902Q−99 (core110Q−891, padded complement), R(U2)=99Q²+9801Q/10+11. Direct substitution gives formulas. All U1..U3 width2k+2, actual N_t width r+2k+2; each ordinary numeral nonpal. For U0 leading1/units9 safe; U1 trailing0 safe; U2 leading1/units1 (not safe from head alone), but R(U2) formula shows U2+R(U2)≠110Q², so P U2 nonpal. U3 units8>leading2, rank overlap again retention criterion, R(U3)=88Q²+8822Q/10−88; U3+R(U3)=110Q²+11Q ≠110Q², so P U3 nonpal. This is three finite clocks, not indefinite.

No recurrence known. Direct strict plus-source literal reembedding of a separated minus factor P U into (10^{k'}+1)[(B'+1)10^{r'}−(1+R B')] with all cap widths much smaller than both exponents would require leading and trailing coefficient equality (by magnitude separation): U=(10^{k'}+1)(B'+1)10^(r'−r)=(10^{k'}+1)(1+R B'). Hence B'+1=(1+R B')10^(r−r'). Nonzero offset impossible: positive offset forces trailing9 and reversed leading9, contradiction in magnitudes (negative similarly by reversing roles). Zero offset forces B' palindrome, excluded in genuine plus-source rank gain. Scope separated literal reembedding only; later contact or nonliteral alias not ruled out.

Literal checker 24 varied deterministic B/k/r examples (including r=100), full physical carry tape, exact original reverse-add, rank absent→present, widths and nonpal. Four minimum-r independent k examples check all3 follow-up original clocks, all nonpal. All pass. No all-time theorem.

Independent root verified whole packet SHA and checker replay (24 true gains and four retained-rank followups). No all-time claim.
