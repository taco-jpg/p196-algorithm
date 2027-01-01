# Exact forced-palindrome genealogy in decimal reverse-and-add

2027-01-01 UTC. Independent bounded-root co-Büchi lane. **Analytic results; not a decimal Lychrel existence proof.** No Lean kernel check was available in this environment. The repository README reported the open status. The supplied criterion commit was not accessible by the connector (422), and Serotine registration returned AGENT_LIMIT.

Write f(n)=n+rev(n), where reversal uses the actual ordinary decimal digits of positive n. Define w(n) as decimal width. A step F preserves width and G increases it by one; f(n)>n. A palindrome p has f(p)=2p.

## 1. Exact inverse fibers at arbitrary widths

If n has width m, low-to-high digits d_i, then f(n)=sum_i q_i 10^i, where q_i=d_i+d_(m-1-i) in [0,18] is symmetric; q_0>0, and an odd-width center is even. Conversely these conditions suffice: independently split each q_i into two digits, enforcing a positive high outer digit and the exact center q_center/2. There are no ghost widths.

For fixed target y and candidate m there is at most one raw word q. For m>=2 let Q=10^(m-1)+1. Then y=q_0 Q+10u, where the inner contribution 10u is in [0, 2*10^(m-1)-20]. Also q_0=y mod 10 or q_0=y mod 10+10, subject to [0,18]. The two candidates differ by 10Q, greater than the entire possible inner interval. Strip the outer pair and recurse on u at width m-2. Terminal m=0 requires u=0; m=1 requires an even coefficient in [0,18]. At outermost level reject zero outer coefficient. Test only widths w(y)-1 and w(y). This recovers the full inverse fiber, including trailing-zero sources.

In particular, an even y has at most one possible predecessor width. A cross-width collision could only have w(y)=L with one predecessor of width L-1 (hence leading digit of y is 1) and one of width L. In the latter F step, q_0+c_(L-1)=1, q_0>=1, so q_0=1, c_(L-1)=0 and the low digit is 1. Thus y would be odd.

## 2. Two-clock palindrome bypass theorem

Suppose p is any positive palindrome of width m, f(x)=2p, and x=f(z) with z positive. Then either x=p or all of the following hold:
* z -> x is a genuine G step, so w(z)=m-1 and w(x)=m;
* x is odd, begins with 1, ends with 2a-1, where a is the leading digit of p;
* a<=5;
* if a<=4 and m>=3, the second leading digit b of p satisfies b>=a.

Proof. Since 2p is even, section 1 forces x to have the same width and raw sums as p, namely x_i+x_(m-1-i)=2p_i. Therefore all reflected pairs of x have equal parity. If z->x is F, let symmetric raw sums of z be r_i and carry bits c_0=c_m=0, so x_i=r_i+c_i-10c_(i+1). For reflected j=m-1-i,
x_i-x_j=c_i-c_j-10(c_(i+1)-c_(j+1)).
The left side is even; consequently c_i=c_j. The left side is then a multiple of 10 and lies in [-9,9], so it is zero. All x pairs are equal; since their sums are 2p_i, x=p. Thus a nonpalindromic x requires G, with leading digit 1. Its low digit must be 2a-1, which forces a<=5 and oddness. For a<=4 the raw outer coefficient of z must be (2a-1)+10, since genuine G requires raw outer coefficient at least 9. At the most significant ordinary output position of x (one place below the newborn leading 1), the digit is (2a-1)+c_(m-2), at least 2a-1. Its pair sums to 2b, so b>=a. In width three the position is its own reflection, still giving the stated necessary inequality. Width one has no nonpalindromic x.

Consequences:
* If a>=6, or a<=4 with m>=3 and b<a, p is the unique predecessor of 2p which itself has any positive predecessor. All other siblings in f^{-1}(2p) are roots (no incoming edge).
* If x lies in the image of f and f(x)=2p with x even, then x=p.
* The necessary G bypass conditions are sharp enough to permit real nonpalindromic siblings; e.g. 158 -> 1009 -> 10010 = f(5005), with genuine widths 3 -> 4 -> 5.

## 3. Forced palindrome budget for genuinely bounded roots

For positive B and nonnegative C, write R(B,C,y) when there is a root in [1,B] and a genuine finite path ending at y with at most C palindrome visits **before** y (endpoint excluded). Set R false when C<0. For y>B, the exact backwards recursion is
R(B,C,y) iff exists x in f^{-1}(y), R(B,C-1_pal(x),x).
It terminates since f(x)>x. For a forced palindrome p from section 2 and B<10^(m-1), this gives the stronger equality
R(B,C,2p) iff R(B,C-1,p).
Indeed, no alternate sibling of width m is a permitted root, and none has an incoming edge. This is a precise unavoidable budget debit in an inverse cover, not a count of distinct branches. In a general low-headed case, the only additional term can come from a genuine width-(m-1) grandparent z with nonpalindromic x=f(z), and equals R(B,C-1_pal(z),z). Every such grandparent must satisfy the full raw digit recursion, including terminal center.

## 4. Sparse two-end family: an actual all-width obstruction to bypass selection

Take p=a*10^(m-1)+a (m>=2, 1<=a<=9). For a>=6 or a<=4 and m>=3, section 2 applies; at m=2 a growth sibling would arise from a single-digit input, whose double is even, contradicting the required odd x. For a=5, a nonpalindromic reachable sibling must equal x=10^(m-1)+9 because all inner pair sums are zero. If m=3, its source would have two equal raw outer coefficients 9 and no overflow. If m=4 it is genuinely possible: 158 -> 1009. For m>=5 let k=m-1 be the source width. Its outer raw coefficient must be 9, c_1=0. The output at positions 1 through k-1 is zero. From the first inner column r_1=10c_2. From the high outer column c_(k-1)=1; from the next column down r_(k-2)+c_(k-2)=10. Since r_(k-2)=r_1, this forces r_1=10 and c_(k-2)=0. But r_1=10 forces c_2=1, and a carry entering any zero-output interior column can never turn off (nonnegative r_i would have to equal -1). Hence c_(k-2)=1, contradiction. This family has no genuine nonpalindromic bypass for every width except (a,m)=(5,4).

This rules out an inverse construction based on recursively widening these sparse two-end palindrome fibers while bypassing them by an incoming G step. It does not exclude arbitrary nonregular inverse families.

## 5. Even nonpalindromic image targets with unbounded necessary roots

For each k>=1, take p_k=9*10^(2k)+10^k+9, an odd-width palindrome with leading 9, central digit 1, and remaining inner digits zero. The inverse fiber of 2p_k is exactly {p_k}: the outer sum 18 forces both digits 9, all interior zero sums force zeros, and the center fixes 1. An incoming G to p_k is impossible since p_k begins with 9. An incoming F to a palindrome must be carry-free: equality of mirrored output digits forces c_i=c_(m-1-i) and c_(i+1)=c_(m-i); c_0=c_m=0 then inductively force all bits zero. The raw center of such an F preimage would have to be 1, impossible because a raw center is twice one digit. Therefore p_k has no positive predecessor. Consequently 2p_k is a nonpalindromic image target of inverse depth exactly one and with smallest ancestor p_k, which grows without bound. Even unlimited palindrome budgets do not produce a common bounded root for these targets. They are not claimed to be Lychrel seeds.

## 6. What remains

An infinite family of targets with R(B,C,y) for fixed B,C would establish existence because strictly growing orbits from finitely many roots cannot have arbitrarily many distinct bounded-budget descendants if every orbit hits infinitely many palindromes. The new inverse constraints reduce possible bypasses but do not supply that family. In particular the explicit sparse family fails, and the rootless-center family proves that inverse-image membership and unbounded target width alone are insufficient. An actual construction must link targets via reachable G siblings or avoid forced debits altogether; independent choices of siblings are not a forward orbit.

## Reproduction

The accompanying Python program checks the entire inverse fiber for every target 1..50000 against direct enumeration, checks the two-clock bypass restrictions on every positive source 1..300000 (11649 nonpalindromic bypasses), and verifies the explicit depth-one family for k=1..24. Those checks supplement, not replace, the all-width arguments. No simulation is being promoted to an all-time certificate.
